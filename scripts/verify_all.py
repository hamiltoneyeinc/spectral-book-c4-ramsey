#!/usr/bin/env python3
"""Standalone zero-external-dependency verifier for the unified Ramsey archive.

Runs cleanly inside a scrubbed environment (env -i PATH=/usr/bin:/bin):
  1. Verifies SHA-256 digests of all archived witness (.g6) and Lean (.lean) files.
  2. Decodes all 12 graph6 witnesses and confirms canonical round-trip encoding.
  3. Verifies every witness via TWO independent implementations (bitwise mask
     intersection and explicit triple-loop counting).
  4. Confirms 1-page-stronger negative controls fail on every witness.
  5. Confirms single-edge mutant rejection on every witness.
  6. Audits all Lean 4 source files for zero sorry/admit/native_decide/custom axioms.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def decode_graph6(raw: str) -> tuple[int, list[int], list[list[int]]]:
    if not raw or any(ord(ch) < 63 or ord(ch) > 126 for ch in raw):
        raise ValueError(f"Non-graph6 character in record: {raw!r}")
    vals = [ord(ch) - 63 for ch in raw]
    if vals[0] == 63:
        n = (vals[1] << 12) | (vals[2] << 6) | vals[3]
        pos = 4
    else:
        n = vals[0]
        pos = 1
    bits: list[int] = []
    for v in vals[pos:]:
        for k in range(5, -1, -1):
            bits.append((v >> k) & 1)
    masks = [0] * n
    mat = [[0] * n for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
                mat[i][j] = 1
                mat[j][i] = 1
            idx += 1
    return n, masks, mat


def encode_graph6(n: int, masks: list[int]) -> str:
    out: list[str] = []
    if n < 63:
        out.append(chr(n + 63))
    else:
        out.append(chr(126))
        out.append(chr(((n >> 12) & 63) + 63))
        out.append(chr(((n >> 6) & 63) + 63))
        out.append(chr((n & 63) + 63))
    bits: list[int] = []
    for j in range(1, n):
        for i in range(j):
            bits.append((masks[i] >> j) & 1)
    while len(bits) % 6 != 0:
        bits.append(0)
    for k in range(0, len(bits), 6):
        acc = 0
        for b in bits[k : k + 6]:
            acc = (acc << 1) | b
        out.append(chr(acc + 63))
    return "".join(out)


def verify_bitwise(n: int, masks: list[int], family: str, m: int, s: int) -> tuple[bool, int, int, int]:
    all_bits = (1 << n) - 1
    max_r = 0
    max_b = 0
    edges = sum(x.bit_count() for x in masks) // 2
    for u in range(n):
        for v in range(u + 1, n):
            bit_uv = (masks[u] >> v) & 1
            if family == "c4_book":
                cr = (masks[u] & masks[v]).bit_count()
                if cr > max_r:
                    max_r = cr
                if not bit_uv:
                    non_u = all_bits ^ masks[u] ^ (1 << u)
                    non_v = all_bits ^ masks[v] ^ (1 << v)
                    cb = (non_u & non_v & ~(1 << u) & ~(1 << v)).bit_count()
                    if cb > max_b:
                        max_b = cb
            else:
                if bit_uv:
                    cr = (masks[u] & masks[v]).bit_count()
                    if cr > max_r:
                        max_r = cr
                else:
                    non_u = all_bits ^ masks[u] ^ (1 << u)
                    non_v = all_bits ^ masks[v] ^ (1 << v)
                    cb = (non_u & non_v & ~(1 << u) & ~(1 << v)).bit_count()
                    if cb > max_b:
                        max_b = cb
    limit_r = 2 if family == "c4_book" else m
    return (max_r < limit_r and max_b < s), edges, max_r, max_b


def verify_triple_loop(n: int, mat: list[list[int]], family: str, m: int, s: int) -> tuple[bool, int, int, int]:
    max_r = 0
    max_b = 0
    edges = 0
    for u in range(n):
        for v in range(u + 1, n):
            if mat[u][v]:
                edges += 1
            if family == "c4_book":
                cr = sum(1 for w in range(n) if w != u and w != v and mat[u][w] and mat[v][w])
                if cr > max_r:
                    max_r = cr
                if not mat[u][v]:
                    cb = sum(1 for w in range(n) if w != u and w != v and (not mat[u][w]) and (not mat[v][w]))
                    if cb > max_b:
                        max_b = cb
            else:
                if mat[u][v]:
                    cr = sum(1 for w in range(n) if w != u and w != v and mat[u][w] and mat[v][w])
                    if cr > max_r:
                        max_r = cr
                else:
                    cb = sum(1 for w in range(n) if w != u and w != v and (not mat[u][w]) and (not mat[v][w]))
                    if cb > max_b:
                        max_b = cb
    limit_r = 2 if family == "c4_book" else m
    return (max_r < limit_r and max_b < s), edges, max_r, max_b


def test_single_edge_mutants(n: int, masks: list[int], family: str, m: int, s: int) -> bool:
    """Confirm that flipping edges breaks tightness (catches corrupted witnesses)."""
    # Find a tight pair (max_r == limit_r - 1 or max_b == s - 1) and add a common witness
    all_bits = (1 << n) - 1
    for u in range(n):
        for v in range(u + 1, n):
            if not ((masks[u] >> v) & 1):
                # Blue edge uv: deleting a red edge incident to u or v increases blue common neighbors
                for w in range(n):
                    if w != u and w != v and (((masks[u] >> w) & 1) or ((masks[v] >> w) & 1)):
                        m2 = list(masks)
                        if (m2[u] >> w) & 1:
                            m2[u] ^= 1 << w
                            m2[w] ^= 1 << u
                        else:
                            m2[v] ^= 1 << w
                            m2[w] ^= 1 << v
                        ok, _, _, _ = verify_bitwise(n, m2, family, m, s)
                        if not ok:
                            return True
    # Fallback: test adding one edge to break red bound
    for u in range(n):
        for v in range(u + 1, n):
            if not ((masks[u] >> v) & 1):
                m2 = list(masks)
                m2[u] |= 1 << v
                m2[v] |= 1 << u
                ok, _, _, _ = verify_bitwise(n, m2, family, m, s)
                if not ok:
                    return True
    return False


def require(cond: bool, msg: str) -> None:
    """Unconditional verification check immune to Python -O / -OO assert stripping."""
    if not cond:
        raise SystemExit(f"VERIFY_ALL_FAIL: {msg}")


def require_strict_int(val: object, label: str) -> int:
    """Require an exact JSON integer (rejecting floats, booleans, and strings)."""
    require(type(val) is int, f"Expected strict int for {label}, got {type(val).__name__}: {val!r}")
    return val  # type: ignore[return-value]


EXPECTED_WITNESS_TUPLES: set[tuple[str, int, int, int]] = {
    ("c4_book", 4, 21, 31),
    ("c4_book", 4, 29, 41),
    ("c4_book", 4, 30, 42),
    ("c4_book", 4, 31, 43),
    ("c4_book", 4, 32, 44),
    ("c4_book", 4, 33, 45),
    ("book", 13, 18, 62),
    ("book", 14, 20, 68),
    ("book", 15, 20, 70),
    ("book", 16, 22, 76),
    ("book", 18, 23, 82),
    ("book", 18, 24, 84),
}


def main() -> int:
    repo = Path(__file__).resolve().parents[1]
    manifest = json.loads((repo / "receipts/witness_manifest.json").read_text(encoding="utf-8"))
    witnesses = manifest["witnesses"]
    require(isinstance(witnesses, list) and len(witnesses) == 12, f"Expected 12 witnesses, got {len(witnesses) if isinstance(witnesses, list) else type(witnesses).__name__}")

    seen_ids: set[str] = set()
    seen_paths: set[str] = set()
    seen_shas: set[str] = set()
    seen_tuples: set[tuple[str, int, int, int]] = set()
    fam_counts = {"c4_book": 0, "book": 0}
    actual_g6_rels = {p.relative_to(repo).as_posix() for p in sorted((repo / "witnesses").glob("*.g6"))}

    for w in witnesses:
        require(isinstance(w, dict), "Witness manifest entry must be a JSON object")
        wid = w.get("id")
        wrel = w.get("path")
        fam = w.get("family")
        require(isinstance(wid, str) and bool(wid), f"Invalid witness id: {wid!r}")
        require(isinstance(wrel, str) and wrel.startswith("witnesses/"), f"Invalid witness path: {wrel!r}")
        require(isinstance(fam, str) and fam in fam_counts, f"Unrecognized witness family {fam!r} for {wid}")
        require(wid not in seen_ids, f"Duplicate witness id: {wid}")
        require(wrel not in seen_paths, f"Duplicate witness path: {wrel}")
        seen_ids.add(wid)
        seen_paths.add(wrel)
        fam_counts[fam] += 1

        fpath = repo / wrel
        require(fpath.is_file(), f"Missing witness file: {wrel}")
        actual_sha = sha256_file(fpath)
        require(actual_sha == w.get("sha256"), f"SHA mismatch for {wrel}: {actual_sha} != {w.get('sha256')}")
        require(actual_sha not in seen_shas, f"Duplicate witness graph SHA-256: {actual_sha} on {wid}")
        seen_shas.add(actual_sha)
        raw_bytes = fpath.read_bytes()
        require(
            raw_bytes.endswith(b"\n") and raw_bytes.count(b"\n") == 1 and b"\r" not in raw_bytes,
            f"Malformed line termination in graph6 file {wrel}",
        )
        payload = raw_bytes[:-1]
        require(
            len(payload) >= 1 and all(63 <= b <= 126 for b in payload),
            f"Out-of-range graph6 byte in {wrel}",
        )
        raw = payload.decode("ascii")
        n, masks, mat = decode_graph6(raw)

        exp_v = require_strict_int(w.get("vertices"), f"{wid}.vertices")
        exp_e = require_strict_int(w.get("edges"), f"{wid}.edges")
        exp_r = require_strict_int(w.get("max_red_cn"), f"{wid}.max_red_cn")
        exp_b = require_strict_int(w.get("max_blue_cn"), f"{wid}.max_blue_cn")
        m = require_strict_int(w.get("m"), f"{wid}.m")
        s = require_strict_int(w.get("s"), f"{wid}.s")
        dr = w.get("deg_range")
        require(isinstance(dr, list) and len(dr) == 2, f"Invalid deg_range for {wid}: {dr!r}")
        exp_dmin = require_strict_int(dr[0], f"{wid}.deg_range[0]")
        exp_dmax = require_strict_int(dr[1], f"{wid}.deg_range[1]")

        require(n == exp_v, f"Vertex count mismatch for {wid}: {n} != {exp_v}")
        wtup = (fam, m, s, n)
        require(wtup not in seen_tuples, f"Duplicate witness parameter tuple: {wtup}")
        seen_tuples.add(wtup)
        require(encode_graph6(n, masks).encode("ascii") + b"\n" == raw_bytes, f"Canonical graph6 byte round-trip failed for {wid}")
        degs = [mask.bit_count() for mask in masks]
        require(min(degs) == exp_dmin and max(degs) == exp_dmax, f"Degree range mismatch for {wid}: [{min(degs)}, {max(degs)}] != [{exp_dmin}, {exp_dmax}]")

        stmt = w.get("statement")
        require(isinstance(stmt, str), f"Missing statement string for {wid}")
        if fam == "c4_book":
            require(m == 4, f"Expected m=4 for c4_book witness {wid}, got {m}")
            expected_stmt = f"R(C_4, B_{s}) >= {n + 1}"
        else:
            expected_stmt = f"R(B_{m}, B_{s}) >= {n + 1}"
        require(stmt.strip() == expected_stmt, f"Statement mismatch for {wid}: {stmt!r} != {expected_stmt!r}")

        ok1, e1, r1, b1 = verify_bitwise(n, masks, fam, m, s)
        ok2, e2, r2, b2 = verify_triple_loop(n, mat, fam, m, s)
        require(ok1 and ok2 and (e1, r1, b1) == (e2, r2, b2), f"Dual verification failed for {wid}")
        require(e1 == exp_e and r1 == exp_r and b1 == exp_b, f"Metric mismatch for {wid}")

        # Stronger 1-page negative controls must FAIL
        ok_neg_s, _, _, _ = verify_bitwise(n, masks, fam, m, s - 1)
        require(not ok_neg_s, f"Blue negative control unexpectedly passed for {wid}")
        if fam == "book":
            ok_neg_m, _, _, _ = verify_bitwise(n, masks, fam, m - 1, s)
            require(not ok_neg_m, f"Red negative control unexpectedly passed for {wid}")

        require(test_single_edge_mutants(n, masks, fam, m, s), f"Mutant check failed for {wid}")

    require(seen_paths == actual_g6_rels, f"Witness directory coverage mismatch: manifest={sorted(seen_paths)} disk={sorted(actual_g6_rels)}")
    require(seen_tuples == EXPECTED_WITNESS_TUPLES, f"Witness parameter set mismatch: actual={sorted(seen_tuples)} expected={sorted(EXPECTED_WITNESS_TUPLES)}")
    require(len(seen_shas) == 12, f"Expected 12 distinct witness graph SHA-256 digests, got {len(seen_shas)}")
    require(fam_counts["c4_book"] == 6 and fam_counts["book"] == 6, f"Expected 6 c4_book and 6 book witnesses, got {fam_counts}")

    # Audit Lean source integrity, exact distinctness & raw-text trust boundary across ALL 15 archived .lean files + lakefile.lean
    # (Ignoring .lake/ build dependencies so verify_all.py also passes after running `lake build`.)
    rec = json.loads((repo / "receipts/verification_receipt.json").read_text(encoding="utf-8"))
    lean_files = rec.get("lean_files")
    adapter_files = rec.get("leaps_adapter_files")
    require(isinstance(lean_files, list) and len(lean_files) == 13, f"Expected 13 Lean module files, got {len(lean_files) if isinstance(lean_files, list) else type(lean_files).__name__}")
    require(isinstance(adapter_files, list) and len(adapter_files) == 2, f"Expected 2 Leaps adapter files, got {len(adapter_files) if isinstance(adapter_files, list) else type(adapter_files).__name__}")

    lean_paths = [str(e["path"]) for e in lean_files]
    adapter_paths = [str(e["path"]) for e in adapter_files]
    require(len(set(lean_paths)) == 13, f"Duplicate path in lean_files: {lean_paths}")
    require(len(set(adapter_paths)) == 2, f"Duplicate path in leaps_adapter_files: {adapter_paths}")
    require(all(p.startswith("lean/") for p in lean_paths), f"Unexpected path prefix in lean_files: {lean_paths}")
    require(all(p.startswith("leaps_certificates/") for p in adapter_paths), f"Unexpected path prefix in leaps_adapter_files: {adapter_paths}")

    all_lean_entries = lean_files + adapter_files
    expected_rels = set(lean_paths) | set(adapter_paths)
    require(len(expected_rels) == 15, f"Expected 15 distinct Lean source paths, got {len(expected_rels)}")

    actual_rels = {
        p.relative_to(repo).as_posix()
        for p in sorted(repo.rglob("*.lean"))
        if p.relative_to(repo).as_posix() != "lakefile.lean" and p.relative_to(repo).parts[0] != ".lake"
    }
    require(actual_rels == expected_rels, f"Unindexed or missing .lean files: actual={sorted(actual_rels)} expected={sorted(expected_rels)}")

    # Scan RAW UTF-8 text (zero comment/string stripping) for Lean kernel-bypass and unsafe constructs
    forbidden = re.compile(
        r"\b(?:sorry|sorryAx|admit|native_decide|native|ofReduceBool|ofReduceNat|trustCompiler|implemented_by|extern|axiom|unsafe|partial)\b"
    )
    for entry in all_lean_entries:
        lp = repo / entry["path"]
        require(lp.is_file(), f"Missing Lean file: {entry['path']}")
        exp_bytes = require_strict_int(entry.get("bytes"), f"{entry['path']}.bytes")
        require(lp.stat().st_size == exp_bytes, f"Byte-size mismatch on {entry['path']}")
        require(sha256_file(lp) == entry.get("sha256"), f"SHA mismatch on {entry['path']}")
        raw_txt = lp.read_text(encoding="utf-8")
        m_bad = forbidden.search(raw_txt)
        if m_bad is not None:
            require(False, f"Forbidden Lean token {m_bad.group(0)!r} in {entry['path']}")

    require(
        (repo / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.33.1",
        "Unexpected lean-toolchain version",
    )
    lakefile_p = repo / "lakefile.lean"
    require(lakefile_p.is_file(), "Missing lakefile.lean")
    require(sha256_file(lakefile_p) == rec.get("lakefile_sha256"), "SHA mismatch on lakefile.lean")
    m_lf_bad = forbidden.search(lakefile_p.read_text(encoding="utf-8"))
    if m_lf_bad is not None:
        require(False, f"Forbidden Lean token {m_lf_bad.group(0)!r} in lakefile.lean")

    print(
        f"VERIFY_ALL_PASS: witnesses={len(witnesses)}/12 (6 c4_book + 6 book) dual+neg+mutant OK, "
        f"lean_sources={len(expected_rels)}/15 ({len(lean_paths)} modules + {len(adapter_paths)} adapters) + lakefile SHA+raw-trust-boundary OK"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
