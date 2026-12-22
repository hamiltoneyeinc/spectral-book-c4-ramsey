import Lake
open Lake DSL

package unifiedRamsey where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.1"

@[default_target]
lean_lib UnifiedRamsey where
  srcDir := "lean"
  roots := #[
    `UniversalRamsey,
    `BurndownWeapons,
    `Gap5RegularScout,
    `C4Book29_30,
    `C4Book31_32,
    `C4Book32_33_21,
    `Gap6ClosureEven,
    `Gap6ClosureEvenExt,
    `Gap5ClosureEven,
    `Gap5ClosureOdd,
    `Gap5ClosureOddExt,
    `Gap5ClosureExt2,
    `Gap5ClosureExt3
  ]
