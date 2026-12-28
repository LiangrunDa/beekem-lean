module

public import Proofs.BeeKEM.Security.CommonPackSyntaxList

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

open IdealSecret

variable {m q B N W : Nat} {Ω : Type} {P : Suite} {n : Nat}

def preset (masks : Fin B → Mask m q) : Online m q B where
  initial i := (masks i).initial
  read i s _ := (masks i).row s

theorem check_of_masks (S : Form (User m)) (F : Feature m q W) (use : Access m)
    (pos : 0 < B) (masks : Fin B → Mask m q)
    (valid : ∀ k, 1 ≤ k → ∀ t ∈ S.scored k, ∃ i, ValidMask use k t (masks i)) :
    S.checkAll F use B = true := by
  rw [S.checkAll_iff _ _ _ pos]
  intro k hk
  refine (S.build_iff _ _ _ _ pos).mpr ⟨Feature.tabulate W (preset masks),?_⟩
  intro t hit
  obtain ⟨i,ok⟩ := valid k hk t hit
  refine ⟨i,?_⟩
  rw [F.plan_eq]
  exact ok

theorem check_lines (rs : Fin N → List (Request (User m))) (F : Feature m q W)
    (use : Access m) (pos : 0 < B) (masks : Fin B → Mask m q)
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (x : Ω) (y : Nat → Bits n) (world : Nat → Bool)
    (valid : ∀ i k, 1 ≤ k →
      let t := (D.derived f).game.run (Growing.play (rs i) (fun _ ↦ true)) k world (x,y)
      Game.Accept k true t → ∃ j, ValidMask use k (Public.visible t) (masks j)) :
    (lines rs).checkAll F use B = true := by
  apply check_of_masks _ _ _ pos masks
  intro k hk t hit
  have win := ((Form.mem_scored k t).mp hit).2
  obtain ⟨i,eq⟩ := lines_scored D f k x y world hit
  rw [← eq] at win ⊢
  exact valid i k hk win

def reference (m : Nat) : Data (User m) Unit UnitSuite 0 where
  anchor := 0
  keys _ := Header.keys Unit
  initial _ _ := ()
  tape _ _ _ := ⟨fun _ ↦ (),fun _ ↦ (),fun _ _ ↦ ()⟩
  encode := ⟨fun _ _ ↦ false,fun _ _ _ ↦ Subsingleton.elim _ _⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
