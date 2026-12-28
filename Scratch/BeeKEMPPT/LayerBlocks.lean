import Scratch.BeeKEMPPT.Research.fresh_probability.TraceCover

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal

/-- Focus and all coin tapes of a layer, before looking up representatives. -/
abbrev Layer (N l c : ℕ) := Bits l × (Fin N → Bits c)

variable {D : ℕ} (b : Fin D → Bool) (N l c : ℕ)

abbrev Common := Tail N l × ({j : Fin D // b j = true} → Layer N l c)
abbrev Fresh := ({j : Fin D // ¬ b j = true} → Layer N l c)

def divide : Bits (Record.length D N l c) ≃ Common b N l c × Fresh b N l c :=
  let rows : Tail D l × Record.Coins D N c ≃ (Fin D → Layer N l c) :=
    ((Equiv.refl _).prodCongr (Equiv.curry (Fin D) (Fin N) (Bits c))).trans
      (Equiv.arrowProdEquivProdArrow (Fin D) (fun _ => Bits l)
        (fun _ => Fin N → Bits c)).symm
  let fork := Equiv.piEquivPiSubtypeProd (fun j => b j = true) (fun _ => Layer N l c)
  ((Record.unpack D N l c).trans ((Equiv.refl _).prodCongr (rows.trans fork))).trans
    (Equiv.prodAssoc _ _ _).symm

variable {b N l c}

def atLayer (t : Bits (Record.length D N l c)) (j : Fin D) : Layer N l c :=
  let s := Record.unpack D N l c t
  (s.2.1 j, fun i => s.2.2 (j,i))

theorem original (u : Common b N l c) (v : Fresh b N l c) :
    (Record.unpack D N l c ((divide b N l c).symm (u,v))).1 = u.1 :=
  congrArg (fun p => p.1.1) ((divide b N l c).apply_symm_apply (u,v))

theorem common (u : Common b N l c) (v : Fresh b N l c) (j : Fin D) (hj : b j = true) :
    atLayer (N := N) (l := l) (c := c) ((divide b N l c).symm (u,v)) j = u.2 ⟨j,hj⟩ :=
  congrArg (fun p => p.1.2 ⟨j,hj⟩) ((divide b N l c).apply_symm_apply (u,v))

theorem fresh (u : Common b N l c) (v : Fresh b N l c) (j : Fin D) (hj : ¬ b j = true) :
    atLayer (N := N) (l := l) (c := c) ((divide b N l c).symm (u,v)) j = v ⟨j,hj⟩ :=
  congrArg (fun p => p.2 ⟨j,hj⟩) ((divide b N l c).apply_symm_apply (u,v))

theorem average (b : Fin D → Bool) (N l c : ℕ)
    (f : Bits (Record.length D N l c) → ℝ) :
    (𝔼 t, f t) = 𝔼 u, 𝔼 v, f ((divide b N l c).symm (u,v)) := by
  let e := divide b N l c
  refine Eq.trans ?_ (uniform_product (fun p => f (e.symm p)))
  exact (Fintype.expect_equiv e.symm _ _ (fun _ => rfl)).symm

end Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit
end
