module

public import Proofs.BeeKEM.Security.CommonIntervalTemplate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Template

open Neighborhood (Coord value)
open CoveringArray (Agrees)
open Lottery.Retry (wire read)

variable {m q k d L : Nat} {t : Transcript (User m)} {use : Access m}
    {M : Mask m q} {s : Finset (Coord m q)} {v : CoveringArray.Row (Coord m q)}

def unrestricted (m q : Nat) : Template m q 1 (m+1+(q+1)) where
  build _ x := Pins.mask (read m q x)
  fallback := 0

def layout (F : Fin L → Lottery.Sharing.Layout m q) (pos : 0 < L) :
    Template m q L (m+1+(q+1)) where
  build j x := Pins.mask ((F j).read (read m q x))
  fallback := ⟨0, pos⟩

theorem works_of_enough (ok : Pins.Enough use k t s v) (small : s.card ≤ d) :
    (unrestricted m q).Works k use t d 0 := by
  refine ⟨s.image (wire m q), fun j ↦ v ((wire m q).symm j), Finset.card_image_le.trans small,
    ?_⟩
  intro x agree
  apply ok
  intro a ha
  have eq := agree _ (Finset.mem_image_of_mem (wire m q) ha)
  simpa only [unrestricted, Lottery.Retry.read, Pins.value_mask, Equiv.symm_apply_apply] using eq

theorem supports_iff :
    (unrestricted m q).Supports k use t d ↔
      ∃ M : Mask m q, ValidMask use k t M ∧ (Pins.fixed k t M).card ≤ d := by
  rw [← Pins.sparse_iff]
  constructor
  · rintro ⟨_, spots, pattern, small, works⟩
    refine ⟨spots.image (wire m q).symm, read m q pattern, Finset.card_image_le.trans small, ?_⟩
    intro R agree
    let x := fun j ↦ value R ((wire m q).symm j)
    have ok : Agrees spots pattern x := by
      intro j hj
      have eq := agree _ (Finset.mem_image_of_mem (wire m q).symm hj)
      simpa only [x, Lottery.Retry.read, Equiv.apply_symm_apply] using eq
    have same : read m q x = value R := by
      funext a
      simp [x, Lottery.Retry.read]
    simpa only [unrestricted, same, Pins.mask_value] using works x ok
  · rintro ⟨s, v, small, ok⟩
    exact ⟨_, works_of_enough ok small⟩

theorem supports_of_least (pass : clear q use k t = true)
    (small : (Pins.positions q use k t).card ≤ d) :
    (unrestricted m q).Supports k use t d :=
  ⟨_, works_of_enough (Pins.enough pass) small⟩

theorem not_scarce_of_least (pass : clear q use k t = true)
    (small : (Pins.positions q use k t).card ≤ d) :
    ¬ Sample.scarce (unrestricted m q).menu k use t (2^d) := by
  simpa only [one_mul] using (supports_of_least pass small).not_scarce

variable {F : Fin L → Lottery.Sharing.Layout m q} (pos : 0 < L) {j : Fin L}

theorem works_of_layout (ok : Pins.Enough use k t s v)
    (fits : (F j).fits s v = true) (small : ((F j).need s).card ≤ d) :
    (layout F pos).Works k use t d j := by
  let req := (F j).request s v
  refine ⟨((F j).need s).image (wire m q), fun l ↦ req ((wire m q).symm l),
    Finset.card_image_le.trans small, ?_⟩
  intro x agree
  have held : Agrees ((F j).need s) req (read m q x) := by
    intro c hc
    have eq := agree _ (Finset.mem_image_of_mem (wire m q) hc)
    simpa only [Lottery.Retry.read, Equiv.symm_apply_apply] using eq
  apply ok
  intro a ha
  rw [layout, Pins.value_mask]
  exact (F j).matched s v fits held a ha

theorem layout_of_valid (ok : ValidMask use k t M)
    (fits : (F j).fits (Pins.fixed k t M) (value M) = true)
    (small : ((F j).need (Pins.fixed k t M)).card ≤ d) :
    (layout F pos).Works k use t d j :=
  works_of_layout pos (Pins.fixed_enough ok) fits small

theorem layout_of_least (pass : clear q use k t = true)
    (fits : (F j).fits (Pins.positions q use k t) (value (least q use t)) = true)
    (small : ((F j).need (Pins.positions q use k t)).card ≤ d) :
    (layout F pos).Works k use t d j :=
  works_of_layout pos (Pins.enough pass) fits small

theorem not_scarce_of_layout (pass : clear q use k t = true)
    (fits : (F j).fits (Pins.positions q use k t) (value (least q use t)) = true)
    (small : ((F j).need (Pins.positions q use k t)).card ≤ d) :
    ¬ Sample.scarce (layout F pos).menu k use t (L * 2^d) :=
  Supports.not_scarce ⟨j, layout_of_least pos pass fits small⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Template
