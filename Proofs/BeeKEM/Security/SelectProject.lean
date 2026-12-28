module

public import Proofs.BeeKEM.Security.SelectRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Mask m q) (hh : 0 < h) (j : Slot q) (tab : Table P m q h)

def eligible (p : P.PK) := (search j (M.allow j) tab p).isSome

theorem eligible_iff (p : P.PK) :
    eligible M j tab p = true ↔ ∃ a, old j a ∧ M.allow j a = true ∧ tab a = p := by
  rw [eligible, Option.isSome_iff_ne_none, ne_eq, search_none, not_not]

def check (tab : Table P m q h) (op : Nat) := eligible M (Repeated.slot q op) tab

def route (p : P.PK) : Index m q h :=
  if eligible M j tab p then address j (M.allow j) tab p
  else code m q h (spare j ⟨0, hh⟩)

theorem routed (active : M.row j = true) (p : P.PK) :
    let a := (code m q h).symm (route M hh j tab p)
    old j a ∧ M.mark a = true := by
  unfold route
  split
  · rename_i good
    have key := (address_good j (M.allow j) tab ((eligible_iff M j tab p).mp good)).1
    exact ⟨address_old .., by simpa only [Mask.allow, active, Bool.not_true, Bool.false_or] using key⟩
  · simp only [Equiv.symm_apply_apply]
    exact ⟨trivial, rfl⟩

def label (ps : List P.PK) (v : Version P) : Version P :=
  { v with boxes := ps.zip (v.boxes.map Prod.snd) }

theorem label_map (ps : List P.PK) (f : P.PK → P.CT) (u v : P.PK) :
    label ps (Version.mk (P := P) u v (ps.map fun p ↦ (p, f p))) =
      Version.mk u v (ps.map fun p ↦ (p, f p)) := by
  simp only [label, List.map_map, Function.comp_def]
  congr 1
  induction ps <;> simp_all

def project (ps : List P.PK) (v : Version P) : Version P :=
  label ps (Batch.Pool.extract (ps.map (route M hh j tab)) v)

theorem project_apply (ps : List P.PK) (fill : P.SK) (a : Batch.Pair P)
    (c : Cells P m q h) (cut : Nat) (l : Fin h) :
    project M hh j tab ps (emit fill a (allKeys tab) c cut l) =
      ⟨(parentAt a c l).1, (c l).1.1, ps.map fun p ↦
        let r := route M hh j tab p
        (p, ciphertext fill a c cut l r (allKeys tab r))⟩ := by
  rw [project, extract_emit]
  simp only [label, List.map_map, Function.comp_def]
  congr 1
  induction ps <;> simp_all

theorem selected (ps : List P.PK) (fill : P.SK) (a : Batch.Pair P)
    (c : Cells P m q h) (cut : Nat) (l : Fin h)
    (ok : ∀ p ∈ ps, eligible M j tab p = true) :
    project M hh j tab ps (emit fill a (allKeys tab) c cut l) =
      Batch.Pool.extract (ps.map (address j (M.allow j) tab))
        (emit fill a (allKeys tab) c cut l) := by
  rw [project_apply, extract_emit, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p mem
  dsimp only [Function.comp_apply]
  rw [route, ite_eq_left (ok p mem),
    (address_good j (M.allow j) tab ((eligible_iff M j tab p).mp (ok p mem))).2]

end Proofs.BeeKEM.Security.Live.Wide.Select
