module

public import Proofs.BeeKEM.Security.CommonPackLabelSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {N m q : Nat} (B : Nat) (trace : Fin N → Transcript (User m))
    (cut : Slice m q) (use : Access m) (k : Nat)

def fromCode (r : Fin (B^N)) : Labeling (Fin N) m q B :=
  ⟨trace, finFunctionFinEquiv.symm r, cut, use⟩

def assign : Option (Fin (B^N)) :=
  (List.finRange (B^N)).find? fun r ↦ (fromCode B trace cut use r).check k

def fit : Option (Cache m q B) :=
  (assign B trace cut use k).map fun r ↦ (fromCode B trace cut use r).train

theorem fit_covers (pos : 0 < B) {C : Cache m q B} (ok : fit B trace cut use k = some C)
    (a : Fin N) :
    ((C.online.planWith cut).earliest pos k use).ok (trace a) = true := by
  obtain ⟨r,chosen,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold assign at chosen
  have hit := List.find?_some chosen
  exact (fromCode B trace cut use r).trained k pos hit a

theorem fit_iff (pos : 0 < B) :
    (fit B trace cut use k).isSome = true ↔
      ∃ D : Online m q B, ∀ a, ((D.planWith cut).earliest pos k use).ok (trace a) = true := by
  constructor
  · intro ok
    obtain ⟨C,h⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨C.online,fit_covers B trace cut use k pos h⟩
  intro existsD
  obtain ⟨g,clear⟩ := (exists_iff trace cut use k pos).mp existsD
  let r := finFunctionFinEquiv g
  have hit : (fromCode B trace cut use r).check k = true := by
    rw [check_iff]
    simpa only [fromCode,r,Equiv.symm_apply_apply] using clear
  rw [fit, Option.isSome_map]
  cases found : assign B trace cut use k with
  | none => exact (List.find?_eq_none.mp found r (List.mem_finRange r) hit).elim
  | some _ => rfl

theorem fit_iff_local (pos : 0 < B) :
    (fit B trace cut use k).isSome = true ↔
      ∃ group : Fin N → Fin B, (Labeling.mk trace group cut use).LocalChecks k :=
  (fit_iff B trace cut use k pos).trans (exists_iff_local trace cut use k pos)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
