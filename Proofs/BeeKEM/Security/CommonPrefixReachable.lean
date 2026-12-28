module

public import Proofs.BeeKEM.Security.CommonPrefixSimulate
public import Proofs.BeeKEM.Security.GeneralRetained

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (mark : User m → Bool) (hh : 0 < h) (fill : P.SK)
    {K : Keys P} {e : P.SK ↪ Bits n} {x : Draw P m q h} {k : Nat}

def RequestOK (I : Public.Inputs (User m) P) (k : Nat) (s : Public.State (User m) P) :
    Request (User m) → Prop
  | .compromise u => I.initial u ∈ I.retained s.1 k u → mark u = false
  | .challenge u c => Public.read s u c = none
  | _ => True

theorem available_slot {i r : Nat} (pos : 0 < i) (prior : i < r) :
    (Repeated.slot q i).val < min (q+1) (r-1) := by
  unfold Repeated.slot
  split
  · simp only [lt_min_iff]
    omega
  · change 0 < min (q+1) (r-1)
    omega

theorem snapshot {s : Public.State (User m) P} (u : User m)
    (src : Wave.Verified ((generate m q h hh K e).publicInputs x) s.1)
    (valid : RequestOK mark ((generate m q h hh K e).publicInputs x) k s (.compromise u)) :
    let a := real mark (required q s (.compromise u)) x
    a.ready hh fill k s.1 (.compromise u) = true := by
  let I := (generate m q h hh K e).publicInputs x
  let d := required q s (.compromise u)
  let a := real mark d x
  have retained : (a.processor hh fill).retained s.1 k u = I.retained s.1 k u := rfl
  change ((a.processor hh fill).retained s.1 k u).all (known a.wallet) = true
  rw [retained, List.all_eq_true]
  intro p mem
  apply (available mark d x p).mpr
  rcases src.retained mem with eq | ⟨b, state, i, _, pos, earlier, _, key⟩
  · subst p
    exact .inl ⟨u, valid mem, rfl⟩
  · right
    refine ⟨Repeated.slot q i, ⟨0,hh⟩, ?_, ?_⟩
    · unfold d
      rw [required, state]
      exact available_slot pos earlier
    · rw [key]
      simp only [generate, Wide.tape, hh, ↓reduceDIte]

theorem request_permits {s : Public.State (User m) P} (r : Request (User m))
    (src : Wave.Verified ((generate m q h hh K e).publicInputs x) s.1)
    (ok : RequestOK mark ((generate m q h hh K e).publicInputs x) k s r) :
    (real mark (required q s r) x).permits hh fill k s r = true := by
  rw [Stock.permits, Bool.and_eq_true]
  constructor
  · cases r with
    | compromise u => exact snapshot mark hh fill u src ok
    | update u =>
      cases eq : s.1 with
      | none => rfl
      | some b =>
        cases key : ((b.tree u).key u).isSome <;>
          simp [Stock.ready, required, eq, key, present_iff]
    | _ => cases s.1 <;> rfl
  · cases r with
    | challenge u c =>
      change Public.read s u c = none at ok
      simp [Stock.accepts, Public.Inputs.plain, Public.fetch, ok]
    | reveal u c =>
      cases eq : Public.read s u c <;>
        simp [Stock.accepts, Public.Inputs.plain, Public.fetch, required, eq, present_iff]
    | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
