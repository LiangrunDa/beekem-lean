module

public import Proofs.BeeKEM.Security.RepeatedTarget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable {i j : Slot q}

def earlierSecret (side : Draw P q) (a : Bool) (j : Slot q) (pool : Earlier j → P.PK)
    (pk : P.PK) : P.SK :=
  Batch.Pool.byKey pool (fun r ↦ ((book side (!a)).1 (early j r)).2) ((book side (!a)).1 0).2 pk

def sessionKey (side : Draw P q) (u : Bool) (i : Slot q) (a : Bool) (j : Slot q)
    (pool : Earlier j → P.PK) (pk leaf : P.PK) : P.DK :=
  if a ≠ u ∧ j < i then P.share leaf (earlierSecret side a j pool pk)
    else P.share pk ((book side a).1 j.succ).2

variable {K : Keys P} {u a : Bool} {x : Sample P i} {pk : P.PK}

theorem earlier_secret (v : Valid K (overlay K u i x)) (ne : a ≠ u) (lt : j < i)
    (mem : pk ∈ List.ofFn (peers (overlay K u i x) a j)) :
    earlierSecret x.1.2 a j (peers (overlay K u i x) a j) pk = K.sk pk := by
  let pool := peers (overlay K u i x) a j
  let r := Batch.Pool.first pool pk mem
  have hr : key (overlay K u i x) (!a) (early j r) = pk := Batch.Pool.first_eq pool pk mem
  have h : (!a) = u := by cases a <;> cases u <;> simp_all
  have old : (book (overlay K u i x) (!a)).1 (early j r) = (book x.1.2 (!a)).1 (early j r) := by
    rw [h, prior_self K u x j lt r]
  rw [earlierSecret, Batch.Pool.byKey_mem _ _ mem]
  change ((book x.1.2 (!a)).1 (early j r)).2 = _
  rw [← old, ← (v (!a)).1 (early j r)]
  exact congrArg K.sk hr

theorem session_eq (v : Valid K (overlay K u i x)) (away : ¬ (a = u ∧ j = i))
    (mem : pk ∈ List.ofFn (peers (overlay K u i x) a j)) :
    sessionKey x.1.2 u i a j (peers (overlay K u i x) a j) pk (key (overlay K u i x) a j.succ) =
      P.share pk ((book (overlay K u i x) a).1 j.succ).2 := by
  rw [sessionKey]
  split
  · rename_i lt
    rw [earlier_secret v lt.1 lt.2 mem, ← (v a).1 j.succ]
    exact K.symmetry _ _
  · rename_i later
    rw [other_leaf K u x away later]

def simulate (side : Draw P q) (u : Bool) (i : Slot q) (vs : Fin 2 → Version P)
    (a : Bool) (j : Slot q) (pk : P.PK) : Patch P :=
  let keys := readKeys u i side vs
  let pool := prefixOf (P := P) (keys (!a)) j
  if a = u ∧ j = i then target pool vs pk
  else packet (keys a j.succ) ((book side a).2 j) pool pk
    (sessionKey side u i a j pool pk (keys a j.succ))

theorem simulate_eq (v : Valid K (overlay K u i x))
    (mem : pk ∈ List.ofFn (peers (overlay K u i x) a j)) :
    simulate x.1.2 u i (shown i x) a j pk = (generated (overlay K u i x) a j pk).path := by
  simp only [simulate, read_eq K u x, ← show peers (overlay K u i x) a j =
    prefixOf (P := P) (key (overlay K u i x) (!a)) j from rfl]
  split
  · rename_i atTarget
    obtain ⟨rfl, rfl⟩ := atTarget
    exact target_eq _ _ _ _ mem
  · rename_i away
    rw [session_eq v away mem, ← other_row K u x away]
    rfl

end Proofs.BeeKEM.Security.Live.Repeated
