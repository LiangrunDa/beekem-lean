module

public import Proofs.BeeKEMVariants.D1.Machine.RingTrace

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Ring

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Stage Birth

variable {Q M n k i j : ℕ} {q : Fin Q} {α β γ A : Type}
    (tr : Trace Q M α β γ A) {x : Fin M}

private theorem isSome_lookup (xs : List (ℕ × A)) (j : ℕ) :
    (xs.lookup j).isSome ↔ j ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rcases a with ⟨a,v⟩
    by_cases same : j = a
    · simp [same]
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr same,same,ih]

theorem available (k : ℕ) (le : n ≤ Q) (x : Fin M) (j : ℕ) :
    (lookup k (stream tr k x n) j).isSome ↔
      j ∈ D1Recovery.ids (tr.base n).state.hist x k := by
  rw [(stream_ok tr k le x).lookup_eq,←(stream_ok tr k le x).valid.snapshot_eq,
    stream_snapshot tr k le,isSome_lookup]
  simp [D1Correct.hold,List.map_map,Function.comp_def,D1Recovery.ids,Trace.base]

theorem mark_exists (k : ℕ) (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (key : (D1Correct.historical (tr.base n).state.hist i).key x = some j) :
    ∃ u, (stream tr k x n).mark j = some u := by
  have keep := D1Correct.full_keeps mem key
  rw [Retention.keep,Finset.mem_sort] at keep
  exact Option.isSome_iff_exists.mp ((stream_support tr k le x j).mpr keep)

theorem mark_serial {l : ℕ} {u v : Pointer} (le : n ≤ Q)
    (hit : (stream tr k x n).mark j = some u)
    (hit' : (stream tr l x n).mark j = some v) : u.serial = v.serial := by
  have h := ((stream_ok tr k le x).stamp j).trans ((stream_ok tr l le x).stamp j).symm
  rw [hit,hit'] at h
  exact Option.some.inj h

theorem historical_age {u : Pointer} (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (key : (D1Correct.historical (tr.base n).state.hist i).key x = some j)
    (hit : (stream tr k x n).mark j = some u) :
    (stream tr k x n).ring.head.count-1-u.serial =
      D1Recovery.age (tr.base n).state.hist i x := by
  have both (l : ℕ) : (full tr n x).length-1-u.serial < l ↔
      D1Recovery.age (tr.base n).state.hist i x < l := by
    obtain ⟨v,hv⟩ := mark_exists tr l le mem key
    rw [mark_serial tr le hit hv,←(stream_ok tr l le x).lookup_some_iff hv,
      available tr l le,D1Recovery.ids,D1Correct.last_keeps mem key]
  rw [(stream_ok tr k le x).valid.length]
  exact Nat.le_antisymm
    (Nat.le_of_lt_succ ((both _).mpr (Nat.lt_succ_self _)))
    (Nat.le_of_lt_succ ((both _).mp (Nat.lt_succ_self _)))

theorem pointer_age {u : Pointer} (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (key : (D1Correct.historical (tr.base n).state.hist i).key x = some j)
    (hit : (stream tr k x n).mark j = some u) :
    let s := (stream tr k x n).ring
    deref k s u = byAge k s (D1Recovery.age (tr.base n).state.hist i x) := by
  dsimp only
  have route := (stream_ok tr k le x).routed _ _ hit
  have lt := route.1
  rw [← historical_age tr le mem key hit,byAge]
  split
  · rw [route.read]
    congr 1
    omega
  rename_i no
  unfold Header.width at no
  exact stale u (by omega)

theorem age_available (k : ℕ) (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (key : (D1Correct.historical (tr.base n).state.hist i).key x = some j) :
    (lookup k (stream tr k x n) j).isSome ↔ D1Recovery.age (tr.base n).state.hist i x < k := by
  rw [available tr k le,D1Recovery.ids,D1Correct.last_keeps mem key]

theorem age_expired {u : Pointer} (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (key : (D1Correct.historical (tr.base n).state.hist i).key x = some j)
    (hit : (stream tr k x n).mark j = some u)
    (out : k ≤ D1Recovery.age (tr.base n).state.hist i x) :
    deref k (stream tr k x n).ring u = none := by
  exact stale u ((historical_age tr le mem key hit).symm ▸ out)

theorem full_length (le : n ≤ Q) (x : Fin M) :
    (full tr n x).length ≤ n := by
  rw [←(stream_ok tr 0 le x).valid.length,stream_count tr _ le]
  exact stream_history tr le x

theorem clamp (k : ℕ) (le : n ≤ Q) (x : Fin M) :
    snapshot (min k Q) (stream tr (min k Q) x n).ring =
      snapshot k (stream tr k x n).ring ∧
    lookup (min k Q) (stream tr (min k Q) x n) = lookup k (stream tr k x n) := by
  have small := stream_ok tr (min k Q) le x
  have big := stream_ok tr k le x
  have eq : (full tr n x).take (min k Q) = (full tr n x).take k := by
    rw [←List.take_take,List.take_of_length_le ((full_length tr le x).trans le)]
  constructor
  · rw [small.valid.snapshot_eq,big.valid.snapshot_eq,eq]
  funext j
  rw [small.lookup_eq,big.lookup_eq,eq]

theorem zero (le : n ≤ Q) (x : Fin M) :
    let s := stream tr 0 x n
    s.ring.head.width 0 = 0 ∧ (∀ a, s.ring.cells a = none) ∧
      (∀ j, lookup 0 s j = none) ∧ snapshot 0 s.ring = [] := by
  dsimp only
  have ok := stream_ok tr 0 le x
  exact ⟨by simp [Header.width],fun a ↦ ok.valid.outside a (by simp [Header.width]),
    fun j ↦ by simp [ok.lookup_eq],by simp [ok.valid.snapshot_eq]⟩

theorem not_full (le : n ≤ Q) (x : Fin M) (wide : (personal tr n x).card ≤ k) :
    let s := stream tr k x n
    s.ring.head.width k = (personal tr n x).card ∧ snapshot k s.ring = full tr n x := by
  dsimp only
  rw [stream_width tr k le,min_eq_left wide,(stream_ok tr k le x).valid.snapshot_eq]
  refine ⟨rfl,List.take_of_length_le ?_⟩
  rw [←(stream_ok tr k le x).valid.length,stream_count tr _ le]
  exact wide

end BeeKEMVariants.Dynamic.D1Ring
