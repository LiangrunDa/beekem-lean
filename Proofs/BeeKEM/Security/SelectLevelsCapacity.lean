module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityUpstream

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Origin Finset

variable {x : Draw P m q h} {v : BeeKEM.Sample (User m) P} {hh : 0 < h}
    {u : User m} {τ : Tape P} {c j d : Nat} {a : Address m q h} {p : P.PK}
    {s t : Security.Slot (User m)}

variable (ok : Allocated hh x v) (inj : Function.Injective (table x))

include ok inj

theorem upstream_bound (high : Bool) (given : Issued v d p) :
    (upstream q hh v high p).card + high.toNat ≤ 2^d := by
  induction d using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    cases d with
    | zero => exact upstream_zero ok inj given high
    | succ j =>
      obtain ⟨c,mem,u,τ,sent,lt,rfl⟩ := given.update
      let F := upstream q hh v high
      have step := upstream_step ok inj mem sent lt high
      dsimp only at step
      have low := ih j (Nat.lt_succ_self _) (issued_key mem sent lt.le)
      have peers := peers_bound F (show high.toNat ≤ 1 by cases high <;> decide)
        mem sent lt (fun d le _ hp ↦ ih d (Nat.lt_succ_of_le le) hp)
      unfold F at peers
      rw [pow_succ]
      omega

variable (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
include mem sent

local notation "d₀" => Tree.depth (v.net.materialize (v.net.dag.past c))
local notation "M" => plan q hh v c
local notation "i" => Repeated.slot q c

open Replay.Nearby (active mem_active)
open Neighborhood (Coord value)

def leafAddress (hh : 0 < h) : Coord m q → Address m q h
  | .inl b => init b
  | .inr j => focus j ⟨0,hh⟩

omit ok inj mem sent in
theorem leaf_injective : Function.Injective (leafAddress (m := m) (q := q) hh) := by
  rintro (b|r) (b'|r') eq <;> simp [leafAddress,init,focus] at eq ⊢ <;> exact eq

omit inj in
theorem leaf_reserved {a : Coord m q} (sel : value (M).leaves a = true) :
    Reserved hh v c (leafAddress hh a) := by
  cases a with
  | inl b =>
    change (M).initial b = true at sel
    simpa only [plan,leafAddress,decide_eq_true_eq] using sel
  | inr r =>
    exact marked_zero ok mem sent (of_decide_eq_true sel)

theorem active_capacity : (active i (M)).card + 1 ≤ 2^(d₀) := by
  let S := insert (Sum.inr i) (active i (M))
  have card : S.card = (active i (M)).card + 1 :=
    card_insert_of_notMem (fun h ↦ (mem_active.mp h).1 rfl)
  have bound := upstream_bound ok inj false (issued_key mem sent (le_refl (d₀)))
  rw [Bool.toNat_false,Nat.add_zero] at bound
  rw [← card]
  refine le_trans ?_ bound
  apply card_le_card_of_injOn (leafAddress hh) _ (leaf_injective.injOn)
  intro a ha
  have sel : value (M).leaves a = true := by
    rcases mem_insert.mp ha with rfl|hit
    · change decide (0 < (M).keep i) = true
      rw [top]
      exact decide_eq_true hh
    exact (mem_active.mp hit).2
  have used := root_covers mem sent (leaf_reserved ok mem sent sel)
  have zero : altitude (leafAddress hh a) = 0 := by cases a <;> rfl
  simpa only [mem_coe,zero,lt_self_iff_false,decide_false] using used

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage
