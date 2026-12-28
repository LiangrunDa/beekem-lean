module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmStopChoice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Cost (Tick)
open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n p q r h u k : Nat}
open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Common.Route.Adaptive.Meter.Past (pairs)
open scoped ENNReal

variable (test : Test P) (hh : 0 < h)

def cell (j : Nat) : Address m q h := focus (Repeated.slot q j) ⟨0,hh⟩

def miss : Set (Pair P) := {z | (test z.2).value = false}

def silence (p : Nat) (x : Draw P m q h) : Prop :=
  ∀ j, 0 < j → j ≤ p → x.1 (cell hh j) ∈ miss test

theorem newest (x : Draw P m q h) (a : User m) {j : Nat} (before : 0 < j) (pos : 0 < k) :
    (signal test (reports hh k a (Common.Route.Adaptive.tape x) j)).value =
      (test (x.1 (cell hh j)).2).value := by
  cases j with
  | zero => omega
  | succ j =>
    cases k with
    | zero => omega
    | succ k =>
      rw [reports, pairs, List.ofFn_succ, List.cons_append, List.take_succ_cons]
      rfl

theorem silent (x : Draw P m q h) (a : User m) (pos : 0 < k) :
    clear test (reports hh k a (Common.Route.Adaptive.tape x)) 0 p ↔ silence test hh p x := by
  rw [clear, Nat.zero_add, silence]
  exact forall_congr' fun j ↦ forall_congr' fun lo ↦ forall_congr' fun _ ↦
    iff_of_eq (congrArg (· = false) (newest test hh x a lo pos))

def rows (m q p : Nat) : Finset (Address m q h) :=
  (Finset.range p).image fun i ↦ cell hh (i+1)

theorem rows_size (m : Nat) (lim : p ≤ q+1) : (rows hh m q p).card = p := by
  rw [rows, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj equal
  have same : Repeated.slot q (i+1) = Repeated.slot q (j+1) :=
    (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj equal))).1
  have vals := congrArg Fin.val same
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  rw [Repeated.slot_val (by omega), Repeated.slot_val (by omega)] at vals
  exact vals

theorem rect (m q p : Nat) :
    {x : Draw P m q h | silence test hh p x} =
      ((rows hh m q p : Set (Address m q h)).pi (fun _ ↦ miss test)) ×ˢ Set.univ := by
  ext ⟨x,y⟩
  constructor
  · intro quiet
    refine ⟨?_, Set.mem_univ _⟩
    rintro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact quiet _ (Nat.succ_pos _) (Finset.mem_range.mp hi)
  · intro h j lo hi
    apply h.1
    exact Finset.mem_image.mpr ⟨j-1, Finset.mem_range.mpr (by omega),
      congrArg (cell hh) (Nat.sub_add_cancel lo)⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

    (S : Sources P Unit)

theorem probability (m : Nat) (lim : p ≤ q+1) :
    (draws S m q h).real {x | silence test hh p x} = S.pairs.real (miss test) ^ p := by
  rw [rect, measureReal_def, draws, namesLaw, Measure.prod_prod, Measure.pi_pi_finset]
  simp only [measure_univ, mul_one, Finset.prod_const, rows_size hh m lim, ENNReal.toReal_pow]
  rfl

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop
