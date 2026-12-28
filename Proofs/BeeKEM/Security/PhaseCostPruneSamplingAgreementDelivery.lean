module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingAgreementSecure
public import Proofs.BeeKEM.Security.LiveAgreementReceipt
public import Proofs.BeeKEM.Security.PhaseCostPruneSimultaneous

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling

open IdealSecret Wide Wide.Select MeasureTheory Batch.Path
open Oracle.RandomBits
open scoped ENNReal

open Lottery.AddressSampler (finite)

namespace Setup

variable {P : Nat → Suite} {bits : Nat → Nat} (A : Setup P bits)

variable {m q h : Nat → Nat} {hh : ∀ z, 0 < h z}

theorem works_of_agreement {z : Nat} {x : Draw (P z) (m z) (q z) (h z)}
    (all : Agreement.Universal (hh z) (A.K z) (A.e z) x) :
    A.Works m q h hh z x := by
  intro y k w B lim
  have raw := all.original lim k y w
  exact ⟨⟨raw.final,raw.clean⟩,fun f ↦ ⟨(all f B lim k y w).final,(all f B lim k y w).clean⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem operational_of_honest (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible A.honestError) :
    A.Operational m q h hh := by
  rw [funext A.honest_eq] at small
  exact A.operational_of_actual pm pq ph room small

theorem operational_of_check (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : A.Fast) (hk : A.Check)
    (correct : Negligible A.error) : A.Operational m q h hh :=
  A.operational_of_honest pm pq ph room (A.from_check ok hk correct)

theorem honest_certified (m q h : Nat → Nat) (z : Nat)
    (perfect : ∀ x, A.actualFailure z x = false) (i : A.Ticket m q h z) :
    A.verify m q h z i = true := by
  have none : A.honestError z = 0 := by simp [honestError,perfect]
  have le := A.rejection_bound m q h z
  rw [← A.honest_eq,none,mul_zero] at le
  by_contra no
  have atom : finite (A.Ticket m q h z) {i} ≤ A.rejection m q h z :=
    measure_mono (Set.singleton_subset_iff.mpr (show A.verify m q h z i = false by
      rwa [← Bool.not_eq_true]))
  have impossible := atom.trans le
  rw [finite,Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i)] at impossible
  exact (ENNReal.inv_pos.mpr (by finiteness)).not_ge impossible

theorem honest_run (m q h : Nat → Nat) (z : Nat) (hh : 0 < h z)
    (room : Nat.clog 2 (q z+2) ≤ h z)
    (perfect : ∀ x, A.actualFailure z x = false) (i : A.Ticket m q h z) :
    Agreement.Universal hh (A.K z) (A.e z) (A.T.draws m q h z i) :=
  A.verified m q h z hh room i (A.honest_certified m q h z perfect i)

open Agreement (journal Corresponds Frame)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK] in
theorem verified_delivery (m q h : Nat → Nat) (z : Nat) (hh : 0 < h z)
    (room : Nat.clog 2 (q z+2) ≤ h z)
    (d : A.Ticket m q h z) (good : A.verify m q h z d = true)
    (f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    {B : Wide.Player (P z) (bits z) (m z)} (lim : Game.QueryBound B (q z+1))
    (k : Nat) (t : Nat → Bits (bits z)) (w : Nat → Bool)
    {pre tail : List (Frame (User (m z)) (Draw (P z) (m z) (q z) (h z)) (P z) (bits z))}
    {v : Frame (User (m z)) (Draw (P z) (m z) (q z) (h z)) (P z) (bits z)} {i : Nat}
    (part : journal ((generate (m z) (q z) (h z) hh (A.K z) (A.e z)).derived f).game
      k (A.T.draws m q h z d,t) w B = pre ++ v :: tail)
    (got : v.answer.reply = .inl (.delivered i)) :
    ∃ p ∈ pre, Corresponds k i p v :=
  Agreement.receipt ((A.verified m q h z hh room d good) f B lim k t w) part got

end Setup

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling
