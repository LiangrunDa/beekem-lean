module

public import Proofs.BeeKEM.Security.LiveAdaptiveFocusActors
public import Proofs.BeeKEM.Security.CommonIntervalValid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

variable {m q p r k more : Nat} {a b : User m} {xs : List (User m)} {watch : Watch}
    {tr : Transcript (User m)} {i : Wide.Slot q}

def edge (p more : Nat) := target p more + (more + 1)

def low (q p : Nat) : Wide.Slot q := Repeated.slot q (p+3)
def high (q p more : Nat) : Wide.Slot q := Repeated.slot q (edge p more)

def menu (a : User m) (p more q : Nat) : Common.Menu m q 1 where
  mask _ := Interval.mask (some a) (low q p) (high q p more)
  fallback := 0

theorem capacity (p more r : Nat) : edge p more ≤ Broadcast.capacity more p r + 1 := by
  unfold edge target Broadcast.capacity
  omega

theorem high_val (room : edge p more ≤ q+1) : (high q p more).val + 1 = edge p more := by
  rw [high, Repeated.slot_val room]
  unfold edge
  omega

theorem low_val (room : edge p more ≤ q+1) : (low q p).val = p+2 := by
  have small : p+3 ≤ q+1 := by unfold edge target at room; omega
  rw [low, Repeated.slot_val small]
  rfl

structure Range (a : User m) (p more : Nat) (tr : Transcript (User m)) : Prop where
  active : ∃ u c, Query.challenge u c (edge p more) ∈ tr.log ∧ Query.update u (edge p more) ∈ tr.log
  between : ∀ u c e, Query.challenge u c e ∈ tr.log → target p more ≤ e ∧ e ≤ edge p more
  recover : ∀ {q : Nat} (i : Wide.Slot q), i.val+1 = edge p more →
    ∃ lo : Wide.Slot q, lo.val = p+2 ∧ Interval.Recovery tr.dag tr.log lo i a

theorem Range.valid (run : Range a p more tr) (room : edge p more ≤ q+1)
    (log : Timing.Actual tr.dag tr.log) (safe : BeePred tr.dag k tr.log) :
    Common.ValidMask (Common.all m) k tr ((menu a p more q).mask 0) := by
  have num := high_val room
  obtain ⟨u, c, ask, sent⟩ := run.active
  rw [← num] at ask sent
  have latest : Common.Interval.Latest (Common.all m) tr.log (high q p more) := by
    refine ⟨⟨⟨u,c,rfl,ask⟩,u,sent⟩, ?_⟩
    rintro j ⟨⟨v,d,_,hit⟩,_⟩
    exact Fin.le_iff_val_le_val.mpr (Nat.le_of_succ_le_succ ((run.between v d _ hit).2.trans_eq num.symm))
  have later : Common.Interval.After (Common.all m) tr.log (low q p) := by
    rintro j ⟨⟨v,d,_,hit⟩,_⟩
    have first := (run.between v d _ hit).1
    rw [Fin.le_iff_val_le_val, low_val room]
    unfold target at first
    omega
  obtain ⟨lo, val, ready⟩ := run.recover _ num
  have same : lo = low q p := Fin.ext (val.trans (low_val room).symm)
  subst lo
  exact Common.Interval.valid_of_recovery log safe latest later ready

theorem Range.chosen (run : Range a p more tr) (room : edge p more ≤ q+1)
    (log : Timing.Actual tr.dag tr.log) (safe : BeePred tr.dag k tr.log) :
    (menu a p more q).chosen k (Common.all m) tr = true :=
  ((menu a p more q).chosen_iff _ _ tr).mpr ⟨0,run.valid room log safe⟩

theorem range_of_reached (run : Reached P a b xs p r watch tr.dag tr.log) :
    Range a p xs.length tr := by
  have last : xs.length+1 < (a :: b :: xs).length := by simp
  have member := item (target p xs.length) last
  constructor
  · exact ⟨_, _, run.event member⟩
  · intro u c e asked
    obtain ⟨_, eq, _⟩ := run.shape
    rw [eq] at asked
    obtain ⟨first, bound, _⟩ := List.mem_zipIdx (entries run.unique asked).1
    refine ⟨first, ?_⟩
    rw [List.length_cons, List.length_cons] at bound
    unfold edge
    omega
  · intro l i eq
    apply run.interval
    rw [eq]
    exact ⟨_,member⟩
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
