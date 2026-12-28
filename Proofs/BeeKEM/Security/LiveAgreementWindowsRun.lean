module

public import Proofs.BeeKEM.Security.LiveAgreementWindows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows

open List
open IdealSecret SingleChallenge Wide Wide.Select

variable {m q d k n : Nat} {g : DAG} {qs : List (Query (User m))}
    {t : Transcript (User m)}

def entry (qs : List (Query (User m))) : Transcript (User m) :=
  ⟨replay qs,qs,false,false⟩

def Ready (q d : Nat) (qs : List (Query (User m))) : Prop :=
  Common.clear q (Common.all m) d (entry qs) = true

def Passes (q : Nat) (qs : List (Query (User m))) : Prop :=
  ∀ front, front <+: qs → ∀ d, 0 < d → BeePred (replay front) d front → Ready q d front

theorem entry_iff (len : qs.length ≤ q+1) :
    (probe m q (replay qs) qs).value = true ↔
      ∀ d, 0 < d → BeePred (replay qs) d qs → Ready q d qs :=
  probe_all (t := entry qs) len

theorem ready_iff {d q : Nat} (eq : t.dag = replay t.log) :
    Ready q d t.log ↔ Common.clear q (Common.all m) d t = true := by
  unfold Ready entry
  rw [← eq]
  rfl

theorem denied_iff (q : Nat) (qs : List (Query (User m))) :
    (probe m q (replay qs) qs).value = false ↔
      ∃ d, 0 < d ∧ d ≤ q+2 ∧ BeePred (replay qs) d qs ∧ ¬ Ready q d qs := by
  rw [← Bool.not_eq_true]
  have eq : (probe m q (replay qs) qs).value = true ↔
      ∀ d, 0 < d → d ≤ q+2 → BeePred (replay qs) d qs → Ready q d qs :=
    probe_iff q (entry qs)
  rw [eq]
  push Not
  rfl

variable {P : Suite} {Ω : Type}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (b : Bool)

theorem covered (lim : Game.QueryBound A (q+1)) (pos : 0 < k) :
    let t := (D.derived f).game.run ((protect (probe m q)).apply b A) k w ω
    BeePred t.dag k t.log → Common.clear q (Common.all m) k t = true := by
  intro t safe
  have short : t.log.length ≤ q+1 :=
    (applied_prefix (protect (probe m q)) (D.derived f).game k ω w A b).length_le.trans
      (lim.length _ _ _ _)
  exact (probe_all short).mp (protect_run D f k ω w A (probe m q) b (probe_nil ..)) k pos safe

theorem unchanged (lim : Game.QueryBound A (q+1)) :
    (D.derived f).game.run ((protect (probe m q)).apply b A) k w ω =
      (D.derived f).game.run A k w ω ↔
    Passes q ((D.derived f).game.run A k w ω).log := by
  rw [protect_iff]
  have upper := lim.length (D.derived f).game k w ω
  constructor
  · intro ok front sub
    apply (entry_iff (sub.length_le.trans upper)).mp
    by_cases none : front = []
    · subst front
      exact probe_nil ..
    exact ok front sub none
  exact fun ok front sub _ ↦
    (entry_iff (sub.length_le.trans upper)).mpr (ok front sub)

theorem retained (lim : Game.QueryBound A (q+1)) :
    Passes q ((D.derived f).game.run ((protect (probe m q)).apply b A) k w ω).log := by
  intro front sub
  have old := sub.trans (applied_prefix (protect (probe m q)) (D.derived f).game k ω w A b)
  apply (entry_iff (old.length_le.trans (lim.length _ _ _ _))).mp
  by_cases none : front = []
  · subst front
    exact probe_nil ..
  exact protect_prefix D f k ω w A (probe m q) b front sub none

theorem early_iff (q : Nat) :
    let t := (D.derived f).game.run A k w ω
    let z := (D.derived f).game.run ((protect (probe m q)).apply b A) k w ω
    Live.Monitor.Early k t z ↔
      ∃ front r, (front ++ [r]) <+: t.log ∧ BeePred (replay front) k front ∧
        ∃ d, 0 < d ∧ d ≤ q+2 ∧ BeePred (replay (front ++ [r])) d (front ++ [r]) ∧
          ¬ Ready q d (front ++ [r]) := by
  refine (protect_early_iff D f k ω w A (probe m q) b).trans ?_
  simp only [denied_iff]

end Observe.Windows

end Proofs.BeeKEM.Security.Live.Agreement
