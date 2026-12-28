module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsLatest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows

open List
open Cost (Tick ViewBound)
open IdealSecret SingleChallenge Wide Wide.Select

variable {m q d k n : Nat} {g : DAG} {qs : List (Query (User m))}
    {t : Transcript (User m)}

open Phase.Learning (Replayed)
open Phase.Traffic (prefix_clear)
open Phase.Traffic.Bands (truncate run_take)

theorem passes_iff (len : qs.length ≤ q+1) :
    Passes q qs ↔ ∀ front, front <+: qs → (probe m q (replay front) front).value = true :=
  ⟨fun ok _ sub ↦ (entry_iff (sub.length_le.trans len)).mpr (ok _ sub),
    fun ok _ sub ↦ (entry_iff (sub.length_le.trans len)).mp (ok _ sub)⟩

theorem failure_iff (len : qs.length ≤ q+1) :
    ¬ Passes q qs ↔ ∃ front r, (front ++ [r]) <+: qs ∧
      (probe m q (replay (front ++ [r])) (front ++ [r])).value = false := by
  rw [passes_iff len]
  constructor
  · intro bad
    push Not at bad
    obtain ⟨s,sub,no⟩ := bad
    have ne : s ≠ [] := by
      intro eq
      rw [eq,probe_nil] at no
      contradiction
    refine ⟨s.dropLast,s.getLast ne,?_⟩
    rw [List.dropLast_concat_getLast ne]
    exact ⟨sub,Bool.eq_false_iff.mpr no⟩
  rintro ⟨s,r,sub,bad⟩ ok
  have yes := ok _ sub
  rw [bad] at yes
  contradiction

variable {P : Suite} {Ω : Type}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (b : Bool)

theorem restored (pr : qs <+: ((D.derived f).game.run A k w ω).log) :
    Replayed (entry qs) := by
  let B : Wide.Player P n m := fun y ↦ truncate (A y) qs.length
  let v := (D.derived f).game.run B k w ω
  have log : v.log = qs :=
    (run_take (D.derived f).game A k ω w qs.length).trans (prefix_iff_eq_take.mp pr).symm
  have last := Replayed.derived D f B k w ω.1 ω.2
  have rep : Replayed ⟨v.dag,v.log,false,false⟩ :=
    ⟨⟨last.serial,last.positive,last.prior,last.cold⟩,last.decoded⟩
  have dag : v.dag = replay v.log := replay_derived D k ω w B f
  rw [dag,log] at rep
  exact rep

theorem ready_prefix {front : List (Query (User m))} (pre : front <+: qs)
    (pr : qs <+: ((D.derived f).game.run A k w ω).log) (ok : Ready q d qs) :
    Ready q d front :=
  prefix_clear (restored D f k ω w A (pre.trans pr)) (restored D f k ω w A pr)
    (stable_between D f k ω w A pre pr) (le_refl d) ok

theorem ready_latest (pr : qs <+: ((D.derived f).game.run A k w ω).log) :
    Ready q d (latest d qs) ↔
      ∀ front, front <+: qs → BeePred (replay front) d front → Ready q d front := by
  constructor
  · intro ok front sub safe
    exact ready_prefix D f k ω w A (latest_top sub safe) ((latest_pre _ _).trans pr) ok
  exact fun ok ↦ ok _ (latest_pre d qs) (latest_safe d qs)

theorem passes_latest (pr : qs <+: ((D.derived f).game.run A k w ω).log)
    (len : qs.length ≤ q+1) :
    Passes q qs ↔ ∀ d, 0 < d → d ≤ q+2 → Ready q d (latest d qs) := by
  constructor
  · intro all d pos _
    exact all _ (latest_pre d qs) d pos (latest_safe d qs)
  intro endChecks
  apply (passes_iff len).mpr
  intro front sub
  apply (probe_iff q (entry front)).mpr
  intro d pos le safe
  exact (ready_latest D f k ω w A pr).mp (endChecks d pos le) front sub safe

theorem margin_safe {front : List (Query (User m))} {r : Query (User m)} :
    (front ++ [r]) <+: margin k ((D.derived f).game.run A k w ω).log ↔
      (front ++ [r]) <+: ((D.derived f).game.run A k w ω).log ∧ BeePred (replay front) k front := by
  rw [margin_iff]
  constructor
  · rintro ⟨sub,old⟩
    exact ⟨sub,(stable_between D f k ω w A old (latest_pre _ _)).safe (latest_safe _ _)⟩
  rintro ⟨sub,good⟩
  exact ⟨sub,latest_top ((prefix_append _ [r]).trans sub) good⟩

theorem early_margin (lim : Game.QueryBound A (q+1)) :
    let t := (D.derived f).game.run A k w ω
    let z := (D.derived f).game.run ((protect (probe m q)).apply b A) k w ω
    Live.Monitor.Early k t z ↔ ¬ Passes q (margin k t.log) := by
  refine (protect_early_iff D f k ω w A (probe m q) b).trans ?_
  rw [failure_iff ((margin_pre _ _).length_le.trans (lim.length _ _ _ _))]
  simp only [margin_safe D f k ω w A,and_assoc]

theorem early_latest (lim : Game.QueryBound A (q+1)) :
    let t := (D.derived f).game.run A k w ω
    let z := (D.derived f).game.run ((protect (probe m q)).apply b A) k w ω
    Live.Monitor.Early k t z ↔
      ∃ d, 0 < d ∧ d ≤ q+2 ∧ ¬ Ready q d (latest d (margin k t.log)) := by
  refine (early_margin D f k ω w A b lim).trans ?_
  rw [passes_latest D f k ω w A (margin_pre _ _)
    ((margin_pre _ _).length_le.trans (lim.length _ _ _ _))]
  push Not
  rfl

theorem final_iff (d q : Nat) :
    let t := (D.derived f).game.run A k w ω
    Common.clear q (Common.all m) d t = true ↔
      ∀ front, front <+: t.log → ∀ j, j ≤ d → Ready q j front := by
  intro t
  have dag : t.dag = replay t.log := replay_derived D k ω w A f
  rw [← ready_iff dag]
  exact ⟨fun ok _ sub _ le ↦ down (t := entry _) (ready_prefix D f k ω w A sub (prefix_refl _) ok) le,
    fun all ↦ all t.log (prefix_refl _) d le_rfl⟩

theorem early_final (lim : Game.QueryBound A (q+1)) :
    let t := (D.derived f).game.run A k w ω
    let z := (D.derived f).game.run ((protect (probe m q)).apply b A) k w ω
    BeePred t.dag k t.log →
      (Live.Monitor.Early k t z ↔ ∃ d, 0 < d ∧ d ≤ q+2 ∧ ¬ Ready q d (latest d t.log)) := by
  intro t z safe
  have graph : t.dag = replay t.log := replay_derived D k ω w A f
  rw [graph] at safe
  refine (early_latest D f k ω w A b lim).trans ?_
  change (∃ d, 0 < d ∧ d ≤ q+2 ∧ ¬ Ready q d (latest d (margin k t.log))) ↔ _
  rw [margin_eq safe]

end Observe.Windows

end Proofs.BeeKEM.Security.Live.Agreement
