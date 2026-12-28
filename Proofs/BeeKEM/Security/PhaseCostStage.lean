module

public import Proofs.BeeKEM.Security.PhaseCostTicket
public import Proofs.BeeKEM.Security.PhaseIntegral

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Meter

open IdealSecret Wide
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (Code Tagged)
open Wide.Select.Lottery (Short)

variable {U σ : Type} [DecidableEq U] {P : Suite} {m n q Q N u b : Nat}
    {J : Partition Q N} (R : Schedule J) (k : Nat) (d : Seed n N Q)
    (A : Actor U (Answer U P n) σ)

def staged : Tick (Actor U (Answer U P n) (State U P σ)) :=
  let a := prepare R n d
  ⟨focus (cap Q k) a.value.1 a.value.2 A,a.steps+sampleCost n N Q+5⟩

theorem staged_value :
    (staged R k d A).value.player Q = Phase.stage J k d (A.player Q) := by
  simp only [staged,prepare_value,focus_cap]
  exact focus_value _ _ _ _ _

theorem staged_steps (fee : R.Within b) :
    (staged R k d A).steps ≤ setupCost n N Q b + 5 :=
  Nat.add_le_add_right (prepare_steps R fee d) 5

theorem staged_within (cheap : A.Within Q u) :
    (staged R k d A).value.Within Q (price Q u 9) :=
  focus_within _ _ _ A cheap

section Derived

variable {J : Partition (q+1) N} (R : Schedule J) (k : Nat)
    (d : Seed n N (q+1)) (B : Tagged P m n q σ)

def marked : Tick (Tagged P m n q (State (User m) P σ)) :=
  let a := prepare R n d
  let next := fun t ↦
    let code := B t
    (⟨focus (cap (q+1) k) a.value.1 a.value.2 code.value,code.steps+4⟩ :
      Tick (Code P m n (State (User m) P σ)))
  ⟨next,a.steps+sampleCost n N (q+1)+5⟩

theorem marked_value :
    Actor.select (marked R k d B).value = fun t ↦ Phase.stage J k d (Actor.select B t) := by
  funext t
  simp only [marked,Actor.select,prepare_value,focus_cap]
  exact focus_value _ _ _ _ _

theorem marked_steps (fee : R.Within b) :
    (marked R k d B).steps ≤ setupCost n N (q+1) b + 5 :=
  Nat.add_le_add_right (prepare_steps R fee d) 5

theorem marked_within (cheap : Actor.Fits B u) :
    Actor.Fits (marked R k d B).value (price (q+1) u 9) := by
  intro t
  obtain ⟨cost,active⟩ := cheap t
  refine ⟨?_,focus_within _ _ _ _ active⟩
  change (B t).steps+4 ≤ _
  unfold price
  omega

end Derived

section Family

variable {bits q N L : Nat → Nat}

theorem width_short (pn : PolyBound bits) (pq : PolyBound q) (pN : Short N) (pl : Short L) :
    Short (Phase.width bits q N L) :=
  (seed_short pn pN (pq.add (PolyBound.const 1))).mul pl

theorem slots_short (pn : PolyBound bits) (pq : PolyBound q) (pN : Short N) (pl : Short L) :
    Short (fun z ↦ Phase.width bits q N L z * Wide.budget q z) :=
  (width_short pn pq pN pl).mul (pq.add (PolyBound.const 1)).clog_two

end Family

end Proofs.BeeKEM.Security.Live.Phase.Meter
