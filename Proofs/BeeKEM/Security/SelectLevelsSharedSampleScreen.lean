module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSampleGame

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

open SharedSample (Above Relative)

variable (s : Schedule q) (d : Target.Selectors m q) (W : Law m) (a b : Nat)

noncomputable def massAt (z : Nat) :=
  (W z (s.win z)).value (Attention.eligible d z (s.win z))

def RelativeAt :=
  ∀ z, Relative (W z (s.win z)) (Attention.eligible d z (s.win z))
    (serves d z (s.win z)) z a b

noncomputable def screen (u : Spot.Test m q) : Spot.Test m q := by
  classical
  exact {
    run := fun z k t ↦ (u.run z k t).map fun r ↦ r && decide (Above z a (massAt s d W z))
    cheap := by
      obtain ⟨p,pp,ok⟩ := u.cheap
      exact ⟨_,pp.add (PolyBound.const 1),fun z k pos t len views ↦
        Nat.add_le_add_right (ok z k pos t len views) 1⟩ }

theorem screen_iff (u : Spot.Test m q) (z k t) :
    ((screen s d W a u).run z k t).value = true ↔
      (u.run z k t).value = true ∧ Above z a (massAt s d W z) := by
  classical
  simp only [screen,Cost.Tick.map,Bool.and_eq_true,decide_eq_true_eq]

theorem screen_event (u : Spot.Test m q) (z : Nat) (big : Above z a (massAt s d W z)) :
    FinalTests.event (screen s d W a u) z (s.win z) = FinalTests.event u z (s.win z) := by
  funext t
  simp only [FinalTests.event,EndFilter.scored,screen_iff,and_iff_left big]

theorem relative_at {V : Law m}
    (low : Spread s (a+b+2) d W)
    (part : ∀ z (p : Transcript (User (m z)) → Prop), (∀ t, p t → t.guess = true) →
      (V z (s.win z)).value p = (W z (s.win z)).value
        (fun t ↦ p t ∧ ((screen s d W a u).run z (s.win z) t).value = true))
    (read : RealIff q (FinalTests.event u) (Attention.eligible d)) :
    RelativeAt s d V a b := by
  intro z
  let k := s.win z
  let P := Attention.eligible d z k
  have eq : (V z k).value P = (W z k).value
      (fun t ↦ P t ∧ Above z a (massAt s d W z)) := by
    rw [part _ _ (fun _ hit ↦ hit.2.2.1.1.2)]
    congr 1
    funext t
    apply propext
    rw [screen_iff]
    refine and_congr_right fun yes ↦ and_iff_right ?_
    exact ((read z k (s.pos z) (s.cap z) t yes.2.1).mpr yes).2
  by_cases big : Above z a (massAt s d W z)
  · simp only [and_iff_left big] at eq
    refine SharedSample.relative_of_above (W := V z k) (p := P) ?_ ?_
    · rwa [eq]
    intro c
    rw [part _ _ (fun _ hit ↦ hit.1.2.2.1.1.2)]
    exact (mul_le_mul_right ((W z k).mono (fun _ yes ↦ yes.1)) _).trans (low z c)
  left
  exact eq.trans (by simp only [big,and_false,(W z k).empty])

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
