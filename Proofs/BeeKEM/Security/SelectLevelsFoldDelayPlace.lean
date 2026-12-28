module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayGather

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
open Target (Choice ViewState Required advance)

variable {P : Suite} {n m q : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {i : Choice m q} {w : ViewState (User m)}
    {a b : Strategy (User m) R} {r s : Request (User m)}

variable {A : Strategy (User m) (Response (User m) P n)}
    {g : Veil.Cache (User m) P} {p : Rule (User m)} {l : Collect.Bag P}
    {x : User m} {e : Nat}

variable (p : Rule (User m)) (fill : P.SK)

theorem gather_room (old : Target.Fixed i j w A) (ok : A.Within d)
    (len : j+d ≤ q+1) (now : u ≤ start m j) (l : Collect.Bag P) :
    Room (lift i) u w (Reserve.gather p fill l A) := by
  induction A generalizing w j d u l with
  | stop => trivial
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [Target.Fixed] at old
      rw [Reserve.gather,Room]
      refine ⟨available old.1,?_,?_⟩
      · rintro x c rfl
        have eq := (old.1 x c rfl).2.2.2.2
        refine ⟨by rw [eq] at now; exact now,fun y ↦ ?_⟩
        exact ⟨(gather_bound p fill (ok _) l).mono (paid_suffix i j d len eq),
          gather_quiet p fill (fixed_quiet (old.2 _) (by omega)) l⟩
      intro y
      dsimp only
      split
      · exact ih _ (old.2 _) (ok _) (by omega) (by unfold start at *; omega) _
      rw [Room]
      refine ⟨fun _ _ eq ↦ (nomatch eq),fun _ _ eq ↦ (nomatch eq),fun _ ↦ ?_⟩
      rw [read]
      exact ih _ (old.2 _) (ok _) (by omega) (by unfold start at *; omega) _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
