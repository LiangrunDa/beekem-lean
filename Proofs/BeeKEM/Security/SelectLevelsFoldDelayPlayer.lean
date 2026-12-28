module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayPlace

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

theorem prefixed (B : Collect.Bag P → Strategy (User m) (Response (User m) P n))
    (xs : List (User m)) (l : Collect.Bag P)
    (all : ∀ b, Room i (j+xs.length) w (B b)) :
    Room i j w (Reserve.start B xs l) := by
  induction xs generalizing j l with
  | nil => exact all l
  | cons x xs ih =>
    rw [Reserve.start,Room]
    refine ⟨fun _ _ eq ↦ (nomatch eq),fun _ _ eq ↦ (nomatch eq),fun _ ↦ ?_⟩
    rw [read]
    rw [List.length_cons,show j+(xs.length+1) = j+1+xs.length by omega] at all
    exact ih _ all

theorem prepared (fill : P.SK) (p : Rule (User m)) (k : Nat) (F : EndFilter.Test (User m))
    (B : Veil.Player (User m) P n) (old : Target.Before i B) (ok : Game.QueryBound B (q+1))
    (y : Response (User m) P n) :
    Room (lift i) 0 (none,∅) (Instant.player fill p k F B y) := by
  unfold Instant.player preface Reserve.preload
  apply prefixed
  intro l
  rw [Reserve.ids_len,Nat.zero_add]
  unfold wrap Redact.overlay EndFilter.wrap
  apply (routed _).room
  apply (extended _ _ _).room
  apply (filtered _ _).room
  unfold base Redact.overlay Veil.limit Reserve.collect EndFilter.wrap
  apply (extended _ _ _).room
  apply (limited _ _).room
  exact gather_room p fill (Family.FinalTests.fixed i (old y) F Observe.start)
    ((filtered _ _).bound (ok y)) (by omega) (by unfold start; omega) l

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
