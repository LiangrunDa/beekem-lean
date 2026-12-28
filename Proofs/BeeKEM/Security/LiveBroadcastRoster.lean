module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicFinite
public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicDispatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path

structure Window (m : Nat) where
  founder : User m
  early : Nat
  more : Nat

variable {m n q h : Nat}

instance : Countable (Window m) :=
  Function.Injective.countable (f := fun i : Window m ↦ (i.founder, i.early, i.more)) (by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ eq
    simpa only [Prod.mk.injEq, Window.mk.injEq] using eq)

def Window.mask (q : Nat) (win : Window m) := (menu win.founder win.early win.more q).mask 0

def Window.design (q k : Nat) (win : Window m) :=
  CommonRound.design win.founder win.early win.more q k

def mark (a u : User m) := decide (some u ≠ some a)

theorem Window.initial (win : Window m) (q : Nat) : (win.mask q).initial = mark win.founder := rfl

abbrev Choice (P : Suite) (m : Nat) := Common.Route.Initial P m → Window m
abbrev Named (P : Suite) (m q : Nat) := Common.Route.Tags P q → Choice P m

def Policy (pick : Choice P m) (A : Player P n m) :=
  ∀ pk, ∃ B, CommonRound.Policy (pick pk).founder (pick pk).early (pick pk).more B ∧
    A (.inl (.ready pk)) = B (.inl (.ready pk))

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (x : Ω) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)
    {A : Player P n m} {pick : Choice P m}

theorem Policy.range (ok : Policy pick A) :
    let i := pick (D.initial x)
    Range i.founder i.early i.more ((D.derived f).game.run A k w (x,t)) := by
  obtain ⟨B, branch, eq⟩ := ok (D.initial x)
  have same : (D.derived f).game.run A k w (x,t) = (D.derived f).game.run B k w (x,t) :=
    congrArg ((D.derived f).game.execute k (x,t) w 0 ((D.derived f).game.init k (x,t)).1) eq
  rw [same]
  exact branch.range D f x t w k

theorem queried {a : User m} {p more : Nat} (queries : Game.QueryBound A (q+1))
    (span : Range a p more ((D.derived f).game.run A k w (x,t))) : edge p more ≤ q+1 := by
  obtain ⟨u, _, _, sent⟩ := span.active
  rw [Data.adapt_run] at sent
  have logged := Archive.recorded D k (x,t) w (D.adapt f k x w A)
  have pos : 0 < edge p more := by unfold edge; omega
  obtain ⟨mem, _⟩ := (logged.updates u _ sent).resolve_left pos.ne'
  exact D.numbered.operation_le (D.adapt_bound f k x w queries) k (x,t) w _ mem

theorem Policy.valid (ok : Policy pick A) (queries : Game.QueryBound A (q+1)) :
    let tr := Public.visible ((D.derived f).game.run A k w (x,t))
    Game.Accept k true tr → Common.ValidMask (Common.all m) k tr ((pick (D.initial x)).mask q) := by
  have span := ok.range D f x t w k
  exact fun score ↦ span.valid (queried D f x t w k queries span)
    (Timing.actual_derived D k (x,t) w A f) score.1

theorem Policy.chosen (ok : Policy pick A) (queries : Game.QueryBound A (q+1)) :
    let i := pick (D.initial x)
    let tr := Public.visible ((D.derived f).game.run A k w (x,t))
    Game.Accept k true tr → (menu i.founder i.early i.more q).chosen k (Common.all m) tr = true :=
  fun score ↦ ((menu _ _ _ q).chosen_iff k (Common.all m) _).mpr
    ⟨0, ok.valid D f x t w k queries score⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
