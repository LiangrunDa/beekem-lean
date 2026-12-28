module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonBias

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

abbrev Early (P : Suite) (m limit : Nat) := (User m → P.PK) → Fin (limit+1)

variable {m n q limit more : Nat} {a : User m} {select : Early P m limit}
    {A : Player P n m}

def mask (a : User m) (more q : Nat) (j : Fin (limit+1)) :=
  (menu a j.val more q).mask 0

theorem mask_initial (a : User m) (more q : Nat) (j : Fin (limit+1)) (u : User m) :
    (mask a more q j).initial u = decide (some u ≠ some a) := rfl

theorem same_initial (a : User m) (q s t : Nat) {l₁ l₂ : Nat}
    (i : Fin (l₁+1)) (j : Fin (l₂+1)) :
    (mask a s q i).initial = (mask a t q j).initial := rfl

theorem enough {i : Fin (limit+1)} (room : edge limit more ≤ q+1) : edge i.val more ≤ q+1 := by
  unfold edge target at room ⊢
  omega

def Policy (a : User m) (more : Nat) (select : Early P m limit) (A : Player P n m) : Prop :=
  ∀ pk, ∃ B, CommonRound.Policy a (select pk).val more B ∧
    A (.inl (.ready pk)) = B (.inl (.ready pk))

theorem fixed {p : Fin (limit+1)} (ok : CommonRound.Policy a p.val more A) :
    Policy a more (fun _ ↦ p) A := fun _ ↦ ⟨A,ok,rfl⟩

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (x : Ω) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)

theorem Policy.range (ok : Policy a more select A) :
    Range a (select (D.initial x)).val more ((D.derived f).game.run A k w (x,t)) := by
  obtain ⟨B, good, eq⟩ := ok (D.initial x)
  have actual : (D.derived f).game.run A k w (x,t) = (D.derived f).game.run B k w (x,t) :=
    congrArg ((D.derived f).game.execute k (x,t) w 0 ((D.derived f).game.init k (x,t)).1) eq
  rw [actual]
  exact good.range D f x t w k

theorem Policy.valid (ok : Policy a more select A) (room : edge limit more ≤ q+1) :
    let tr := Public.visible ((D.derived f).game.run A k w (x,t))
    Game.Accept k true tr → Common.ValidMask (Common.all m) k tr
      (mask a more q (select (D.initial x))) :=
  fun score ↦ (ok.range D f x t w k).valid
    (enough (i := select (D.initial x)) room) (Timing.actual_derived D k (x,t) w A f) score.1

theorem Policy.chosen (ok : Policy a more select A) (room : edge limit more ≤ q+1) :
    let tr := Public.visible ((D.derived f).game.run A k w (x,t))
    Game.Accept k true tr → (menu a (select (D.initial x)).val more q).chosen k (Common.all m) tr = true :=
  fun score ↦ ((menu a (select (D.initial x)).val more q).chosen_iff k (Common.all m) _).mpr
    ⟨0,ok.valid D f x t w k room score⟩
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
