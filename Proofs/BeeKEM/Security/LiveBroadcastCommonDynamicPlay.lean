module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

variable {m n limit more q : Nat} {a b : User m} {xs : List (User m)}
    (select : Early P m limit)

def dispatch (branches : Fin (limit+1) → Player P n m) : Player P n m
  | .inl (.ready pk) => branches (select pk) (.inl (.ready pk))
  | _ => .stop false

variable {branches : Fin (limit+1) → Player P n m}

theorem dispatch_policy (ok : ∀ i, CommonRound.Policy a i.val more (branches i)) :
    Policy a more select (dispatch select branches) :=
  fun pk ↦ ⟨_,ok (select pk),rfl⟩

theorem dispatch_bound (ok : ∀ i, Game.QueryBound (branches i) q) :
    Game.QueryBound (dispatch select branches) q := by
  intro hello
  unfold dispatch
  split
  · exact ok _ _
  · trivial

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (x : Ω) (t : Nat → Bits n)
    (plans : Fin (limit+1) → Player P n m)

theorem same_run :
    (D.derived f).game.run (dispatch select plans) k w (x,t) =
      (D.derived f).game.run (plans (select (D.initial x))) k w (x,t) := rfl

theorem same_final :
    D.derivedFinal f (dispatch select plans) k w (x,t) =
      D.derivedFinal f (plans (select (D.initial x))) k w (x,t) := rfl

theorem same_original :
    D.controller.source.game.run (dispatch select plans) k w (x,t) =
      D.controller.source.game.run (plans (select (D.initial x))) k w (x,t) := rfl

theorem capacity_mono (more r : Nat) (i : Fin (limit+1)) :
    Broadcast.capacity more i.val r ≤ Broadcast.capacity more limit r := by
  unfold Broadcast.capacity
  omega

variable (r : Nat) (watch : Fin (limit+1) → Watch)
    (pick : Fin (limit+1) → Picks (User m) P n r)

def family {r : Nat} (a b : User m) (xs : List (User m))
    (select : Early P m limit) (pick : Fin (limit+1) → Picks (User m) P n r) :=
  dispatch select (fun i ↦ responsive a b xs i.val (pick i))

theorem family_bound (a b : User m) (xs : List (User m)) :
    Game.QueryBound (family a b xs select pick) (Broadcast.capacity xs.length limit r + 1) :=
  dispatch_bound _ fun i ↦ (responsive_bound a b xs i.val (pick i)).mono
    (Nat.succ_le_succ (capacity_mono _ _ i))

theorem family_policy (good : (a :: b :: xs).Nodup) :
    Policy a xs.length select (family a b xs select pick) :=
  dispatch_policy _ fun i ↦ responsive_policy i.val (pick i) good

def byChallenge (a b : User m) (xs : List (User m)) (select : Early P m limit)
    (r : Nat) (watch : Fin (limit+1) → Watch) (choose : Fin (limit+1) → Selector (User m) n xs.length) :
    Player P n m := family a b xs select (fun i _ ↦
      ⟨watch i,decideGroup a b xs i.val (watch i) r (choose i),fun _ ↦ true⟩)

theorem chosen_group (choose : Fin (limit+1) → Selector (User m) n xs.length)
    (good : (a :: b :: xs).Nodup) (ideal : ∀ i : Fin (xs.length+2), w i.val = false)
    (pos : 0 < k) (le : k ≤ r) :
    let i := select (D.initial x)
    let A := byChallenge a b xs select r watch choose
    GroupEvent a b xs i.val k (choose i (fun j ↦ t j.val)) ((D.derived f).game.run A k w (x,t)) :=
  ideal_event (select (D.initial x)).val (watch _) D f x t w k r
    (choose (select (D.initial x))) good ideal pos le

theorem chosen_original (choose : Fin (limit+1) → Selector (User m) n xs.length)
    (good : (a :: b :: xs).Nodup) (ideal : ∀ i : Fin (xs.length+2), w i.val = false)
    (pos : 0 < k) (le : k ≤ r) :
    let i := select (D.initial x)
    let A := byChallenge a b xs select r watch choose
    GroupEvent a b xs i.val k (choose i (fun j ↦ t j.val)) (D.controller.source.game.run A k w (x,t)) := by
  rw [← D.original]
  exact chosen_group select D Data.unchanged k w x t r watch choose good ideal pos le
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
