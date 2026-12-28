module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Picker

open Meter.Actor (Code)

variable {m n r limit q u : Nat} {a b : User m} {xs : List (User m)}
    (sel : Selector P m limit) (watch : Fin (limit+1) → Watch) (vote : Bool → Bool)

abbrev Memory (P : Suite) (n m limit : Nat) :=
  State limit (Machine.State (User m) (Response (User m) P (n+1)))

def program (a b : User m) (xs : List (User m)) (n r : Nat)
    (sel : Selector P m limit) (watch : Fin (limit+1) → Watch) (vote : Bool → Bool) :
    Code P m (n+1) (Memory P n m limit) :=
  code sel fun i ↦ Machine.run P n a b xs i.val r (watch i) vote

variable (room : Broadcast.capacity xs.length limit r + 1 ≤ q)

include room

theorem program_within (n : Nat) (pick : ∀ pk, (sel pk).steps ≤ u) :
    (program a b xs n r sel watch vote).Within q
      (charge u (Machine.total xs.length r q)) :=
  within sel _ pick fun i ↦ Machine.run_within _ _ _ _ _ _ _ _ _
    ((Nat.succ_le_succ (capacity_mono _ _ i)).trans room)

theorem program_policy (n : Nat) (good : (a :: b :: xs).Nodup) :
    Policy a xs.length (choice sel) ((program a b xs n r sel watch vote).player q) := by
  rw [program, compiled]
  exact dispatch_policy _ fun i ↦ Machine.run_policy _ _ _ _ _ _ good
    ((Nat.succ_le_succ (capacity_mono _ _ i)).trans room)

variable {Ω : Type} (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (k : Nat) (w : Nat → Bool) (x : Ω) (t : Nat → Bits (n+1))

omit room in
theorem actual (q : Nat) (r : Nat) :
    let j := choice sel (D.initial x)
    let A := (program a b xs n r sel watch vote).player q
    let B := (Machine.run P n a b xs j.val r (watch j) vote).player q
    (D.derived f).game.run A k w (x,t) = (D.derived f).game.run B k w (x,t) ∧
      D.derivedFinal f A k w (x,t) = D.derivedFinal f B k w (x,t) := by
  rw [program, compiled]
  exact ⟨rfl,rfl⟩

variable (good : (a :: b :: xs).Nodup) (ideal : ∀ i : Fin (xs.length+2), w i.val = false)
    (pos : 0 < k) (le : k ≤ r)

include good ideal pos le

theorem accepted :
    let j := choice sel (D.initial x)
    let tr := (D.derived f).game.run ((program a b xs n r sel watch vote).player q) k w (x,t)
    tr.guess = vote (t 0 0) ∧ (Game.Accept k true tr ↔ vote (t 0 0) = true) ∧
      (vote (t 0 0) = true → GroupEvent a b xs j.val k
        (independently a b xs (fun i ↦ t i.val)) tr) := by
  let j := choice sel (D.initial x)
  dsimp only
  rw [(actual (a := a) (b := b) (xs := xs) sel watch vote D f k w x t q r).1]
  exact Machine.selected j.val (watch j) D f k r x t w vote good
    ((Nat.succ_le_succ (capacity_mono _ _ j)).trans room) ideal pos le

theorem score (requested : User m → Bool) :
    let j := choice sel (D.initial x)
    let tr := (D.derived f).game.run ((program a b xs n r sel watch vote).player q) k w (x,t)
    GroupEvent a b xs j.val k requested tr ↔ vote (requested a) = true ∧
      ∀ i < xs.length+2, t i 0 = marks a b xs requested i := by
  let j := choice sel (D.initial x)
  dsimp only
  rw [(actual (a := a) (b := b) (xs := xs) sel watch vote D f k w x t q r).1]
  exact Machine.score j.val (watch j) D f k r x t w vote good
    ((Nat.succ_le_succ (capacity_mono _ _ j)).trans room) ideal pos le requested

end Picker
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
