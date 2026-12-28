module

public import Proofs.BeeKEM.Security.LiveBroadcastRosterTeam

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

variable {m limit n q u : Nat} (plan : Fin (limit+1) → Stage m)
    (sel : Dynamic.Picker.Selector P m limit) (vote : Bool → Bool)

def Chosen (q : Nat) (plan : Fin (limit+1) → Stage m) := ∀ j, (plan j).budget ≤ q

def choose : Choice P m := fun pk ↦ (plan (Dynamic.Picker.choice sel pk)).window

def program (n : Nat) (plan : Fin (limit+1) → Stage m) (sel : Dynamic.Picker.Selector P m limit)
    (vote : Bool → Bool) : Meter.Actor.Code P m (n+1) (Dynamic.Picker.Memory P n m limit) :=
  Dynamic.Picker.code sel fun j ↦ (plan j).run P n vote

theorem compiled (n q : Nat) : (program n plan sel vote).player q =
    Dynamic.dispatch (Dynamic.Picker.choice sel) (fun j ↦ ((plan j).run P n vote).player q) :=
  Dynamic.Picker.compiled _ _ _

theorem policy (n : Nat) (fits : Chosen q plan) :
    Policy (choose plan sel) ((program n plan sel vote).player (q+1)) := by
  rw [compiled]
  exact fun pk ↦ ⟨_, (plan _).policy _ _ _ (fits (Dynamic.Picker.choice sel pk)), rfl⟩

def price (q u : Nat) := Dynamic.Picker.charge u (Machine.total q q (q+1))

theorem price_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (q z) (u z)) :=
  Dynamic.Picker.charge_poly pu (Machine.total_poly pq pq (pq.add (PolyBound.const 1)))

theorem within (n : Nat) (fits : Chosen q plan) (bound : ∀ pk, (sel pk).steps ≤ u) :
    (program n plan sel vote).Within (q+1) (price q u) := by
  refine Dynamic.Picker.within sel _ bound fun i ↦ ?_
  have run := Machine.run_within P n (plan i).members.founder (plan i).members.second
    (plan i).members.others (plan i).early (plan i).late (plan i).watch vote
    (Nat.succ_le_succ (fits i))
  have le := (plan i).price (fits i)
  exact ⟨fun y ↦ (run.boot y).trans le,
    fun d s reached room ↦ (run.move d s reached room).trans le,
    fun d s req reached room asked y ↦ (run.resume d s req reached room asked y).trans le⟩

variable {Ω : Type} (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (k : Nat) (w : Nat → Bool) (x : Ω) (t : Nat → Bits (n+1))

theorem actual (q : Nat) :
    let i := Dynamic.Picker.choice sel (D.initial x)
    let A := (program n plan sel vote).player (q+1)
    let B := ((plan i).run P n vote).player (q+1)
    (D.derived f).game.run A k w (x,t) = (D.derived f).game.run B k w (x,t) ∧
      D.derivedFinal f A k w (x,t) = D.derivedFinal f B k w (x,t) := by
  rw [compiled]
  exact ⟨rfl,rfl⟩

theorem score (fits : Chosen q plan) (ideal : ∀ i, w i = false) (pos : 0 < k)
    (le : k ≤ (plan (Dynamic.Picker.choice sel (D.initial x))).late)
    (requested : User m → Bool) :
    let s := plan (Dynamic.Picker.choice sel (D.initial x))
    let tr := (D.derived f).game.run ((program n plan sel vote).player (q+1)) k w (x,t)
    GroupEvent s.members.founder s.members.second s.members.others s.early k requested tr ↔
      vote (requested s.members.founder) = true ∧ ∀ i < s.members.others.length+2,
        t i 0 = marks s.members.founder s.members.second s.members.others requested i := by
  let i := Dynamic.Picker.choice sel (D.initial x)
  dsimp only
  rw [(actual plan sel vote D f k w x t q).1]
  exact Machine.score (plan i).early (plan i).watch D f k (plan i).late x t w vote
    (plan i).members.distinct (Nat.succ_le_succ (fits i)) (fun j ↦ ideal _) pos le requested

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
