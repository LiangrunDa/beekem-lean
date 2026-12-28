module

public import Proofs.BeeKEM.Security.PhaseTrafficFrontierValid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Frontier

open Wide.Select.Common.Pack

variable {r h : Nat}

variable {P : Suite} {n : Nat} {S Ω T : Type} {seen : Finset (User m)}

def remember (seen : Finset (User m)) : Request (User m) → Finset (User m)
  | .compromise u => insert u seen
  | _ => seen

def Limited (r : Nat) (seen : Finset (User m)) : Strategy (User m) T → Prop
  | .stop _ => seen.card ≤ r
  | .ask req go => ∀ y, Limited r (remember seen req) (go y)

def Bounded (r : Nat) (A : Wide.Player P n m) : Prop :=
  ∀ y, Limited r ∅ (A y)

theorem all_limited (a : Strategy (User m) T) (seen : Finset (User m)) :
    Limited (m+1) seen a := by
  induction a generalizing seen with
  | stop => simpa [Wide.User,Limited] using Finset.card_le_univ seen
  | ask _ _ ih => exact fun y ↦ ih y _

theorem bounded_all (A : Wide.Player P n m) : Bounded (m+1) A :=
  fun y ↦ all_limited (A y) _

theorem users_cons (req : Request (User m)) (answer : Security.Answer S T) :
    seen ∪ users (req.record answer :: qs) = remember seen req ∪ users qs := by
  cases req <;> simp [users,remember,Request.record,Scan.leaks,Finset.union_insert,
    Finset.insert_union]

theorem Limited.execute {a : Strategy (User m) T} (h : Limited r seen a)
    (G : Game (User m) Ω S T) (k : Nat) (ω : Ω) (w : Nat → Bool) (j : Nat) (s : S) :
    (seen ∪ users (G.execute k ω w j s a).log).card ≤ r := by
  induction a generalizing seen j s with
  | stop => simpa [Game.execute,users,Scan.leaks] using (show seen.card ≤ r from h)
  | ask req go ih =>
    rw [Game.execute]
    dsimp only [Transcript.record]
    rw [users_cons]
    exact ih _ (h _) _ _

theorem Bounded.few {A : Wide.Player P n m} (h : Bounded r A)
    (G : Game (User m) Ω S (Archive.Response (User m) P n)) (k : Nat)
    (ω : Ω) (w : Nat → Bool) (q : Nat) :
    Few r q (Public.visible (G.run A k w ω)) := by
  apply Few.leaks _ q
  have ok := (h (G.init k ω).2).execute G k ω w 0 (G.init k ω).1
  rw [Finset.empty_union] at ok
  exact ok

def count (seen : Finset (User m)) : Syntax.Branch (User m) → Nat
  | .stop _ => seen.card
  | .ask req _ bs => Finset.univ.sup fun l ↦ count (remember seen req) (bs l)

def budget (F : Syntax.Form (User m)) : Nat :=
  Finset.univ.sup fun l ↦ count ∅ (F.start l)

theorem limited_of_count {b : Syntax.Branch (User m)} {a : Strategy (User m) T}
    (ok : b.Allows a) (small : count seen b ≤ r) : Limited r seen a := by
  induction b generalizing seen a with
  | stop =>
    cases a with
    | stop => exact small
    | ask => contradiction
  | ask req j next ih =>
    cases a with
    | stop => contradiction
    | ask req' go =>
      rw [Syntax.Branch.Allows] at ok
      obtain ⟨rfl,more⟩ := ok
      intro y
      obtain ⟨l,hit⟩ := more y
      exact ih l hit ((Finset.le_sup (f := fun l ↦ count (remember seen req) (next l))
        (Finset.mem_univ l)).trans small)

theorem bounded_of_budget {F : Syntax.Form (User m)} {A : Wide.Player P n m}
    (ok : F.Allows A) (small : budget F ≤ r) : Bounded r A := by
  intro y
  obtain ⟨l,hit⟩ := ok y
  exact limited_of_count hit ((Finset.le_sup (f := fun l ↦ count ∅ (F.start l))
    (Finset.mem_univ l)).trans small)

end Frontier
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
