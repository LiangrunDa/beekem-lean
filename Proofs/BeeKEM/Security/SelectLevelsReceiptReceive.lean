module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptPay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

abbrev State (U : Type) [DecidableEq U] (P : Suite) (σ : Type) := Veil.Cache U P × Bag P × σ

def unpack (g : Veil.Cache U P) (l : Bag P) (r : Request U) (y : Packet U P n) :
    State U P (Response U P n) :=
  match r with
  | .compromise x => (g,l.tail,.inl (.snapshot {Veil.blank g x with held := l.take 1}))
  | _ => (Veil.record g r y.1,y.2,y.1)

def receive (g : Veil.Cache U P) (l : Bag P) :
    Strategy U (Response U P n) → Strategy U (Packet U P n)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦
    let a := unpack g l r y
    receive a.1 a.2.1 (next a.2.2)

def convert (A : Veil.Player U P n) : Player U P n :=
  fun y ↦ receive none y.2 (A y.1)

theorem reading (g : Veil.Cache U P) (l : Bag P) {r : Request U} (y : Packet U P n)
    (no : ∀ x, r ≠ .compromise x) :
    unpack g l r y = (Veil.record g r y.1,y.2,y.1) := by
  cases r with
  | compromise x => exact (no x rfl).elim
  | _ => rfl

open Instant (pending)

variable (p : Instant.Rule U) (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem simulate (j : Nat) (st : Backend U Ω P) (l : Bag P)
    {a : Option U} {s : Strategy U (Response U P n)} (ok : Instant.Exact p a s)
    (src : D.Sourced st.1.1) (saved : ∀ x, a = some x → l.take 1 = (D.snapshot st.1.1 1 x).held) :
    let G := (D.derived f).game
    Same (G.execute 1 ω w j st (deliver p (D.keys st.1.1.seed).sk (receive st.1.1.project l s)))
      (G.execute 1 ω w j st s) := by
  induction s generalizing j st a l with
  | stop => exact ⟨rfl,fun _ _ ↦ Iff.rfl,fun _ _ _ ↦ Iff.rfl,rfl⟩
  | ask r next ih =>
    rw [Instant.Exact] at ok
    dsimp only [receive,deliver,Game.execute]
    by_cases no : ∀ x, r ≠ .compromise x
    · rw [clean_eq no]
      apply Same.record
      let ans := (D.derived f).game.call 1 ω st r (resulting r (w j))
      have move := Collect.progress D f 1 ω st r (w j)
      have tail := ih ans.reply (j+r.cost) ans.state
        (payment p (D.keys st.1.1.seed).sk r ans.reply)
        (ok.2 _) (move.sourced src) (fun x due ↦ by
          rw [List.take_of_length_le (single _ _ _ _)]
          exact provided p D f ω st r (w j) src x due)
      dsimp only [ans] at tail
      rw [move.seed] at tail
      rw [reading _ _ _ no]
      dsimp only
      have log := Veil.call D f 1 ω st r (w j) src
      dsimp only [resulting] at log
      rw [log]
      exact tail
    obtain ⟨x,h⟩ := not_forall.mp no
    obtain rfl := not_not.mp h
    apply Same.idle
    apply Same.drop
    have get := saved x ((ok.1 x).mp rfl)
    have stay := idle D f ω st (w j) x
    dsimp only [resulting] at stay
    rw [stay]
    dsimp only [unpack]
    rw [Veil.blank_eq D _ 1 x,get]
    exact ih (.inl (.snapshot (D.snapshot st.1.1 1 x))) j st l.tail
      (ok.2 _) src (fun _ impossible ↦ nomatch impossible)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt
