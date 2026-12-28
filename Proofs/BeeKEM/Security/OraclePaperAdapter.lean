module

public import Proofs.BeeKEM.Security.OraclePaperInterface

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Paper

open MeasureTheory IdealSecret
open scoped ENNReal
open Cost (Tick)
open RandomBits (Program)
open Atomic (Key Cipher keyCost cipherCost)

variable {A Q : Type} {Y : Q → Type} {P : Suite}

def adapt (f : A → Tree Q Y) (p : Program A) : Program (Tree Q Y) where
  width := p.width
  read t :=
    let a := p.read t
    ⟨a.value.map f,a.steps+1⟩

theorem adapt_run (f : A → Tree Q Y) (p : Program A) (o : ∀ q, Y q) (t : Bits p.width) :
    interact (adapt f p) o t = p.run (fun a _ ↦ ((f a).run o).2.value) (t,()) := by
  simp only [interact,adapt,Program.run]
  cases (p.read t).value <;> rfl

theorem adapt_within {f : A → Tree Q Y} {p : Program A} {legal : List Q → Prop}
    {cost : A → Nat → Prop} {b extra : Nat}
    (cheap : p.Within cost b)
    (each : ∀ a r, cost a r → price legal (f a) (r+extra)) :
    (adapt f p).Within (price legal) (b+extra+1) := by
  refine ⟨cheap.1.trans (by omega),?_⟩
  intro t
  obtain ⟨r,le,ok⟩ := cheap.2 t
  refine ⟨r+extra,?_,?_⟩
  · change (p.read t).steps + 1 + _ ≤ _
    omega
  · intro a eq
    obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact each v r (ok v h)

def hk (c : Key P) : HK P 2 1 :=
  .ask 0 (.enroll 0) fun u ↦ .ask 0 (.enroll 1) fun v ↦
    .ask 0 (.test 0 0 1) fun y ↦ .stop (c ⟨u,v,y⟩)

def log : List (Register 2 1) := [.enroll 0,.enroll 1,.test 0 0 1]

theorem log_valid (reveal : Bool) : registered reveal log := by
  simp [registered,log,chronological,validRequest,permitted,untouched]

theorem hk_run (c : Key P) (o : ∀ x : Register 2 1, Reply P x) :
    (hk c).run o =
      let z := c ⟨o (.enroll 0),o (.enroll 1),o (.test 0 0 1)⟩
      (log,⟨z.value,3+z.steps⟩) := by
  simp only [hk,Tree.run,log]
  congr 2
  omega

theorem hk_price (reveal : Bool) (c : Key P) (r : Nat) (ok : keyCost c r) :
    price (registered reveal) (hk c) (r+3) := by
  intro o
  rw [hk_run]
  exact ⟨log_valid reveal,(Nat.add_le_add_left (ok _) 3).trans_eq (Nat.add_comm 3 r)⟩

def enroll (p : Program (Key P)) := adapt hk p

theorem enroll_within (reveal : Bool) {p : Program (Key P)} {b : Nat}
    (cheap : p.Within keyCost b) :
    (enroll p).Within (price (registered reveal)) (b+4) :=
  adapt_within (extra := 3) cheap (hk_price reveal)

def cpa (c : Cipher P) : IND P 1 1 :=
  match c.value with
  | .stop b => .stop ⟨b,c.steps+1⟩
  | .ask l r finish => .ask (c.steps+1) (.test 0 0 l r) fun y ↦ .stop (finish y)

theorem cpa_run (c : Cipher P) (o : Encryption P 1 1 → P.CT) :
    ((cpa c).run o).2 =
      Single.Meter.serve c (fun l r ↦ o (.test 0 0 l r)) := by
  simp only [cpa,Single.Meter.serve]
  cases c.value <;> rfl

theorem cpa_log (c : Cipher P) (o : Encryption P 1 1 → P.CT) :
    ((cpa c).run o).1 = [] ∨
    ∃ l r finish, c.value = .ask l r finish ∧ ((cpa c).run o).1 = [.test 0 0 l r] := by
  cases h : c.value with
  | stop b => left; simp only [cpa,h,Tree.run]
  | ask l r finish => exact .inr ⟨l,r,finish,rfl,by simp only [cpa,h,Tree.run]⟩

theorem cpa_price (len : P.SK → Nat) (c : Cipher P) (r : Nat) (ok : cipherCost len c r) :
    price (admissible len) (cpa c) (r+0) := by
  intro o
  refine ⟨?_,by rw [cpa_run]; exact ok.1 _⟩
  rcases cpa_log c o with a | ⟨l,h,f,hit,a⟩
  · simp [a,admissible]
  · simp [a,admissible,Encryption.same,ok.2 l h f hit]

def encrypt (p : Program (Cipher P)) := adapt cpa p

theorem encrypt_within (len : P.SK → Nat) {p : Program (Cipher P)} {b : Nat}
    (cheap : p.Within (cipherCost len) b) :
    (encrypt p).Within (price (admissible len)) (b+1) :=
  adapt_within (extra := 0) cheap (cpa_price len)

end Proofs.BeeKEM.Security.Oracle.Paper
