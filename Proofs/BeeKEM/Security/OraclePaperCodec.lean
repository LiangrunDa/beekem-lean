module

public import Proofs.BeeKEM.Security.OraclePaperCore

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Paper

open MeasureTheory IdealSecret
open scoped ENNReal
open Cost (Tick)
open RandomBits (Program)
open Atomic (Key Cipher keyCost cipherCost)

variable {P : Suite} {n : Nat}

structure Codec (P : Suite) (n : Nat) where
  write : P.SK ↪ Bits n
  parse : Bits n → P.SK
  key : P.DK ≃ Bits n
  enc : Bits n → Bits n → P.Coins → P.CT
  round : Function.LeftInverse parse write
  agrees : ∀ k m c, enc (key k) (write m) c = P.enc k m c
  readCost : Bits n → Nat
  writeCost : P.SK → Nat

namespace Codec

variable (C : Codec P n)

abbrev wire : Suite where
  PK := P.PK
  SK := Bits n
  DK := Bits n
  CT := P.CT
  Coins := P.Coins
  eqPK := P.eqPK
  share u s := C.key (P.share u (C.parse s))
  enc := C.enc
  dec k c := (P.dec (C.key.symm k) c).map C.write

def pair (x : Batch.Pair P) : Batch.Pair C.wire := (x.1,C.write x.2)

def shared (a : Key P) : Key C.wire := fun x ↦
  let y := a ⟨x.focus,x.recipient,C.key.symm x.tested⟩
  ⟨y.value,y.steps+C.readCost x.tested+3⟩

def encrypted (a : Cipher P) : Cipher C.wire :=
  match a.value with
  | .stop b => ⟨.stop b,a.steps+1⟩
  | .ask l r f =>
    ⟨.ask (C.write l) (C.write r) f,a.steps+C.writeCost l+C.writeCost r+3⟩

theorem shared_run (c : Key P) (b : Bool)
    (x : (Batch.Pair P × Batch.Pair P) × P.DK) :
    (C.shared c (OneKey.Meter.challenge b
      ((C.pair x.1.1,C.pair x.1.2),C.key x.2))).value =
      (c (OneKey.Meter.challenge b x)).value := by
  cases b <;> simp [shared,OneKey.Meter.challenge,pair,wire,C.round _]

theorem encrypted_run (c : Cipher P) (b : Bool) (x : P.DK × P.Coins) :
    (Single.Meter.serve (C.encrypted c)
      (Single.Meter.challenge (P := C.wire) b (C.key x.1) x.2)).value =
      (Single.Meter.serve c (Single.Meter.challenge (P := P) b x.1 x.2)).value := by
  cases eq : c.value with
  | stop => simp only [Single.Meter.serve,encrypted,eq]
  | ask =>
    cases b <;> simp [Single.Meter.serve,encrypted,eq,Single.Meter.challenge,wire,C.agrees]

theorem shared_cost {u b : Nat} (cost : ∀ t, C.readCost t ≤ u)
    (a : Key P) (h : keyCost a b) : keyCost (C.shared a) (b+(u+3)) := by
  intro x
  dsimp only [shared]
  exact (Nat.add_le_add_right (Nat.add_le_add (h _) (cost _)) _).trans_eq (Nat.add_assoc ..)

theorem encrypted_cost {u b : Nat} (cost : ∀ t, C.writeCost t ≤ u)
    (a : Cipher P) (h : cipherCost (fun _ ↦ n) a b) :
    cipherCost (fun _ ↦ n) (C.encrypted a) (b+(2*u+3)) := by
  refine ⟨?_,fun _ _ _ _ ↦ rfl⟩
  intro send
  have paid := h.1 (fun l r ↦ send (C.write l) (C.write r))
  cases eq : a.value with
  | stop y =>
    simp only [Single.Meter.serve,encrypted,eq] at paid ⊢
    omega
  | ask l r f =>
    simp only [Single.Meter.serve,encrypted,eq] at paid ⊢
    have left := cost l
    have right := cost r
    omega

end Codec

def encodeProgram {A B : Type} (f : A → B) (p : Program A) : Program B where
  width := p.width
  read t := (p.read t).map (Option.map f)

theorem encode_within {A B : Type} {u b : Nat} {f : A → B}
    {old : A → Nat → Prop} {new : B → Nat → Prop} {p : Program A}
    (cost : ∀ a r, old a r → new (f a) (r+u)) (h : p.Within old b) :
    (encodeProgram f p).Within new (b+u+1) := by
  refine ⟨h.1.trans (by omega),?_⟩
  intro t
  obtain ⟨r,le,paid⟩ := h.2 t
  refine ⟨r+u,?_,?_⟩
  · change (p.read t).steps + 1 + _ ≤ _
    omega
  · intro a eq
    obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact cost v r (paid v h)

end Proofs.BeeKEM.Security.Oracle.Paper
