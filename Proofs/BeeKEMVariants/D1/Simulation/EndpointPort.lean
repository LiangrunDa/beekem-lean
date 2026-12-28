module

public import Proofs.BeeKEMVariants.D1.Simulation.Loop
public import Proofs.BeeKEMVariants.D1.Simulation.Concrete
public import Proofs.BeeKEMVariants.D1.Machine.Exec

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Endpoint

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

abbrev Header := (ℕ × ℕ) × (ℕ × Bool) × Word × Word
abbrev Query := (Header × Word) × ℕ × Bool
abbrev Reply := (ℕ × Bool) × (Bool × ℕ) × Bool

def headerEncoding := encProd (encProd encUnary encUnary)
  (encProd (encProd encUnary encBool) (encProd encBits encBits))
def queryEncoding := encProd (encProd headerEncoding encBits) (encProd encUnary encBool)
def replyEncoding := encProd (encProd encUnary encBool) (encProd (encProd encBool encUnary) encBool)

structure Engine where
  run : Query → Reply
  time : ComputableInPolyTime run queryEncoding replyEncoding

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {A : Type} {B : ℕ}

def answer (S : Setup P bits) (z : ℕ)
    (L : Program B (P z).PK (P z).SK (Bits (bits z)) A) (G : Goal B A)
    (d : Env B (MaterialAt P bits z)) (b : Fin B) (r : Bool) : Reply :=
  ((Loop.tag (choose (primitive S z) L G d),decide (Controller.win (primitive S z) L G d)),
    Loop.link ((tree (primitive S z) L).edge r b d),D1Exec.isSession (L.role b))

def Exact (E : Engine) (h : Header) (S : Setup P bits) (W : Wire P) (z : ℕ)
    (L : Program B (P z).PK (P z).SK (Bits (bits z)) A) (G : Goal B A) : Prop :=
  ∀ (d : Env B (MaterialAt P bits z)) (b : Fin B) (r : Bool),
    E.run ((h,D1Exec.laneCode S W z d),b.val,r) = answer S z L G d b r

open D1Bounds

def Correct (E : Engine) (S : Setup P bits) (W : Wire P) {m q : ℕ → ℕ} (r : ℕ → ℕ)
    {State : ℕ → Type}
    (D : ∀ z, ℕ → Word → Vault.Actor (D1Bounds.B q m z) (P z).PK (P z).SK (Bits (bits z)) (State z))
    (addr : ∀ z, Fin (Q q z) ↪ Fin (D1Bounds.B q m z)) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ K q z → ∀ (j : Fin (Q q z)) (s : Bool)
      (player ideals : Word), player.length = r z → ideals.length = D1Bounds.B q m z * bits z →
    let actor := D z k player
    let words := fun i : Fin (D1Bounds.B q m z) ↦ KeyLaw.readBits (bits z)
      (Product.part (bits z) i.val ideals)
    Exact E ((z,k),(j.val,s),player,ideals) S W z
      (Vault.driver actor (offset (addr z j) s) words) (Vault.target actor (addr z j))

end BeeKEMVariants.Dynamic.Embedding.Endpoint
