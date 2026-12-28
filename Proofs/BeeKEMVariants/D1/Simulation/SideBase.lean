module

public import Proofs.BeeKEMVariants.D1.Security

@[expose] public section

namespace BeeKEMVariants.Dynamic.Side

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open PPT PPT.Frontier PPT.Frontier.Fields
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r s : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A : ℕ → Type}

structure Feed where
  start : ℕ × Word → Word × Word
  tick : Word × Word × Word → Word × Word

structure Feed.Time (f : Feed) : Prop where
  start : ComputableInPolyTime f.start (encProd encUnary encBits) (encProd encBits encBits)
  tick : ComputableInPolyTime f.tick (encProd encBits (encProd encBits encBits))
    (encProd encBits encBits)

inductive Seen (f : Feed) (z : ℕ) (seed : Word) (n : ℕ) : ℕ → Word × Word → Prop
  | first : Seen f z seed n 0 (f.start (z,seed))
  | next {i : ℕ} {a : Word × Word} (h : Seen f z seed n i a)
      (req reply : Word) (le : reply.length ≤ n) :
      Seen f z seed n (i+1) (f.tick (a.1,req,reply))

def Feed.Room (f : Feed) (s q b : ℕ → ℕ) : Prop :=
  ∀ z (v : Bits (s z)) n, z ≤ n → s z ≤ n → ∀ i, i ≤ q z+1 →
    ∀ a, Seen f z (List.ofFn v) n i a → a.1.length ≤ b n ∧ a.2.length ≤ b n

def Feed.Fast (f : Feed) (s q : ℕ → ℕ) :=
  f.Time ∧ ∃ b, PolynomiallyBounded b ∧ f.Room s q b

abbrev Raw (P : ℕ → Suite) (bits m : ℕ → ℕ) (z : ℕ) :=
  Stage.Reply (m z+1) (P z).PK (P z).SK (Bits (bits z))

abbrev Family (P : ℕ → Suite) (bits m r : ℕ → ℕ) (A : ℕ → Type) :=
  ∀ z, Bits (r z) → Actor (Fin (m z+1)) (Raw P bits m z × Word) (A z)

def showReply (S : Setup P bits) (W : Wire P) (z : ℕ) (y : Raw P bits m z × Word) :=
  pair (D1Port.replyCode S W z y.1) y.2

def first (S : Setup P bits) (W : Wire P) (z : ℕ) (w : Word) (y : Raw P bits m z × Word) :=
  clientInput z w [] (showReply S W z y)

def Uniform (S : Setup P bits) (W : Wire P) (m q r : ℕ → ℕ) {A : ℕ → Type}
    (V : Family P bits m r A) : Prop :=
  ∃ (D : Driver) (b : ℕ → ℕ), D.Time ∧ PolynomiallyBounded b ∧
    ∀ z (t : Bits (r z)), ∃ e : A z → Word, Acts D (V z t) requestCode
      (first S W z (List.ofFn t)) (showReply S W z) e (q z+1) b

def machine (S : Setup P bits) (W : Wire P) (m r : ℕ → ℕ) (a : Machine.Program) :
    Family P bits m r (fun _ ↦ Machine.Cell) :=
  fun z t ↦ Machine.policy a (m z) (first S W z (List.ofFn t)) (showReply S W z)

theorem machine_uniform (S : Setup P bits) (W : Wire P) (a : Machine.Program)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    Uniform S W m q r (machine S W m r a) :=
  ⟨Machine.drive a m,Machine.space a,Machine.drive_time a hm,Machine.space_poly a,
    fun z t ↦ ⟨Machine.memory z,Machine.acts a m z (List.ofFn t) [] (showReply S W z) (q z+1)⟩⟩

theorem represents {V : Family P bits m r A} (h : Uniform S W m q r V) :
    ∃ a : Machine.Program, ∀ z t, (machine S W m r a z t).player (q z+1) =
      (V z t).player (q z+1) := by
  obtain ⟨D,b,time,poly,ok⟩ := h
  obtain ⟨c,d,le⟩ := polynomiallyBounded_iff_le.mp poly
  let a : Machine.Program := ⟨D,time,c,d⟩
  refine ⟨a,fun z t ↦ ?_⟩
  obtain ⟨e,acts⟩ := ok z t
  exact Machine.represents (a := a) acts le

abbrev Memo (T : Type) := (Word × Word) × T

variable {T : Type}

def client (S : Setup P bits) (W : Wire P) (f : Feed) (z : ℕ) (seed : Word)
    (v : Actor (Fin (m z+1)) (Raw P bits m z × Word) T) :
    Stage.Client (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Memo T) where
  init :=
    let note := f.start (z,seed)
    (note,(v.boot (.ready,note.2)).value)
  move h := (v.move h.2).value
  react h y :=
    let req := (command requestCode (v.move h.2).value).2.2
    let note := f.tick (h.1.1,req,D1Port.replyCode S W z y)
    (note,(v.resume h.2 (y,note.2)).value)

def total (r s : ℕ → ℕ) (z : ℕ) := r z + s z

def inputs (p : Inputs S W m q r) (hs : ComputableInPolyTime s encUnary encUnary) :
    Inputs S W m q (total r s) :=
  {p with size := {p.size with privateBits := unary_add' p.size.privateBits hs}}

def composite (S : Setup P bits) (W : Wire P) (f : Feed) (s : ℕ → ℕ)
    (V : Family P bits m r A) : D1Port.Family P bits m (total r s) (fun z ↦ Memo (A z)) :=
  fun z t ↦
    let u := Product.cut (r z) (s z) t
    client S W f z (List.ofFn u.2) (V z u.1)

end BeeKEMVariants.Dynamic.Side
