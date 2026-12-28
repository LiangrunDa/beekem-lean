module

public import Proofs.BeeKEMVariants.D1.Machine.TransitBillTotal

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Bill
open Stage Feedback D1Wire

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

variable {B : ℕ → Type} {V : Side.Family P bits m r B}
    {k : ℕ} {w : ℕ → Bool} {u : Bits (r z)} {clock : Side.Clock bits q z}
    {J : Birth.Addr (q z+1) (m z+1) → Bits (bits z)}

variable {tag : Labels}

def outgoing
    (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (i : Fin (q z+1)) (call : Request (Fin (m z+1)) → Word) : Word :=
  match tr.cmd i with
  | .inl _ => []
  | .inr r => call r

theorem outgoing_eq (call : Request (Fin (m z+1)) → Word)
    (ok : ∀ r, tr.cmd i = .inr r → call r = Routing.frame tr i) :
    outgoing tr i call = raw tr i := by
  unfold outgoing raw
  cases cmd : tr.cmd i with
  | inl _ => rfl
  | inr r => exact ok r cmd

def packet (I : Inputs S W m q r) (g : Labels) (a : Program) (V : Side.Family P bits m r B)
    (k : ℕ) (w : ℕ → Bool) (u : Bits (r z)) (x : Bits (s z)) (y : Bits (t z))
    (clock : Side.Clock bits q z) (X : Side.Supply S q m z)
    (p : ℕ → ℕ) (J : Birth.Addr (q z+1) (m z+1) → Bits (bits z)) (i : Fin (q z+1)) :=
  outgoing (Routing.witness (W:=W) g a V k u x y X p J) i fun r ↦
    left (left (Routing.sessionCall I g a V k w u x y clock X p J i r).reply.2)

private theorem pair_left {α : Type} {b c : α × Word} (e : b = c) :
    left (left b.2) = left (left c.2) := by rw [e]

theorem packet_eq (h : Routing.Match I g a V k w u x y clock X p J) (i : Fin (q z+1)) :
    packet I g a V k w u x y clock X p J i =
      raw (Routing.witness (W:=W) g a V k u x y X p J) i := by
  apply outgoing_eq
  intro r cmd
  have eq := pair_left (h.step i r cmd).2.1
  exact eq

variable {n l : ℕ}

theorem packet_total (h : Routing.Match I g a V k w u x y clock X p J) (fit : Send.fits S W p)
    (le : n ≤ q z+1) (cover : n ≤ l) :
    let tr := Routing.witness (W:=W) g a V k u x y X p J
    Meta.submittedBits I tr X (padded id (p z)) n (g.group z)
        (mainTags g (p z) (List.ofFn x) W tr l) (auxTags g (List.ofFn x) tr l) =
      partSum (fun i ↦ (packet I g a V k w u x y clock X p J i).length) n := by
  intro tr
  simp_rw [packet_eq h]
  exact submitted (h.aligned fit) le cover

theorem packet_iff (h : Routing.Match I g a V k w u x y clock X p J) (fit : Send.fits S W p)
    (cover : n ≤ l) (f : Meta.Frame (Fin (m z+1))) :
    let tr := Routing.witness (W:=W) g a V k u x y X p J
    Meta.Produced tr W n (padded id (p z)) (g.group z)
        (mainTags g (p z) (List.ofFn x) W tr l) (auxTags g (List.ofFn x) tr l) f ↔
      ∃ i, i.val < n ∧ f.fits ∧
        Meta.encode tr.anchor f = packet I g a V k w u x y clock X p J i := by
  intro tr
  refine (produced_iff (h.aligned fit) cover f).trans ((released_iff f).trans ?_)
  simp_rw [Meta.checked_iff,packet_eq h]
  rfl

end Bill
end BeeKEMVariants.Dynamic.D1Transit
