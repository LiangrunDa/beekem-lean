module

public import Proofs.BeeKEMVariants.D1.Machine.TransitFeeDelivery

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Fee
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

variable {n l : ℕ}

def replies (cmd : Fin Q → Command (M+1))
    (extra : Fin Q → Request (Fin (M+1)) → Word) (n : ℕ) :=
  (Routing.priorCalls cmd extra n).map Prod.snd

def amount (f : Word → ℕ) (xs : List Word) := (xs.map f).sum

theorem split_amount {cmd : Fin Q → Command (M+1)}
    {extra : Fin Q → Request (Fin (M+1)) → Word} (le : n ≤ Q)
    (wireOK : ∀ (i : Fin Q) req, cmd i = .inr req →
      (extra i req).length = 28*(frame (extra i req)).length + overhead (extra i req)) :
    let xs := replies cmd extra n
    amount List.length xs =
      28*Bill.partSum (fun i ↦ match cmd i with
        | .inl _ => 0
        | .inr r => (frame (extra i r)).length) n +
      amount overhead xs := by
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin Q := ⟨n,le⟩
    have old := ih (Nat.le_of_succ_le le)
    rw [Bill.partSum_succ _ i]
    unfold replies amount at *
    rw [Routing.priorCalls,dite_eq_left (show n < Q from le)]
    dsimp only [i]
    cases act : cmd ⟨n,le⟩ with
    | inl _ => exact old
    | inr req =>
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
        List.sum_nil,Nat.add_zero,old,wireOK _ _ act,Nat.mul_add]
      omega

def charge (cmd : Fin Q → Command (M+1))
    (extra : Fin Q → Request (Fin (M+1)) → Word) (i : Fin Q) :=
  match cmd i with
  | .inl _ => 0
  | .inr req => (frame (extra i req)).length

theorem charge_eq (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (extra : Fin (q z+1) → Request (Fin (m z+1)) → Word) (i : Fin (q z+1)) :
    charge tr.cmd extra i =
      (Bill.outgoing tr i (fun r ↦ frame (extra i r))).length := by
  unfold charge Bill.outgoing
  cases tr.cmd i <;> rfl

theorem amounts (h : Routing.Match I g (Program.relay tag) V k w u x y clock X p J)
    (le : n ≤ q z+1) :
    let tr := Routing.witness (W:=W) g (Program.relay tag) V k u x y X p J
    let extra := fun i req ↦
      (Routing.sessionCall I g (Program.relay tag) V k w u x y clock X p J i req).reply.2
    let xs := replies tr.cmd extra n
    let first := Bill.packet I g (Program.relay tag) V k w u x y clock X p J
    amount List.length xs = 28*Bill.partSum (fun i ↦ (first i).length) n + amount overhead xs := by
  intro tr extra xs first
  have actual := split_amount (cmd:=tr.cmd) (extra:=extra) le
    (fun _ _ cmd ↦ overhead_size (response_wire h cmd))
  have eq : charge tr.cmd extra = fun i ↦ (first i).length := funext (charge_eq tr extra)
  change amount List.length xs = 28*Bill.partSum (charge tr.cmd extra) n + amount overhead xs at actual
  rw [eq] at actual
  exact actual

variable {device : Client (m z+1) Word Word Word (Side.Memo (B z))}
  {stream : Fin (q z+1) → ℕ → Bool} {main aux : Meta.Tags (m z+1)}

theorem response_total (h : Routing.Match I g (Program.relay tag) V k w u x y clock X p J)
    (le : n ≤ q z+1)
    (signed : Bill.Signed I g (p z) (List.ofFn x)
      (Routing.witness (W:=W) g (Program.relay tag) V k u x y X p J)
      device k w clock stream (Bill.packet I g (Program.relay tag) V k w u x y clock X p J)
      main aux n) :
    let tr := Routing.witness (W:=W) g (Program.relay tag) V k u x y X p J
    let extra := fun i req ↦
      (Routing.sessionCall I g (Program.relay tag) V k w u x y clock X p J i req).reply.2
    let xs := replies tr.cmd extra n
    let original := Stream.total I device (Stage.anchorAt m z) k w clock stream
      (padded id (p z)) n (g.group z) main aux
    amount List.length xs = 28*original + amount overhead xs := by
  dsimp only
  rw [signed.bits_eq]
  exact amounts h le

end Fee
end BeeKEMVariants.Dynamic.D1Transit
