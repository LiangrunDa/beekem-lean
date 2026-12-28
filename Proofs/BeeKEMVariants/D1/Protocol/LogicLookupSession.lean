module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicLookupRead

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic.Lookup

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open BeeKEMVariants.Dynamic

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat} {q : Fin Q} {f : Fin Q → Bool}

open IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits : Nat → Nat} {B z : Nat}

def coin (n t : Nat) (ideals lane : Word) (b : Nat) (how : Bool) : Word :=
  if how && decide (t ≤ b) then KeyLaw.fixed n (Product.part n b ideals)
  else D1Exec.payloadWord true (material lane b)

theorem coin_value (S : Setup P bits) (W : PPT.Wire P) (z : Nat)
    (tr : Stage.Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (ideals : Word)
    (ideal : ∀ i, tr.ideal i = KeyLaw.readBits (bits z) (Product.part (bits z) i.val ideals))
    (b : Birth.Addr Q M) (how : Bool) :
    coin (bits z) tr.t ideals (D1Exec.laneCode S W z tr.lane) b.val how =
      List.ofFn (tr.coin b how) := by
  simp only [coin, Bool.and_eq_true, decide_eq_true_eq, material_value,
    D1Exec.payloadWord, D1Exec.encode, left_pair, right_pair, ite_true,
    Stage.Trace.coin, ideal, KeyLaw.fixed]
  split <;> rfl

@[fun_prop] theorem coin_time {n : A → Nat} {t : A → Nat} {ideals : A → Word} {lane : A → Word} {b : A → Nat} {how : A → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hideals : ComputableInPolyTime ideals enc encBits)
    (hlane : ComputableInPolyTime lane enc encBits)
    (hb : ComputableInPolyTime b enc encUnary)
    (hhow : ComputableInPolyTime how enc encBool) :
    ComputableInPolyTime (fun z ↦ coin (n z) (t z) (ideals z) (lane z) (b z) (how z)) enc encBits := by
  exact (bool_and' hhow (unary_le' ht hb)).ite
    (KeyLaw.fixed_time hn (Product.part_time hn hb hideals))
    (D1Exec.payload_time (.const true) (material_time hlane hb))

def read (M n t : Nat) (ideals lane xs : Word) (now : Nat) (d : Word) : Word :=
  if kind d = 5 ∨ kind d = 6 then
    D1Exec.on (coin n t ideals lane (session M xs now (arg d)) (decide (kind d = 5)))
  else D1Exec.off

theorem read_value (S : Setup P bits) (W : PPT.Wire P) (z : Nat)
    (tr : Stage.Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (ideals : Word)
    (ideal : ∀ i, tr.ideal i = KeyLaw.readBits (bits z) (Product.part (bits z) i.val ideals))
    (q : Fin Q) :
    read M (bits z) tr.t ideals (D1Exec.laneCode S W z tr.lane) (table (tr.idx q).sent)
      q.val (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) =
      D1Exec.optional List.ofFn (Stage.selectWord (tr.idx q) q (tr.cmd q) (tr.deposited q)).1 := by
  rw [tr.word_eq q, Stage.readWord, ← decision_eq]
  cases (tr.idx q).plan (tr.cmd q) with
  | ask how i =>
    cases how <;>
      simp [read, decision, session_value, coin_value S W z tr ideals ideal, D1Exec.optional]
  | _ => simp [read, decision, deny, D1Exec.optional]

@[fun_prop] theorem read_time {m : A → Nat} {n : A → Nat} {t : A → Nat} {ideals : A → Word} {lane : A → Word} {xs : A → Word} {now : A → Nat} {d : A → Word}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hideals : ComputableInPolyTime ideals enc encBits)
    (hlane : ComputableInPolyTime lane enc encBits)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hnow : ComputableInPolyTime now enc encUnary)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun z ↦ read (m z) (n z) (t z) (ideals z) (lane z) (xs z) (now z) (d z)) enc encBits := by
  unfold read D1Exec.on
  fun_prop

theorem read_length (S : Setup P bits) (W : PPT.Wire P) (z : Nat)
    (tr : Stage.Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (ideals : Word)
    (ideal : ∀ i, tr.ideal i = KeyLaw.readBits (bits z) (Product.part (bits z) i.val ideals))
    (q : Fin Q) :
    (read M (bits z) tr.t ideals (D1Exec.laneCode S W z tr.lane) (table (tr.idx q).sent)
      q.val (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q)))).length ≤ bits z + 3 := by
  rw [read_value S W z tr ideals ideal]
  cases (Stage.selectWord (tr.idx q) q (tr.cmd q) (tr.deposited q)).1 <;>
    simp only [D1Exec.optional, D1Exec.off, D1Exec.on, TreeStack.size_pair, List.length_cons,
      List.length_nil, List.length_ofFn] <;> omega

end Proofs.BeeKEM.Variants.C1.D1Logic.Lookup
