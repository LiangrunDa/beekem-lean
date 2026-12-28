module

public import Proofs.BeeKEM.PPT.Frontier.Observers
public import Proofs.BeeKEM.PPT.Frontier.Cells
public import Proofs.BeeKEM.PPT.Frontier.SplitIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open _root_.Proofs.BeeKEM.Security.Batch (Public Pair)
open IdealSecret (Bits)
variable {A : Type} {enc : A ↪ Word}
variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private.Window
open Lottery.AddressSampler (rank)
variable {L w : Nat → Nat} {σ : Nat → Type}
    {H : Book m q L w} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r} {c : Bool}

abbrev CellInput := (((Nat × Nat) × Word) × ((Nat × Nat) × Bool)) × Word

def cellEncoding := encProd (encProd (encProd (encProd encUnary encUnary) encBits)
  (encProd (encProd encUnary encUnary) encBool)) encBits

def prepare (bits q r L : Nat → Nat) (x : Observation) : CellInput :=
  let z := x.1.1.1
  let d := splitIndex bits q L (z,x.1.2.1)
  (((x.1.1,BitString.lowBits (r z) d.1.1), d.2,x.1.2.2),x.2)

theorem prepare_time (s : Sizes S m q r) (rows : ComputableInPolyTime L encUnary encUnary) :
    ComputableInPolyTime (prepare bits q r L) encoding cellEncoding := by
  let code := encProd (encProd encUnary encUnary) (encProd encNat encBool)
  have a := ComputableInPolyTime.fst code encBits
  have z := a.fst'.fst'
  have d := (splitIndex_time s rows).comp (z.prod a.snd'.fst')
  have t := (Source.low_at s.privateBits).comp (z.prod d.fst'.fst')
  exact ((a.fst'.prod t).prod (d.snd'.prod a.snd'.snd')).prod (ComputableInPolyTime.snd code encBits)

def toss {r : Nat → Nat} {z : Nat} (a : Fin (Phase.Private.count r z)) : Word :=
  List.ofFn ((rank (r z)).symm a)

def cellInput (z k : Nat) (a : Word) (i s : Nat) (b : Bool) (v : Word) : CellInput :=
  ((((z,k),a),(i,s),b),v)

theorem prepare_value (z k : Nat)
    (j : Fin (Phase.Private.slots r (Phase.width bits q (fun _ ↦ 1) L) q z)) (b : Bool) :
    ∃ (a : Fin (Phase.Private.count r z)) (i : Fin (L z)) (s : Fin (q z + 1)),
      (∀ v, prepare bits q r L (((z,k),j.val,b),v) =
        cellInput z k (toss a) i.val s.val b v) ∧
      ∀ {α : Type} (D : Fin (Phase.Private.count r z) → Fin (L z) → Fin (q z+1) → Bool → α),
        Phase.collect (L := Phase.width bits q (fun _ ↦ 1) L z) (Q := q z+1)
          (fun a ↦ Phase.collect (L := L z) (Q := q z+1)
            fun _ : Phase.Seed (bits z) 1 (q z+1) ↦ fun t ↦
              D a (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) j b = D a i s b := by
  obtain ⟨a,d,i,s,eq,act⟩ := splitIndex_value j
  refine ⟨a,i,s,?_,?_⟩
  · intro v
    simp only [prepare, eq, cellInput, toss, word_rank (w := r z) a]
  · intro α D
    have e := act (fun a (_ : Phase.Seed (bits z) 1 (q z+1)) (t : Fin (L z * (q z+1))) ↦
      D a (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
    refine (congrFun e b).trans ?_
    simp only [Equiv.symm_apply_apply]

def ReadsRaw (p : Inputs S W m q r) (H : Book m q L w)
    (B : Nat → Phase.Private.Original P bits m σ r) (c : Bool) (f : CellInput → Bool) : Prop :=
  ∀ z k a i s b ps t vs us,
    f (cellInput z k (toss a) i.val s.val b (rawViewCode W z ps (p.reserve.code z t) vs us)) =
      (rawCell H S B c z k a i s b).observe ps t vs us

def ReadsFlex (p : Inputs S W m q r) (H : Book m q L w)
    (U : Nat → Phase.Private.Tagged P bits m q σ r) (c : Bool) (f : CellInput → Bool) : Prop :=
  ∀ z k a i s b ps t aux vs keys,
    f (cellInput z k (toss a) i.val s.val b (flexViewCode S W z ps (p.reserve.code z t) aux vs keys)) =
      (flexCell H S U c z k a i s b).observe ps t aux vs keys

variable {f : CellInput → Bool}

theorem ReadsRaw.read (h : ReadsRaw p H B c f) :
    RawReads p (rawPlan H S B c) (f ∘ prepare bits q r L) := by
  intro z k j b ps t vs us
  obtain ⟨a,i,s,e,g⟩ := prepare_value z k j b
  rw [Function.comp_apply,e,rawPlan_value,g (fun a i s b ↦ rawCell H S B c z k a i s b)]
  exact h _ _ _ _ _ _ _ _ _ _

theorem ReadsFlex.read (h : ReadsFlex p H U c f) :
    FlexReads p (flexPlan H S U c) (f ∘ prepare bits q r L) := by
  intro z k j b ps t aux vs keys
  obtain ⟨a,i,s,e,g⟩ := prepare_value z k j b
  rw [Function.comp_apply,e,flexPlan_value,g (fun a i s b ↦ flexCell H S U c z k a i s b)]
  exact h _ _ _ _ _ _ _ _ _ _ _

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
