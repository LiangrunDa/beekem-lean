module

public import Proofs.BeeKEM.PPT.Frontier.PilotBatch
public import Proofs.BeeKEM.PPT.Frontier.PilotOnce
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Levels Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Layers (Seat Card card cardEncoding)
open Lottery.AddressSampler (rank)

variable {P : Nat → Suite} {bits m q r N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}

namespace Program

abbrev Input := Card × (Word × Word) × Word
def encoding := encProd cardEncoding (encProd (encProd encBits encBits) encBits)

def result (M Q k : Nat) (y : Bool × Word) : Word :=
  if y.1 then
    let v := Training.allowedCode M Q k y.2
    v.1 ++ v.2 ++ [true]
  else List.replicate (span M Q) false

theorem result_time {A : Type} {enc : A ↪ Word} {M Q k : A → Nat} {y : A → Bool × Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hy : ComputableInPolyTime y enc (encProd encBool encBits)) :
    ComputableInPolyTime (fun a ↦ result (M a) (Q a) (k a) (y a)) enc encBits := by
  have mask := Training.allowed_time hm hq hk hy.snd'
  have size := unary_add' (unary_add' (unary_add' hm (.const 1))
    (unary_add' hq (.const 1))) (.const 1)
  have zero := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate size (.const false))
  exact hy.fst'.ite (bitsAppend (bitsAppend mask.fst' mask.snd') (.const [true])) zero

theorem result_value (u : Runs S W T) (t : Seat m q r) (bit : Bool)
    (j : Training.Draws S m q t.z) (ids : Wide.Slot (q t.z) → (P t.z).PK)
    (pk : User (m t.z) → (P t.z).PK) (sk : User (m t.z) → (P t.z).SK) :
    result (m t.z) (q t.z) t.k (u.run (card t,bit,List.ofFn ((rank _).symm j),
      publicCode W t.z ids,publicCode W t.z pk,arr fun x ↦ message S t.z (sk x))) =
      word (predict S T t.z t.k t.a t.i bit (implant ids pk sk (Training.side S m q t.z j))) := by
  classical
  obtain ⟨check,eq⟩ := u.value t bit j ids pk sk
  unfold predict result
  rw [eq,Training.allowed_value]
  by_cases h : Function.Injective (Wide.table (implant ids pk sk (Training.side S m q t.z j)).1.1.1)
  · rw [ite_eq_left (check.mpr h),ite_eq_left h,some_word]
  rw [ite_eq_right (mt check.mp h),ite_eq_right h,none_word]

theorem recover_value {z : Nat} (a : Fin (Phase.Private.count (bundle S m q r N) z)) :
    Training.recover (Training.tape S m q r N z) (addressBits N z) (toss a) =
      toss (split S m q r N z a).1 := by
  have index : (split S m q r N z a).1.val = a.val / 2^(addressBits N z) := rfl
  rw [Training.recover,toss,rank_word,Equiv.apply_symm_apply,← index,word_rank]
  rfl

def candidate (u : Runs S W T) (N : Nat → Nat) (x : Input) (j : Nat) : Word :=
  let z := x.1.1.1.1
  let k := x.1.1.1.2
  let tape := Training.recover (Training.tape S m q r N z) (addressBits N z) x.1.1.2
  let orig := Training.recover (r z) (Training.extra S m q N z) tape
  let block := Inspect.fairBlock (Training.width S m q z) (N z) (j / 2) tape
  let bit := decide (j % 2 = 1)
  let y := u.run ((((z,k),orig),x.1.2),bit,block,x.2.1.1,x.2.1.2,x.2.2)
  result (m z) (q z) k y

theorem candidate_time (p : Inputs S W m q r) (time : ComputableInPolyTime N encUnary encUnary)
    (u : Runs S W T) :
    ComputableInPolyTime (fun a : Input × Nat ↦ candidate u N a.1 a.2)
      (encProd encoding encUnary) encBits := by
  have x := ComputableInPolyTime.fst encoding encUnary
  have j := ComputableInPolyTime.snd encoding encUnary
  have c := x.fst'
  have z := c.fst'.fst'.fst'
  have k := c.fst'.fst'.snd'
  have tape := Training.recover_time ((Training.inputs p time).size.privateBits.comp z)
    ((address_time time).comp z) c.fst'.snd'
  have orig := Training.recover_time (p.size.privateBits.comp z)
    ((Training.extra_time p time).comp z) tape
  have block := Inspect.fairBlock_time ((Training.width_time p).comp z) (time.comp z)
    (unary_div' j (.const 2)) tape
  have bit := (unary_mod' j (.const 2)).decide_eq' (.const 1)
  have keys := x.snd'.fst'.fst'.prod (x.snd'.fst'.snd'.prod x.snd'.snd')
  have y := u.time.comp (((c.fst'.fst'.prod orig).prod c.snd').prod
    (bit.prod (block.prod keys)))
  exact result_time (p.size.members.comp z) (p.size.queries.comp z) k y

theorem candidate_value (u : Runs S W T) (t : Seat m q (bundle S m q r N))
    (ids : Wide.Slot (q t.z) → (P t.z).PK) (pk : User (m t.z) → (P t.z).PK)
    (sk : User (m t.z) → (P t.z).SK) (j : Fin (degree N t.z)) :
    let v := Training.label S m q r N t.z (split S m q r N t.z t.a).1
    candidate u N (card t,(publicCode W t.z ids,publicCode W t.z pk),
      arr fun x ↦ message S t.z (sk x)) j.val =
      word (candidates S T N t.z t.k v.1 t.i v.2 ids pk sk j) := by
  let a := (split S m q r N t.z t.a).1
  let w := pairAt (N t.z) j
  let seat : Seat m q r := ⟨t.z,t.k,(Training.label S m q r N t.z a).1,t.i,t.j,t.b⟩
  dsimp only [candidate,card]
  rw [recover_value t.a,Training.recover_value a]
  erw [Training.block_value a w.1]
  exact result_value u seat (Training.direction w.2) (Training.draw S m q r N t.z a w.1) ids pk sk

theorem unique_min {M Q l : Nat} (v : Fin l → Option (Mask M Q)) (j : Nat) :
    unique v (min l j) = unique v j := by
  by_cases lt : j < l
  · rw [min_eq_right lt.le]
  rw [min_eq_left (Nat.not_lt.mp lt),unique,unique,dite_eq_right (lt_irrefl _),dite_eq_right lt]

def read (u : Runs S W T) (N : Nat → Nat) (x : Input) : Word :=
  let z := x.1.1.1.1
  let j := ofBits x.1.1.2 % 2^(addressBits N z)
  once (m z) (q z) (degree N z) (min (degree N z) j) (candidate u N x)

theorem read_time (p : Inputs S W m q r) (time : ComputableInPolyTime N encUnary encUnary)
    (u : Runs S W T) : ComputableInPolyTime (read u N) encoding encBits := by
  have c := ComputableInPolyTime.fst cardEncoding (encProd (encProd encBits encBits) encBits)
  have z := c.fst'.fst'.fst'
  have l := (degree_time time).comp z
  have j := binary_mod' (bitsToNat.comp c.fst'.snd') (binary_two_pow.comp ((address_time time).comp z))
  exact once_time (f := candidate u N) (p.size.members.comp z) (p.size.queries.comp z)
    l (binary_min_unary' l j) (candidate_time p time u)

theorem read_value (u : Runs S W T) (t : Seat m q (bundle S m q r N))
    (ids : Wide.Slot (q t.z) → (P t.z).PK) (pk : User (m t.z) → (P t.z).PK)
    (sk : User (m t.z) → (P t.z).SK) :
    read u N (card t,(publicCode W t.z ids,publicCode W t.z pk),arr fun x ↦ message S t.z (sk x)) =
      toss (r := width m q) (z := t.z) (survey S T N t.z t.k t.a t.i ids pk sk) := by
  have val : ofBits (toss t.a) = t.a.val := by rw [toss,rank_word,Equiv.apply_symm_apply]
  dsimp only [read,survey,card]
  rw [val,pack_eq]
  erw [once_value _ _ _ (candidate_value u t ids pk sk),unique_min]
  rfl

end Program

def efficient (p : Inputs S W m q r) (time : ComputableInPolyTime N encUnary encUnary)
    (u : Runs S W T) : Porch.Efficient S W (survey S T N) where
  width := width_time p
  read := Program.read u N
  time := Program.read_time p time u
  value := Program.read_value u

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
