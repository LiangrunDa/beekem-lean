module

public import Proofs.BeeKEM.PPT.Frontier.InspectValid
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

def updatesFor (log : Word) (x : Nat) : List Nat :=
  ((list log).filter fun e ↦ decide (qTag e = 3 ∧ qWho e = x)).map qOp

def nextEnds (dg : Word) (ids prev : List Nat) : List Nat :=
  ids.filter fun i ↦ prev.any fun j ↦ inPast dg j i

def finalEnds (dg : Word) (ids : List Nat) (p : Nat → Bool) (d : Nat) : List Nat :=
  (nextEnds dg ids)^[d] (ids.filter p)

def pathTest (dg log : Word) (k x o : Nat) (p : Nat → Bool) : Bool :=
  decide (0 < k) && (finalEnds dg (updatesFor log x) p (k-1)).any (fun i ↦ inEvent dg i o)

section Correct
variable (qs : List (Query (User M))) (x : User M)

theorem updatesFor_mem (i : Nat) :
    i ∈ updatesFor (logCode qs) x.val ↔ Query.update x i ∈ qs := by
  rw [updatesFor, list_logCode, List.mem_map]
  constructor
  · rintro ⟨q,mem,op⟩
    obtain ⟨orig,hit⟩ := List.mem_filter.mp mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp orig
    cases r <;> simp [qTag, qWho, queryCode, left_pair, right_pair, Fin.val_inj] at hit
    subst x
    simp [qOp, qSeen, queryCode, right_pair] at op
    exact op ▸ hr
  · intro hit
    refine ⟨queryCode (.update x i), List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hit,rfl⟩,?_⟩,?_⟩
    · simp [qTag, qWho, queryCode, left_pair, right_pair]
    · simp [qOp, qSeen, queryCode, right_pair]

theorem finalEnds_mem (h : DagBound Q g) (p : Nat → Bool) (d i : Nat) :
    i ∈ finalEnds (dagCode Q g) (updatesFor (logCode qs) x.val) p d ↔
      Cost.Reaches g qs x (fun j ↦ ⟨p j,1⟩) d i := by
  induction d generalizing i with
  | zero =>
    rw [Cost.reaches_zero, finalEnds, Function.iterate_zero_apply, List.mem_filter, updatesFor_mem]
  | succ d ih =>
    rw [Cost.reaches_succ, finalEnds, Function.iterate_succ_apply', nextEnds,
      List.mem_filter, updatesFor_mem, List.any_eq_true]
    simp only [finalEnds] at ih
    simp only [ih, inPast_iff h]

theorem pathTest_iff (h : DagBound Q g) (k o : Nat) (p : Nat → Bool) :
    pathTest (dagCode Q g) (logCode qs) k x.val o p = true ↔
      ∃ (pos : 0 < k) (f : Fin k → Nat), UpdateChain g qs x f ∧
        p (f ⟨0,pos⟩) = true ∧ f ⟨k-1,by omega⟩ ∈ g.atEvent o := by
  cases k with
  | zero => simp [pathTest]
  | succ n =>
    simp only [pathTest, Bool.and_eq_true, decide_eq_true_eq, Nat.succ_pos, true_and,
      List.any_eq_true, finalEnds_mem qs x h, inEvent_iff h, Nat.succ_sub_one]
    constructor
    · rintro ⟨_,⟨f,hf,ok,rfl⟩,seen⟩
      exact ⟨trivial,f,hf,ok,seen⟩
    · rintro ⟨_,f,hf,ok,seen⟩
      exact ⟨f (Fin.last n),⟨f,hf,ok,rfl⟩,seen⟩

end Correct

theorem finalEnds_sublist (dg : Word) (ids : List Nat) (p : Nat → Bool) (d : Nat) :
    (finalEnds dg ids p d).Sublist ids := by
  cases d with
  | zero => exact List.filter_sublist
  | succ n =>
    rw [finalEnds, Function.iterate_succ_apply']
    exact List.filter_sublist

section Time
variable {dg log : A → Word} {x d k o : A → Nat} {ids prev : A → List Nat}
    {p : A → Nat → Bool}

@[fun_prop] theorem updatesFor_time (hl : ComputableInPolyTime log enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ updatesFor (log a) (x a)) enc (encList encUnary) := by
  have val := ComputableInPolyTime.snd encUnary encBits
  have who := ComputableInPolyTime.fst encUnary encBits
  have ok := decide_and ((qTag_time val).decide_eq' (.const 3)) ((qWho_time val).decide_eq' who)
  have entries := filterWith ok hx ((Decoder.list Decoder.bits).computableInPolyTime.comp hl)
  exact (ComputableInPolyTime.map (qOp_time id')).comp entries

@[fun_prop] theorem nextEnds_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime ids enc (encList encUnary))
    (hp : ComputableInPolyTime prev enc (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ nextEnds (dg a) (ids a) (prev a)) enc (encList encUnary) := by
  have a := ComputableInPolyTime.fst enc encUnary
  have b := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have i := (ComputableInPolyTime.snd enc encUnary).comp b
  have j := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  have ok := inPast_time (hd.comp (a.comp b)) j i
  exact filterWith (anyWith ok id' (hp.comp a)) id' hl

@[fun_prop] theorem finalEnds_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime ids enc (encList encUnary))
    (hp : ComputableInPolyTime (fun w : A × Nat ↦ p w.1 w.2) (encProd enc encUnary) encBool)
    (hn : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun a ↦ finalEnds (dg a) (ids a) (p a) (d a)) enc (encList encUnary) := by
  have a := ComputableInPolyTime.fst enc (encList encUnary)
  have old := ComputableInPolyTime.snd enc (encList encUnary)
  exact iterateWith (step := fun x ↦ nextEnds (dg x) (ids x)) id' hn
    (filterWithInput hl hp) (nextEnds_time (hd.comp a) (hl.comp a) old) hl.polyBounded_length
    (fun a i _ ↦ length_encList_sublist encUnary (finalEnds_sublist (dg a) (ids a) (p a) i))

@[fun_prop] theorem pathTest_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) (ho : ComputableInPolyTime o enc encUnary)
    (hp : ComputableInPolyTime (fun w : A × Nat ↦ p w.1 w.2) (encProd enc encUnary) encBool) :
    ComputableInPolyTime (fun a ↦ pathTest (dg a) (log a) (k a) (x a) (o a) (p a))
      enc encBool := by
  have table := finalEnds_time (p := p) hd (updatesFor_time hl hx) hp (unary_sub' hk (.const 1))
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  exact bool_and' (unary_lt' (.const 0) hk)
    (anyWith (inEvent_time (hd.comp par) i (ho.comp par)) id' table)

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
