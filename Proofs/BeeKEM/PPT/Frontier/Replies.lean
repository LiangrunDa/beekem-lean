module

public import Proofs.BeeKEM.PPT.Frontier.Fields

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)

def flexAnswers (c : Local) (z i : Nat) (rows candidate aux key : Word) : Word :=
  tab (len rows) fun a ↦
    if a = i then key else if a < i then get candidate a
    else c.share (z,aux,right (left (get rows a)))

def rawAt (i : Nat) (rows candidate : Word) (a : Nat) : Word :=
  if a < i then get candidate a else right (left (get rows a))

def rawAnswers (i : Nat) (rows candidate : Word) : Word :=
  tab (len rows) (rawAt i rows candidate)

def rootAnswers (i : Nat) (rows candidate tested : Word) : Word :=
  tab (len rows) fun a ↦ if a = i then tested else rawAt i rows candidate a

section

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {X : Type} {n H N : Nat}

theorem flexAnswers_value (p : Inputs S W m q r) (z : Nat) (j : Fin H)
    (s : Flex.Private (P z) X n H N) (y : (P z).PK) (u : (P z).DK) :
    flexAnswers p.program z j.val (layersCode p z s.1.2)
      (arr fun a ↦ List.ofFn (S.enc z (s.2 a))) (W.pk z y) (List.ofFn (S.enc z u)) =
      arr (fun a ↦ List.ofFn (S.enc z (Flex.replies j s y u a))) := by
  rw [flexAnswers, layersCode, len_arr]
  apply tab_eq
  intro a
  simp only [Flex.replies, Fin.ext_iff, get_arr, rowCode, pairCode, left_pair, right_pair]
  split
  · rfl
  split
  · rfl
  exact p.good.share z y _

private theorem rawAt_value (p : Inputs S W m q r) (z i : Nat)
    (D : Raw.Delivery (P z) X (bits z) H N) (encode : D.encode = S.e z)
    (s : Raw.Private (P z) X (bits z) H N) (a : Fin H) :
    rawAt i (layersCode p z s.1.2) (arr fun t ↦ List.ofFn (s.2 t)) a.val =
      List.ofFn (D.values i s a) := by
  simp only [rawAt, layersCode, get_arr, rowCode, pairCode, left_pair, right_pair,
    Raw.Delivery.values, encode]
  split <;> rfl

theorem rawAnswers_value (p : Inputs S W m q r) (z i : Nat)
    (D : Raw.Delivery (P z) X (bits z) H N) (encode : D.encode = S.e z)
    (s : Raw.Private (P z) X (bits z) H N) :
    rawAnswers i (layersCode p z s.1.2) (arr fun a ↦ List.ofFn (s.2 a)) =
      arr (fun a ↦ List.ofFn (D.values i s a)) := by
  rw [rawAnswers, layersCode, len_arr]
  exact tab_eq (rawAt_value p z i D encode s)

theorem rootAnswers_value (p : Inputs S W m q r) (z : Nat) (j : Fin H)
    (D : Raw.Delivery (P z) X (bits z) H N) (encode : D.encode = S.e z)
    (s : Raw.Private (P z) X (bits z) H N) (u : Bits (bits z)) :
    rootAnswers j.val (layersCode p z s.1.2) (arr fun a ↦ List.ofFn (s.2 a)) (List.ofFn u) =
      arr (fun a ↦ List.ofFn (Function.update (D.values j.val s) j u a)) := by
  rw [rootAnswers, layersCode, len_arr]
  apply tab_eq
  intro a
  by_cases hit : a = j
  · subst a
    rw [ite_eq_left rfl, Function.update_self]
  rw [ite_eq_right (mt Fin.ext hit), Function.update_of_ne hit]
  exact rawAt_value p z j.val D encode s a

end

variable {A : Type} {enc : A ↪ Word} {c : Local} {z i : A → Nat}
    {rows candidate aux key tested : A → Word}

@[fun_prop] theorem flexAnswers_time (hc : LocalTime c)
    (hz : ComputableInPolyTime z enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hrows : ComputableInPolyTime rows enc encBits) (hcand : ComputableInPolyTime candidate enc encBits)
    (haux : ComputableInPolyTime aux enc encBits) (hkey : ComputableInPolyTime key enc encBits) :
    ComputableInPolyTime (fun a ↦ flexAnswers c (z a) (i a) (rows a) (candidate a) (aux a) (key a))
      enc encBits := by
  unfold flexAnswers
  apply tab_time (len_time hrows)
  have base := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have eq := j.decide_eq' (hi.comp base)
  have lt := unary_lt' j (hi.comp base)
  have msg := right_time (left_time (get_time (hrows.comp base) j))
  have shared := hc.share.comp ((hz.comp base).prod ((haux.comp base).prod msg))
  exact eq.ite_decide (hkey.comp base) (lt.ite_decide (get_time (hcand.comp base) j) shared)

private theorem rawAt_time {j : A → Nat} (hi : ComputableInPolyTime i enc encUnary)
    (hrows : ComputableInPolyTime rows enc encBits) (hcand : ComputableInPolyTime candidate enc encBits)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ rawAt (i a) (rows a) (candidate a) (j a)) enc encBits :=
  (unary_lt' hj hi).ite_decide (get_time hcand hj) (right_time (left_time (get_time hrows hj)))

@[fun_prop] theorem rawAnswers_time (hi : ComputableInPolyTime i enc encUnary)
    (hrows : ComputableInPolyTime rows enc encBits) (hcand : ComputableInPolyTime candidate enc encBits) :
    ComputableInPolyTime (fun a ↦ rawAnswers (i a) (rows a) (candidate a)) enc encBits := by
  unfold rawAnswers
  apply tab_time (len_time hrows)
  have base := ComputableInPolyTime.fst enc encUnary
  exact rawAt_time (hi.comp base) (hrows.comp base) (hcand.comp base)
    (ComputableInPolyTime.snd enc encUnary)

@[fun_prop] theorem rootAnswers_time (hi : ComputableInPolyTime i enc encUnary)
    (hrows : ComputableInPolyTime rows enc encBits) (hcand : ComputableInPolyTime candidate enc encBits)
    (htested : ComputableInPolyTime tested enc encBits) :
    ComputableInPolyTime (fun a ↦ rootAnswers (i a) (rows a) (candidate a) (tested a))
      enc encBits := by
  unfold rootAnswers
  apply tab_time (len_time hrows)
  have base := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact (j.decide_eq' (hi.comp base)).ite_decide (htested.comp base)
    (rawAt_time (hi.comp base) (hrows.comp base) (hcand.comp base) j)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
