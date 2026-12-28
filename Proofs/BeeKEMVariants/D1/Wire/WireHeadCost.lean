module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadTrace

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage Heap

variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

def mainData (q : Fin Q) (a : Variants.C1.Event (Fin M)) (payloadBits : ℕ) : Main (Fin M) :=
  let h := (tr.idx q).state.hist
  let s := h.inbox a.author
  ⟨operation h a,s.card,Threshold.size h.event s,(tr.frame q).n,actionData tr q a,payloadBits⟩

def record (q : Fin Q) (a : Variants.C1.Event (Fin M)) (payloadBits : ℕ) : Record (Fin M) :=
  ⟨causal tr q a,.inr (mainData tr q a payloadBits)⟩

def eventOf {U : Type} (h : Record U) : Option (Variants.C1.Event U) :=
  match h.kind with
  | .inl _ => none
  | .inr d => some (d.op.event h.header.name.1)

theorem real_event (pub : tr.Posted q a) (b : ℕ) :
    eventOf (record tr q a b) = some a := by
  change some ((operation _ a).event (causal tr q a).name.1) = _
  rw [author_count tr pub,operation_event]

theorem slot_count (pub : tr.Posted q a) :
    slotCount (actionData tr q a) =
      match source tr q a with
      | some _ => 0
      | none => (tr.frame q).n := by
  rw [actionData]
  cases source tr q a with
  | some _ => rfl
  | none =>
    change ((historyList tr q a).map _).length = _
    rw [List.length_map,slots_length tr pub]

def factors (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  19 + 3*(causal tr q a).refs.length + 2*slotCount (actionData tr q a)

theorem factors_sequential (pub : tr.Posted q a) (single : ¬forked tr q a) :
    factors tr q a ≤ 22 := by
  have bound := (causal_budget tr pub).2.2
  rw [factors,slot_count tr pub]
  cases h : source tr q a with
  | some u =>
    rw [h] at bound
    rw [bound.1]
    exact Nat.le_refl _
  | none =>
    have empty : (tr.idx q).state.hist.inbox a.author = ∅ := by
      by_contra ne
      obtain ⟨_,_,hit⟩ := single_uses_old (tr.idx q).book _ _ (Finset.ne_empty_iff_nonempty.mp ne) single
      rw [source,hit] at h
      contradiction
    have zero := (tracked tr q a.author).single.1 empty
    rw [prior_links,Head.LocalName.length_links,zero,(initial_dirty tr pub empty).1]
    exact Nat.le_succ _

theorem factors_concurrent (pub : tr.Posted q a) :
    factors tr q a ≤ 25 + 3*beforeCount tr q a + 2*(tr.frame q).n := by
  have bound := (causal_budget tr pub).2.1
  rw [factors,slot_count tr pub]
  cases source tr q a <;> dsimp only <;> omega

def peak (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  max (beforeCount tr q a) (tr.frame q).n

theorem factors_peak (pub : tr.Posted q a) : factors tr q a ≤ 25 + 5*peak tr q a := by
  have := factors_concurrent tr pub
  rw [peak]
  omega

theorem real_bound (q : Fin Q) (a : Variants.C1.Event (Fin M)) (b : ℕ) :
    metadataBits tr.anchor (record tr q a b) ≤
      factors tr q a * indexBits tr.anchor (record tr q a b) :=
  publication_bound tr.anchor (causal tr q a) (mainData tr q a b)

theorem real_sequential (pub : tr.Posted q a) (single : ¬forked tr q a) (b : ℕ) :
    metadataBits tr.anchor (record tr q a b) ≤
      22 * indexBits tr.anchor (record tr q a b) :=
  (real_bound tr q a b).trans (Nat.mul_le_mul_right _ (factors_sequential tr pub single))

theorem real_concurrent (pub : tr.Posted q a) (b : ℕ) :
    metadataBits tr.anchor (record tr q a b) ≤
      (25 + 5*peak tr q a) * indexBits tr.anchor (record tr q a b) :=
  (real_bound tr q a b).trans (Nat.mul_le_mul_right _ (factors_peak tr pub))

end BeeKEMVariants.Dynamic.D1Wire.Meta
