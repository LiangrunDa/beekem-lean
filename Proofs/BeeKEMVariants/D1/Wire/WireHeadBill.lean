module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadReceive

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage Controller
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}

variable (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

def limit (q : Fin Q) (a : Variants.C1.Event (Fin M)) (k : Code Word)
    (group auth : Word) (coeff parents : ℕ) :=
  contextBits group auth + coeff*indexBits tr.anchor (info tr q a k) +
    payload k.width (bits z) parents a.row.isSome

def fullPrice (q : Fin Q) (a : Variants.C1.Event (Fin M)) (k : Code Word)
    (group auth : Word) :=
  contextBits group auth + metadataBits tr.anchor (info tr q a k) + keySize tr q a k

theorem full_bound (q : Fin Q) (a : Variants.C1.Event (Fin M)) (k : Code Word)
    (group auth : Word) {coeff parents : ℕ}
    (c : factors tr q a ≤ coeff) (d : (tr.frame q).dirty.card ≤ parents) :
    fullPrice tr q a k group auth ≤ limit tr q a k group auth coeff parents := by
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    exact (real_bound tr q a _).trans (Nat.mul_le_mul_right _ c)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ d) _

theorem full_sequential (pub : tr.Posted q a) (single : ¬forked tr q a)
    (k : Code Word) (group auth : Word) :
    fullPrice tr q a k group auth ≤
      limit tr q a k group auth 22 (2*Nat.clog 2 ((tr.frame q).n+1)) :=
  full_bound tr q a k group auth (factors_sequential tr pub single) (sequential_dirty tr pub single).1

theorem full_live (pub : tr.Posted q a) (single : ¬forked tr q a) (live : a.row.isSome)
    (k : Code Word) (group auth : Word) :
    fullPrice tr q a k group auth ≤ limit tr q a k group auth 22 (Nat.clog 2 (tr.frame q).n) :=
  full_bound tr q a k group auth (factors_sequential tr pub single)
    ((sequential_dirty tr pub single).2 live)

theorem full_concurrent (pub : tr.Posted q a) (k : Code Word) (group auth : Word) :
    fullPrice tr q a k group auth ≤ limit tr q a k group auth
      (25 + 5*peak tr q a) ((tr.frame q).n-1) :=
  full_bound tr q a k group auth (factors_peak tr pub) (frame_cost tr pub).2.1

def tagAt (tags : Tags M) (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  tags (causal tr q a).name.1 (causal tr q a).name.2

def accumulate (n : ℕ) (f : Fin Q → Variants.C1.Event (Fin M) → ℕ) :=
  (((List.finRange Q).take n).map (fun q ↦
    ((tr.idx q).event (tr.cmd q)).elim 0 (f q))).sum

theorem accumulate_le (n : ℕ) {f g : Fin Q → Variants.C1.Event (Fin M) → ℕ}
    (h : ∀ q a, tr.Posted q a → f q a ≤ g q a) :
    accumulate tr n f ≤ accumulate tr n g := by
  unfold accumulate
  induction (List.finRange Q).take n with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    cases sc : (tr.idx q).event (tr.cmd q) with
    | none => exact le_rfl
    | some a => exact h q a sc

def realBits (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (n : ℕ)
    (group : Word) (tags : Tags M) :=
  accumulate tr n fun q a ↦ (submit p tr X q a k group (tagAt tr tags q a)).value.length

theorem real_sum (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (n : ℕ) (group : Word) (tags : Tags M) :
    realBits p tr X k n group tags =
      accumulate tr n (fun q a ↦ fullPrice tr q a k group (tagAt tr tags q a)) := by
  apply Nat.le_antisymm
  · exact accumulate_le tr n (fun q a pub ↦
      (length_submit p tr ordinary honest pub ok group (tagAt tr tags q a)).le)
  exact accumulate_le tr n (fun q a pub ↦
    (length_submit p tr ordinary honest pub ok group (tagAt tr tags q a)).ge)

open scoped Classical in

def budget (q : Fin Q) (a : Variants.C1.Event (Fin M)) (k : Code Word) (group auth : Word) :=
  if forked tr q a then limit tr q a k group auth (25+5*peak tr q a) ((tr.frame q).n-1)
  else if a.row.isSome then limit tr q a k group auth 22 (Nat.clog 2 (tr.frame q).n)
  else limit tr q a k group auth 22 (2*Nat.clog 2 ((tr.frame q).n+1))

theorem real_limit (pub : tr.Posted q a) (k : Code Word) (group auth : Word) :
    fullPrice tr q a k group auth ≤ budget tr q a k group auth := by
  unfold budget
  split
  · exact full_concurrent tr pub k group auth
  rename_i single
  split
  · rename_i live
    exact full_live tr pub single live k group auth
  exact full_sequential tr pub single k group auth

def submittedBits (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (n : ℕ)
    (group : Word) (main aux : Tags M) :=
  realBits p tr X k n group main +
    billed (tr.base n).state tr.anchor group aux (allPapers tr n)

theorem submitted_bound (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (n : ℕ) (group : Word) (main aux : Tags M) :
    let ps := allPapers tr n
    let cost := accumulate tr n (fun q a ↦ budget tr q a k group (tagAt tr main q a))
    submittedBits p tr X k n group main aux ≤
      cost + (extras group aux ps + 7*overlaps tr n*largest (tr.base n).state tr.anchor group aux ps) := by
  rw [submittedBits,real_sum p tr ordinary honest ok]
  exact Nat.add_le_add (accumulate_le tr n (fun _ _ pub ↦ real_limit tr pub _ _ _))
    (total_billed tr n group aux)

abbrev Multiplicity (M : ℕ) := Fin M → ℕ → ℕ

def forwarded (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (n : ℕ)
    (group : Word) (main aux : Tags M) (f g : Multiplicity M) :=
  accumulate tr n (fun q a ↦
    let h := causal tr q a
    f h.name.1 h.name.2 * (submit p tr X q a k group (tagAt tr main q a)).value.length) +
  ((allPapers tr n).map (fun u ↦
    g u.signer u.seq * (encode tr.anchor (letter (tr.base n).state group aux u)).length)).sum

theorem once (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (n : ℕ)
    (group : Word) (main aux : Tags M) :
    forwarded p tr X k n group main aux (fun _ _ ↦ 1) (fun _ _ ↦ 1) =
      submittedBits p tr X k n group main aux := by
  simp only [forwarded,Nat.one_mul,submittedBits,realBits,billed]

theorem weighted (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (n : ℕ) (group : Word) (main aux : Tags M) (f g : Multiplicity M) :
    forwarded p tr X k n group main aux f g =
      accumulate tr n (fun q a ↦ let h := causal tr q a
        f h.name.1 h.name.2 * fullPrice tr q a k group (tagAt tr main q a)) +
      ((allPapers tr n).map (fun u ↦
        g u.signer u.seq * (contextBits group (aux u.signer u.seq) +
          metadataBits tr.anchor (letter (tr.base n).state group aux u).info))).sum := by
  unfold forwarded
  apply congrArg₂ Nat.add
  · apply Nat.le_antisymm
    · exact accumulate_le tr n (fun q a pub ↦ Nat.mul_le_mul_left _
        (length_submit p tr ordinary honest pub ok group (tagAt tr main q a)).le)
    exact accumulate_le tr n (fun q a pub ↦ Nat.mul_le_mul_left _
      (length_submit p tr ordinary honest pub ok group (tagAt tr main q a)).ge)
  simp only [letter,length_attach]

end BeeKEMVariants.Dynamic.D1Wire.Meta
