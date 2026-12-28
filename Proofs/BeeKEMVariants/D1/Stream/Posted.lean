module

public import Proofs.BeeKEMVariants.D1.Stream.Dispatch

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire

variable {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    (ok : Witness p x c d k w clock u X I) (sim : Simulates S W z c d)

open D1Wire.Meta ScalarTransfer.KeyLaw UniformEntry

def label (d : Client M Word Word Word A) (s : Frame Q M A) (tags : Tags M) : Word :=
  match decided d s with
  | none => []
  | some e => tags e.author (s.pub.idx.state.count e.author+1)

def primary (p : Inputs S W m t r) (d : Client M Word Word Word A) (x : Fin M) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (key : Code Word) (group : Word) (tags : Tags M) (q : Fin Q) :=
  let state := tracking p d x k w clock u q.val
  sendNow d x p.program z (S.pairs z).length (bits z) key group (label d state.1 tags) q state (u q)

variable {key : Code Word} (group : Word) (tags : Tags M)

include ok sim in
theorem Witness.primary (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1)) :
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    Stream.primary p d x k w clock u key group tags q =
      some (submit p tr X q a key group (tagAt tr tags q a)) := by
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  have eq : label d (tracking p d x k w clock u q.val).1 tags = tagAt tr tags q a := by
    have prior := ok.prefixes q.val q.isLt.le
    rw [ok.tracks sim _ q.isLt.le]
    dsimp only
    rw [label,prior.posting sim,pub]
    dsimp only
    rw [prior.index,tagAt,author_count tr pub]
  change dispatch p d x k w clock u key group (label d (tracking p d x k w clock u q.val).1 tags) q =
    some (submit p tr X q a key group (tagAt tr tags q a))
  rw [eq]
  exact ok.dispatch_eq sim group (tagAt tr tags q a) pub valid

include ok sim in
theorem Witness.main_cost (q : Fin Q)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1)) :
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    (Stream.primary p d x k w clock u key group tags q).elim 0 (fun out ↦ out.value.length) =
      ((tr.idx q).event (tr.cmd q)).elim 0
        (fun a ↦ (submit p tr X q a key group (tagAt tr tags q a)).value.length) := by
  dsimp only
  cases pub : ((Play.actual z x c X k (Play.threshold Q M false) I).idx q).event
      ((Play.actual z x c X k (Play.threshold Q M false) I).cmd q) with
  | none =>
    have absent : Stream.primary p d x k w clock u key group tags q = none :=
      ok.skips sim group (label d (tracking p d x k w clock u q.val).1 tags) q key pub
    rw [absent]; rfl
  | some a =>
    rw [ok.primary sim group tags pub valid]; rfl

def letters (st : Feedback.Log Q M) :=
  ((Finset.univ : Finset (Fin M)).sort (· ≤ ·)).flatMap fun v ↦ (st.site v).files

def total (p : Inputs S W m t r) (d : Client M Word Word Word A) (x : Fin M) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (key : Code Word) (n : ℕ) (group : Word) (tags aux : Tags M) :=
  let st := (tracking p d x k w clock u n).2
  (((List.finRange Q).take n).map fun q ↦
    (primary p d x k w clock u key group tags q).elim 0 (fun out ↦ out.value.length)).sum +
      billed st.idx.state x group aux (letters st)

include ok sim in
theorem Witness.total_eq (n : ℕ) (le : n ≤ Q) (aux : Tags M)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1)) :
    total p d x k w clock u key n group tags aux =
      submittedBits p (Play.actual z x c X k (Play.threshold Q M false) I)
        X key n group tags aux := by
  unfold total
  rw [ok.tracks sim _ le]
  simp_rw [ok.main_cost sim group tags _ valid]
  rfl

end BeeKEMVariants.Dynamic.Stream
end
