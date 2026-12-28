module

public import Proofs.BeeKEMVariants.D1.Wire.WireCodec
public import Proofs.BeeKEMVariants.D1.History.RecoverRead

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z n i : ℕ} {q : Fin Q} {x : Fin M} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}

section Width
open Cslib Turing.MultiTapeTM ComputableInPolyTime

theorem public_width (p : Frontier.Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      ∀ z (v : Seed S z), (W.pk z (generate S z v).1).length ≤ cap z := by
  obtain ⟨c,d,h⟩ := p.good.time.pair.fst'.polyBounded_length.exists_le
  let cap := fun z ↦ c * (2*z + 1 + (S.pairs z).length + 1)^d
  refine ⟨cap,unary_mul' (.const c) ((unary_pow d).comp
    (unary_add' (unary_add' (unary_add' (unary_mul' (.const 2) id') (.const 1))
      p.size.pairs) (.const 1))),?_⟩
  intro z v
  have e := h (z,List.ofFn v)
  simp only [length_encProd,encBits_apply,encUnary_apply,List.length_replicate,
    List.length_ofFn,p.good.keys z v] at e
  exact e

end Width

def envelope {α β : Type} (k : Code α) (w : Code β) (headBits auth : Word) (xs : Patch α β) :=
  headBits ++ write k w xs ++ auth

def onHistory {α β : Type} (k : Code α) (w : Code β)
    (g : Variants.C1.History (Fin M)) (i : ℕ) (u : Word) :=
  read k w M (Recover.layout g i).dirty (g.event i).row.isSome u

def metadataOnly (idx : Stage.Index Q M) : Stage.Public Q M Unit Unit :=
  ⟨idx,fun _ ↦ []⟩

def receivingHistory (idx : Stage.Index Q M) (x : Fin M) :=
  Recover.localHistory (Recover.snapshot_coherent (metadataOnly idx) x ([] : Held Unit))

section Generic
variable {α β γ : Type} {k : Code α} {w : Code γ}
    (run : Trace Q M α β γ A)

theorem live_eq (pub : run.Posted q a) :
    (run.idx q).live (run.cmd q) = a.row.isSome := by
  rw [Stage.Index.live,show _ = some a from pub]
  rfl

theorem envelope_length (pub : run.Posted q a) (h : Valid k w (data run q))
    (headBits auth : Word) :
    (envelope k w headBits auth (run.patch q)).length = headBits.length +
      payload k.width w.width (run.frame q).dirty.card a.row.isSome + auth.length := by
  rw [envelope,List.length_append,List.length_append,patch_eq run pub,
    write_length h,live_eq run pub]

theorem read_history (pub : run.Posted q a) (h : Valid k w (data run q))
    (later : q.val < n) (le : n ≤ Q) {g : Variants.C1.History (Fin M)}
    (sub : g.Extends (run.base n).state.hist) (got : (run.idx q).state.hist.rank ∈ g.seen)
    (tail : Word) :
    onHistory k w g (run.idx q).state.hist.rank (write k w (run.patch q) ++ tail) =
      (represent k.raw w.raw (run.patch q),tail) := by
  have ext := Recover.later_history run pub later le
  have e := ext.event _ (show (run.idx q).state.hist.rank ∈
    ((run.idx q).state.hist.publish a).seen from Finset.mem_insert_self ..)
  rw [History.publish_event] at e
  have l := Recover.layout_trace run n le _ (sub.seen got)
  rw [Recover.frame_eq run pub later le] at l
  rw [onHistory,← Recover.layout_stable sub got,l,← sub.event _ got,e,
    patch_eq run pub,live_eq run pub]
  exact read_write h M _ _ _

theorem read_local (pub : run.Posted q a) (h : Valid k w (data run q))
    (later : q.val < n) (le : n ≤ Q)
    (got : (run.idx q).state.hist.rank ∈ (run.base n).state.hist.inbox x)
    (headBits auth : Word) :
    let g := receivingHistory (run.base n) x
    onHistory k w g (run.idx q).state.hist.rank
      ((envelope k w headBits auth (run.patch q)).drop headBits.length) =
        (represent k.raw w.raw (run.patch q),auth) := by
  dsimp only [envelope]
  rw [List.append_assoc,List.drop_left]
  exact read_history run pub h later le
    (Recover.local_extends (metadataOnly (run.base n)) x ([] : Held Unit)) got auth

end Generic

variable (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code (P z).PK}

theorem valid_generated (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (generate S z v).1) (q : Fin Q) :
    Valid k (words (bits z)) (data tr q) := by
  constructor
  · rw [data,honest]
    exact ok _
  · intro i
    rw [data,honest]
    exact ok _
  · intro i s
    refine ⟨?_,words_ok _⟩
    rw [data,honest]
    exact ok _
  refine ⟨?_,words_ok _⟩
  rw [data,honest]
  exact ok _

theorem actual_read (honest : tr.lane = Recover.lane S z X)
    (pub : tr.Posted q a) (ok : ∀ v : Seed S z, k.ok (generate S z v).1)
    (raw : k.raw = W.pk z) (later : q.val < n) (le : n ≤ Q)
    (got : (tr.idx q).state.hist.rank ∈ (tr.base n).state.hist.inbox x)
    (headBits auth : Word) :
    let g := receivingHistory (tr.base n) x
    onHistory k (words (bits z)) g (tr.idx q).state.hist.rank
      ((envelope k (words (bits z)) headBits auth (tr.patch q)).drop headBits.length) =
        (represent (W.pk z) List.ofFn (tr.patch q),auth) := by
  rw [← raw]
  exact read_local tr pub (valid_generated tr honest ok q) later le got headBits auth

theorem actual_injective (W : Wire P) (z b : ℕ) :
    Function.Injective (represent (W.pk z) (fun v : Bits b ↦ List.ofFn v)) :=
  represent_injective (W.pk z).injective List.ofFn_injective

theorem actual_length (honest : tr.lane = Recover.lane S z X)
    (pub : tr.Posted q a) (ok : ∀ v : Seed S z, k.ok (generate S z v).1)
    (headBits auth : Word) :
    (envelope k (words (bits z)) headBits auth (tr.patch q)).length =
      headBits.length + payload k.width (bits z) (tr.frame q).dirty.card a.row.isSome +
        auth.length :=
  envelope_length tr pub (valid_generated tr honest ok q) headBits auth

end BeeKEMVariants.Dynamic.D1Wire
