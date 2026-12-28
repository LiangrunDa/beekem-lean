module

public import Proofs.BeeKEMVariants.D1.Wire.WireBridge

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Stage Roster

variable {Q M z i : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A α β γ : Type}

section Shape
variable (run : Trace Q M α β γ A)

def forked (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  let h := (run.idx q).state.hist
  h.dag.Fork (h.inbox a.author)

theorem active_count (pub : run.Posted q a) :
    let h := (run.idx q).state.hist
    (run.frame q).n = (members (h.publish a) (post h a)).card := by
  rw [show (run.frame q).n = (after (run.idx q).state.hist a).card from (run.fit pub).count.symm]
  dsimp only [after]
  rw [card_members]

theorem fork_dirty (pub : run.Posted q a) (fork : forked run q a) :
    (run.frame q).dirty.card = (run.frame q).n - 1 := by
  have no : sourceVersion (run.idx q).book (run.idx q).state.hist a.author = none := by
    cases e : sourceVersion (run.idx q).book (run.idx q).state.hist a.author with
    | none => rfl
    | some u =>
      obtain ⟨j,_,eq,_⟩ := sourced e
      have hj : j ∈ (run.idx q).state.hist.inbox a.author := by
        rw [eq]
        exact Finset.mem_insert_self ..
      exact False.elim (fork.2 j hj eq)
  have h := (frame_cost run pub).2.2
  rw [no] at h
  exact h

theorem initial_dirty (pub : run.Posted q a)
    (empty : (run.idx q).state.hist.inbox a.author = ∅) :
    (run.frame q).n = 1 ∧ (run.frame q).dirty.card = 0 := by
  have one := Finset.card_le_card
    (roster_sub ((run.idx q).state.hist.publish a) (post (run.idx q).state.hist a))
  change (after (run.idx q).state.hist a).card ≤ _ at one
  rw [(run.fit pub).count,post,DAG.atEvent,History.publish_past,empty] at one
  simp at one
  have := run.positive pub
  have := (frame_cost run pub).2.1
  omega

private theorem source_dirty (pub : run.Posted q a) {u : Stage.Version Q M}
    (old : sourceVersion (run.idx q).book (run.idx q).state.hist a.author = some u) :
    (run.frame q).dirty.card ≤ 2 * Nat.clog 2 ((run.frame q).n+1) ∧
    (a.row.isSome → (run.frame q).dirty.card ≤ Nat.clog 2 (run.frame q).n) := by
  obtain ⟨_,_,_,permit⟩ := Stage.Index.origin pub
  have legal := (edit_ok q permit ((run.certified q).cat.get old)).2
  have work : run.frame q =
      edit q (run.idx q).state.hist.rank u (action (run.idx q).state.hist u a) := by
    rw [Trace.frame,Stage.Index.work,show _ = some a from pub]
    dsimp only [Stage.publish]
    rw [old]
  constructor
  · have h := (frame_cost run pub).2.2
    rw [old] at h
    apply Nat.le_trans h
    apply Nat.mul_le_mul_left
    apply Nat.clog_mono_right
    apply max_le _ (Nat.le_succ _)
    rw [work]
    cases action (run.idx q).state.hist u a <;> simp only [edit] <;> omega
  intro live
  rw [work]
  cases a with
  | join x => exact add_cost u.n
  | update x => exact depth (leaf_iff.mp legal).2
  | grant _ _ | remove _ _ => contradiction

theorem sequential_dirty (pub : run.Posted q a) (single : ¬forked run q a) :
    (run.frame q).dirty.card ≤ 2 * Nat.clog 2 ((run.frame q).n+1) ∧
    (a.row.isSome → (run.frame q).dirty.card ≤ Nat.clog 2 (run.frame q).n) := by
  by_cases ne : ((run.idx q).state.hist.inbox a.author).Nonempty
  · obtain ⟨_,_,old⟩ := single_uses_old (run.idx q).book _ _ ne single
    exact source_dirty run pub old
  rw [(initial_dirty run pub (Finset.not_nonempty_iff_eq_empty.mp ne)).2]
  exact ⟨Nat.zero_le _,fun _ ↦ Nat.zero_le _⟩

end Shape

structure Charge where
  transmitted : ℕ
  algorithms : Counts
  deriving DecidableEq

def price (p b count : ℕ) (live : Bool) (headBits auth : Word) : Charge :=
  ⟨headBits.length + payload p b count live + auth.length,calls count live⟩

def Charge.Within (u v : Charge) : Prop :=
  u.transmitted ≤ v.transmitted ∧ u.algorithms.pairs ≤ v.algorithms.pairs ∧
  u.algorithms.shares ≤ v.algorithms.shares ∧ u.algorithms.xors ≤ v.algorithms.xors ∧
  u.algorithms.sessions ≤ v.algorithms.sessions

theorem price_mono (p b : ℕ) {u v : ℕ} (le : u ≤ v) (live : Bool) (headBits auth : Word) :
    (price p b u live headBits auth).Within (price p b v live headBits auth) := by
  have h := Nat.mul_le_mul_right (3*p+2*b) le
  simp only [Charge.Within,price,payload,calls]
  omega

variable (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code (P z).PK}

def measured (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (k : Code (P z).PK) (headBits auth : Word) : Charge :=
  ⟨(envelope k (words (bits z)) headBits auth (tr.patch q)).length,
    (transmit p tr X q a).cost⟩

theorem exact_charge (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (ok : ∀ v : Seed S z, k.ok (generate S z v).1) (headBits auth : Word) :
    (transmit p tr X q a).value = represent (W.pk z) List.ofFn (tr.patch q) ∧
    measured p tr X q a k headBits auth =
      price k.width (bits z) (tr.frame q).dirty.card a.row.isSome headBits auth := by
  refine ⟨transmit_eq p tr ordinary honest pub,?_⟩
  rw [measured,actual_length tr honest pub ok,transmit_cost p tr pub]
  rfl

theorem concurrent (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (ok : ∀ v : Seed S z, k.ok (generate S z v).1) (headBits auth : Word) :
    (measured p tr X q a k headBits auth).Within
      (price k.width (bits z) ((tr.frame q).n-1) a.row.isSome headBits auth) := by
  rw [(exact_charge p tr ordinary honest pub ok headBits auth).2]
  exact price_mono _ _ (frame_cost tr pub).2.1 _ _ _

theorem fork_exact (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (fork : forked tr q a) (ok : ∀ v : Seed S z, k.ok (generate S z v).1)
    (headBits auth : Word) :
    measured p tr X q a k headBits auth =
      price k.width (bits z) ((tr.frame q).n-1) a.row.isSome headBits auth := by
  rw [(exact_charge p tr ordinary honest pub ok headBits auth).2,fork_dirty tr pub fork]

theorem sequential (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (single : ¬forked tr q a) (ok : ∀ v : Seed S z, k.ok (generate S z v).1)
    (headBits auth : Word) :
    (measured p tr X q a k headBits auth).Within
      (price k.width (bits z) (2 * Nat.clog 2 ((tr.frame q).n+1)) a.row.isSome headBits auth) := by
  rw [(exact_charge p tr ordinary honest pub ok headBits auth).2]
  exact price_mono _ _ (sequential_dirty tr pub single).1 _ _ _

theorem sequential_live (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (single : ¬forked tr q a) (live : a.row.isSome)
    (ok : ∀ v : Seed S z, k.ok (generate S z v).1) (headBits auth : Word) :
    (measured p tr X q a k headBits auth).Within
      (price k.width (bits z) (Nat.clog 2 (tr.frame q).n) true headBits auth) := by
  rw [(exact_charge p tr ordinary honest pub ok headBits auth).2,live]
  exact price_mono _ _ ((sequential_dirty tr pub single).2 live) _ _ _

end BeeKEMVariants.Dynamic.D1Wire
