module

public import Proofs.BeeKEMVariants.D1.Transport.FanLine

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Fan

open Security

variable {U Sig : Type} {d : DAG} {s : View} {ps : Archive U Sig} {rs : List Link}

def real : Link → Option ℕ
  | .real i => some i
  | .note _ => none

def raw (rs : List Link) : View := (rs.filterMap real).toFinset

def segment : Archive U Sig → View
  | [] => ∅
  | p :: ps => if (p.body.filterMap aux).isEmpty then raw p.body
    else raw p.body ∪ segment ps

def owing (ps : Archive U Sig) (s : View) := (segment ps \ s).card

theorem owing_zero : owing ps s = 0 ↔ segment ps ⊆ s := by
  rw [owing, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]

theorem owing_add (ps : Archive U Sig) (s : View) (i : ℕ) :
    owing ps (insert i s) + (if i ∈ segment ps \ s then 1 else 0) = owing ps s := by
  have eq : segment ps \ insert i s = (segment ps \ s).erase i := by
    ext a
    simp
    tauto
  unfold owing
  rw [eq]
  split
  · rename_i mem
    exact Finset.card_erase_add_one mem
  · rename_i miss
    rw [Finset.erase_eq_of_notMem miss, Nat.add_zero]

theorem direct_iff (closed : d.Closed s) (a : ℕ → View) (rs : List Link) :
    expand d a rs ⊆ s ↔
    raw rs ⊆ s ∧ ∀ k ∈ rs.filterMap aux, a k ⊆ s := by
  induction rs with
  | nil => simp [raw, expand]
  | cons r rs ih =>
    cases r with
    | real j =>
      have eq : d.atEvent j ⊆ s ↔ j ∈ s :=
        ⟨fun inc ↦ inc (Finset.mem_insert_self ..), d.event_subset closed⟩
      have hd : raw (.real j :: rs) = insert j (raw rs) := by
        rw [raw, List.filterMap_cons, raw]
        exact List.toFinset_cons
      have tail : (.real j :: rs).filterMap aux = rs.filterMap aux := rfl
      rw [expand, read, Finset.union_subset_iff, eq, ih, hd, Finset.insert_subset_iff, tail]
      exact and_assoc.symm
    | note k =>
      have hd : raw (.note k :: rs) = raw rs := rfl
      have tail : (.note k :: rs).filterMap aux = k :: rs.filterMap aux := rfl
      rw [expand, read, Finset.union_subset_iff, ih, hd, tail, List.forall_mem_cons]
      exact and_left_comm

theorem segment_iff {p : Note U Sig} :
    segment (p :: ps) ⊆ s ↔
      raw p.body ⊆ s ∧ (p.body.filterMap aux ≠ [] → owing ps s = 0) := by
  unfold segment
  by_cases hit : p.body.filterMap aux = []
  · simp [hit]
  · simp [hit, Finset.union_subset_iff, owing_zero]

theorem ready (closed : d.Closed s) (log : Line ps) (head : Last ps.length rs) :
    expand d (archive d ps) rs ⊆ s ↔
      raw rs ⊆ s ∧ (rs.filterMap aux ≠ [] → owing ps s = 0) := by
  induction log generalizing rs with
  | nil =>
    rw [direct_iff closed]
    rcases head with bare | ⟨k, eq, _⟩
    · simp [bare]
    · simp at eq
  | @cons p older prior order last ih =>
    rw [direct_iff closed]
    rcases head with bare | ⟨k, eq, tip⟩
    · simp [bare]
    · have same : k = older.length := (Nat.succ.inj eq).symm
      subst k
      rw [tip]
      simp only [List.mem_singleton, forall_eq, ne_eq, List.cons_ne_nil, not_false_eq_true,
        true_implies, owing_zero, archive, Function.update_self, segment_iff, ih last]

variable [LinearOrder U] {ft : Ledger.State U} {r : Request U} {e : Event U}

theorem published (sign : Sign U Sig) (anchor : U) (xs : List (Request U))
    (sent : Ledger.plan (Ledger.run (Ledger.init anchor) xs) r = .publish e)
    (later : Ledger.Progress (Ledger.step (Ledger.run (Ledger.init anchor) xs) r) ft) (y : U) :
    let st := Ledger.run (Ledger.init anchor) xs
    let q := Trace.endpoint sign e.author anchor xs
    let wait := ft.hist.inbox y
    ft.hist.dag.past st.hist.rank ⊆ wait ↔
      raw q.top.wire ⊆ wait ∧ (q.top.wire.filterMap aux ≠ [] → owing q.files wait = 0) := by
  let st := Ledger.run (Ledger.init anchor) xs
  have auth := (Trace.tracked sign e.author anchor xs).valid
  have ext := ((Ledger.step_progress st r).trans later).hist
  have view := (auth.extend ext).exactView
  have log := history sign e.author anchor xs
  have post : (st.hist.publish e).Extends ft.hist := by
    rw [← Ledger.history_publish sent]
    exact later.hist
  have known : st.hist.rank ∈ (st.hist.publish e).seen := Finset.mem_insert_self ..
  have eq := (post.past _ known).trans (st.hist.publish_past e)
  dsimp only
  rw [eq, ← view]
  exact ready (ft.hist.localClosed y) log.papers log.wire

end Proofs.BeeKEM.Variants.C1.Head.Fan
