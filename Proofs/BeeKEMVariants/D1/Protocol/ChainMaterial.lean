module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialTrace

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

def Linear (g : History (Fin M)) : Prop :=
  ∀ ⦃i⦄, i ∈ g.seen → ∀ ⦃j⦄, j ∈ g.seen → i < j → i ∈ g.dag.past j

def Chain (n : ℕ) := Linear (tr.base n).state.hist

theorem Linear.back {h : History (Fin M)} (line : Linear h) (up : g.Extends h) : Linear g := by
  intro i hi j hj lt
  rw [← up.past j hj]
  exact line (up.seen hi) (up.seen hj) lt

theorem back (line : Chain tr n) (le : j ≤ n) (last : n ≤ Q) : Chain tr j :=
  Linear.back line (Home.progress tr le last).hist

theorem before (line : Chain tr n) (lt : b.val < n) (last : n ≤ Q) :
    Linear (tr.idx b).state.hist := by
  rw [tr.old]
  exact back tr line lt.le last

theorem Linear.single (line : Linear g) (sub : s ⊆ g.seen) (closed : g.dag.Closed s)
    (nonempty : s.Nonempty) : s = g.dag.atEvent (s.max' nonempty) := by
  refine Finset.Subset.antisymm ?_ (g.dag.event_subset closed (s.max'_mem nonempty))
  intro i hi
  rcases (Finset.le_max' s i hi).eq_or_lt with eq | lt
  · exact Finset.mem_insert.mpr (.inl eq)
  exact Finset.mem_insert_of_mem (line (sub hi) (sub (s.max'_mem _)) lt)

theorem Linear.simple (line : Linear g) (x : Fin M) : ¬g.dag.Fork (g.inbox x) :=
  fun h ↦ h.2 _ ((g.inbox x).max'_mem h.1) (line.single (g.sub x) (g.localClosed x) h.1)

theorem serial (line : Chain tr n) (lt : b.val < n) (last : n ≤ Q) (e : Event (Fin M)) :
    ¬forked tr b e := (before tr line lt last).simple e.author

theorem complete (line : Chain tr n) (lt : b.val < n) (last : n ≤ Q)
    (pub : tr.Posted b e) :
    (tr.idx b).state.hist.inbox e.author = (tr.idx b).state.hist.seen := by
  have now : Linear ((tr.idx b).state.hist.publish e) := by
    rw [← Meta.history_eq tr pub]
    exact back tr line lt last
  refine Finset.Subset.antisymm ((tr.idx b).state.hist.sub _) ?_
  intro i hi
  have seen : (tr.idx b).state.hist.rank ∈ ((tr.idx b).state.hist.publish e).seen :=
    Finset.mem_insert_self ..
  have old := now (((tr.idx b).state.hist.publish_extends e).seen hi) seen
    ((tr.idx b).state.hist.before hi)
  rwa [History.publish_past] at old

theorem shape (b : Fin Q) (e : Event (Fin M)) (single : ¬forked tr b e) :
    HotWire.refs tr b e = [] ∨ ∃ key, HotWire.refs tr b e = [.inl key] := by
  have ok := (Meta.tracked tr b e.author).single
  rw [HotWire.refs,Meta.prior_links]
  by_cases empty : (tr.idx b).state.hist.inbox e.author = ∅
  · exact .inl (by rw [ok.1 empty]; rfl)
  have old := Finset.ne_empty_iff_nonempty.mp empty
  have someEq : ∃ j, (tr.idx b).state.hist.inbox e.author = (tr.idx b).state.hist.dag.atEvent j := by
    by_contra! miss
    exact single ⟨old,fun j _ ↦ miss j⟩
  obtain ⟨j,eq⟩ := someEq
  exact .inr ⟨address (tr.idx b).state j,by rw [ok.2 j eq]; rfl⟩
theorem Linear.publish (line : Linear g) (e : Event (Fin M))
    (all : g.inbox e.author = g.seen) : Linear (g.publish e) := by
  intro i hi j hj lt
  rcases Finset.mem_insert.mp hj with rfl | old
  · rw [History.publish_past,all]
    exact (Finset.mem_insert.mp hi).resolve_left lt.ne
  rw [(g.publish_extends e).past j old]
  have less := lt.trans (g.before old)
  exact line ((Finset.mem_insert.mp hi).resolve_left less.ne) old lt

theorem chain_iff (last : n ≤ Q) :
    Chain tr n ↔ ∀ b : Fin Q, b.val < n → ∀ e, tr.Posted b e →
      (tr.idx b).state.hist.inbox e.author = (tr.idx b).state.hist.seen := by
  refine ⟨fun h _ lt _ sent ↦ complete tr h lt last sent,?_⟩
  intro all
  induction n with
  | zero =>
    rw [Chain,Trace.base,tr.start]
    intro i hi
    exact (Finset.notMem_empty _ hi).elim
  | succ m ih =>
    let q : Fin Q := ⟨m,last⟩
    have prev : Linear (tr.idx q).state.hist := by
      rw [tr.old]
      exact ih (Nat.le_of_succ_le last) (fun b lt ↦ all b (lt.trans (Nat.lt_succ_self _)))
    rw [Chain,show m+1 = q.val+1 from rfl,tr.ending,Trace.after,Stage.Index.history]
    cases eq : (tr.idx q).plan (tr.cmd q) with
    | publish e =>
      exact prev.publish e (all q (Nat.lt_succ_self _) e (Stage.Index.event_iff.mpr eq))
    | _ => exact prev
def Bare (h : Header (Fin M)) : Prop := h.refs.filterMap Sum.getRight? = []

def Direct (n : ℕ) : Prop := ∀ b : Fin Q, b.val < n → ∀ e, tr.Posted b e → Bare (Meta.causal tr b e)

theorem bare (single : ¬forked tr b e) : Bare (Meta.causal tr b e) := by
  change (HotWire.refs tr b e).filterMap Sum.getRight? = []
  rcases shape tr b e single with h | ⟨key,h⟩ <;> rw [h] <;> rfl

theorem direct (line : Chain tr n) (last : n ≤ Q) : Direct tr n :=
  fun _ lt e _ ↦ bare tr (serial tr line lt last e)

theorem reply (h : Bare (Meta.causal tr b e)) (n : ℕ) :
    Material.response tr n b e = [] ∧ Material.load (Material.report tr n b e) = [] := by
  refine ⟨Material.absent tr h _,?_⟩
  unfold Bare at h
  simp only [Material.load,Material.report,h,List.flatMap_nil]
theorem blank (all : Direct tr n) (last : n ≤ Q) (x : Fin M) :
    Material.rows (Material.log tr n x) = [] ∧ Material.packets (Material.log tr n x) = [] := by
  have data : ∀ p ∈ Material.log tr n x, Material.load p = [] ∧ p.2 = [] := by
    intro p mem
    obtain ⟨b,e,sent,lt,rfl⟩ := Material.past tr last mem
    exact (reply tr (all b lt e sent) n).symm
  constructor
  · exact List.flatMap_eq_nil_iff.mpr (fun p hp ↦ (data p hp).1)
  exact List.flatMap_eq_nil_iff.mpr (fun p hp ↦ by rw [(data p hp).2,List.map_nil])

theorem capacity (all : Direct tr n) (last : n ≤ Q) (B : ℕ) (x : Fin M) :
    Material.total_rows tr n x = 0 ∧ Material.machine tr B n x = Head.Relay.Device.base := by
  rw [← Material.exact_rows tr last x,Material.machine,Material.device,(blank tr all last x).1]
  exact ⟨rfl,rfl⟩
end Proofs.BeeKEM.Variants.C1.ChainMaterial
