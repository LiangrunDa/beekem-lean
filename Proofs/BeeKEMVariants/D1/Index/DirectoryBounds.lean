module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryHeap

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

open Tree

def Tree.Ref.slot : Tree.Ref → Nat
  | .leaf i | .node i => i

structure SafeRow (n : Nat) (m : Memory) (w : Line) : Prop where
  slot : w.1 < n
  left : w.2.left.slot < n
  right : w.2.right.slot < n
  test : w.2.test < span (m.key w.1)

variable {lo : Nat} {t : Tree} {m : Memory} {s : Index} {h : Heap}

theorem safe_rows (good : Good lo t) (ready : m.Models t) {n : Nat}
    (range : ∀ e, t.Has e → e.id < n) :
    t.top.slot < n ∧ ∀ w ∈ t.nodes, SafeRow n m w := by
  induction good with
  | tip => exact ⟨range _ rfl, fun _ h ↦ by contradiction⟩
  | @fork lo p i l r _ sample _ _ below above ihl ihr =>
    obtain ⟨_,left,right⟩ := ready.fork
    obtain ⟨lh,ls⟩ := ihl left (fun e mem ↦ range e (.inl mem))
    obtain ⟨rh,rs⟩ := ihr right (fun e mem ↦ range e (.inr mem))
    refine ⟨range _ sample,?_⟩
    intro w hw
    rw [nodes,List.mem_cons,List.mem_append] at hw
    rcases hw with rfl | hit | hit
    · refine ⟨range _ sample,lh,rh,?_⟩
      change i < span (m.key p.id)
      rw [ready.keys _ sample]
      exact sample.elim (fun h ↦ below.length h) (fun h ↦ above.length h)
    · exact ls _ hit
    exact rs _ hit

namespace Heap

theorem Layout.bounded (ok : Layout s h) (valid : s.Valid) (root : s.root = some t) :
    t.top.slot < h.used ∧ ∀ w ∈ t.nodes, SafeRow h.used h.mem w := by
  rw [ok.size]
  exact safe_rows (valid.shape _ root) (ok.packed _ root).1 (bound valid root)

theorem Layout.tail (ok : Layout s h) (valid : s.Valid) (m' : Memory)
    (same : ∀ i < h.used, m'.key i = h.mem.key i ∧ m'.node i = h.mem.node i) :
    Layout s {h with mem := m'} := by
  refine ⟨ok.root,ok.size,?_⟩
  intro t root
  obtain ⟨source,clean⟩ := ok.packed _ root
  refine ⟨⟨?_,?_⟩,clean⟩
  · intro e mem
    have lt := bound valid root e mem
    rw [← ok.size] at lt
    exact (same e.id lt).1.trans (source.keys _ mem)
  intro w hw
  have lt := ((ok.bounded valid root).2 w hw).slot
  exact (same w.1 lt).2.trans (source.nodes _ hw)

theorem command_nodes (ok : Layout s h) (valid : s.Valid) (q : Bits) :
    ∀ w ∈ (h.command q).lines, ∃ t, (s.intern q).state.root = some t ∧ w ∈ t.nodes := by
  simp only [command,ok.root,ok.size,Index.intern]
  cases root : s.root with
  | none => simp
  | some t =>
    simp only [Option.map_some,navigated ok valid root]
    split
    · simp
    let d := (compareBits q (candidate q t).1.key).1
    let x : Entry := ⟨q,s.used⟩
    have good := valid.shape _ root
    have cost := (patch_charges good x (Nat.zero_le d)).2
    have route := Memory.prepare_eq (ok.packed _ root).1 x d cost
    dsimp only [x,d] at route
    rw [route]
    exact fun w hw ↦ ⟨_,rfl,(patch_spec x d t).1.rows.included w hw⟩

theorem command_safe (ok : Layout s h) (valid : s.Valid) (q : Bits) :
    let a := h.command q
    let u := h.commit q a
    a.slot < u.used ∧ u.used ≤ h.used + 1 ∧
      ∀ w ∈ a.lines, SafeRow u.used u.mem w := by
  have out := execute ok valid q
  have stable := Index.stable valid q
  refine ⟨?_,?_,?_⟩
  · rw [out.slot,out.layout.size]
    exact stable.bound
  · rw [out.layout.size,ok.size]
    exact stable.grows.2.1
  intro w hw
  obtain ⟨t,root,mem⟩ := command_nodes ok valid q w hw
  exact (out.layout.bounded stable.valid root).2 _ mem

theorem price (ok : Layout s h) (valid : s.Valid) (q : Bits) :
    (h.read q).2 ≤ 4*q.size + 5 ∧
    (h.command q).steps ≤ 6*q.size + 8 ∧ (h.command q).lines.length ≤ 2 := by
  have out := execute ok valid q
  rw [read_eq ok valid,out.steps]
  have lookup := valid.read_cost q
  unfold span at lookup
  exact ⟨by omega,(Index.stable valid q).cost,out.writes⟩

end Heap
end BeeKEMVariants.Dynamic.Directory
