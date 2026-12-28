module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryPatch

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

open Tree

structure Memory where
  key : Nat → Bits
  node : Nat → Row

namespace Memory

structure Models (m : Memory) (t : Tree) : Prop where
  keys : ∀ e, t.Has e → m.key e.id = e.key
  nodes : Stored m.node t

variable {m : Memory} {t l r : Tree} {i n : Nat} {p x : Entry}

theorem Models.fork (ok : Models m (.fork p i l r)) :
    m.node p.id = ⟨i,l.top,r.top⟩ ∧ Models m l ∧ Models m r := by
  refine ⟨ok.nodes _ (List.mem_cons_self ..),⟨fun e h ↦ ok.keys e (.inl h),?_⟩,
    ⟨fun e h ↦ ok.keys e (.inr h),?_⟩⟩
  · exact fun w h ↦ ok.nodes w (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  exact fun w h ↦ ok.nodes w (List.mem_cons_of_mem _ (List.mem_append_right _ h))

def entry (m : Memory) (i : Nat) : Entry := ⟨m.key i,i⟩

theorem Models.sample (ok : Models m t) (mem : t.Has p) : m.entry p.id = p := by
  rw [entry,ok.keys p mem]

def route (m : Memory) (q : Bits) (ptr : Ref) : Nat → Entry × Nat
  | 0 => (m.entry 0,0)
  | fuel+1 =>
    match ptr with
    | .leaf id => (m.entry id,1)
    | .node id =>
      let row := m.node id
      if row.test < span q then
        let child := if bit q row.test then row.right else row.left
        let out := m.route q child fuel
        (out.1,out.2+1)
      else (m.entry id,1)

theorem route_eq {lo : Nat} (shape : Good lo t) (ok : Models m t) (q : Bits)
    (room : (candidate q t).2 ≤ n) : m.route q t.top n = candidate q t := by
  induction shape generalizing n with
  | tip =>
    cases n with
    | zero => simp [candidate] at room
    | succ n =>
      rw [top,route,candidate]
      exact congrArg (fun e ↦ (e,1)) (ok.sample rfl)
  | @fork _ e i l r _ sample _ _ _ _ ihl ihr =>
    have tag := ok.sample (p := e) sample
    obtain ⟨row,left,right⟩ := ok.fork
    cases n with
    | zero =>
      rw [candidate] at room
      split at room <;> simp at room
    | succ n =>
      rw [top,route,row,candidate]
      rw [candidate] at room
      by_cases go : i < span q
      · cases sel : bit q i <;> simp only [go,sel,ite_true,Bool.false_eq_true,ite_false,
          Nat.succ_le_succ_iff] at room ⊢
        · rw [ihl left room]
        rw [ihr right room]
      simp only [ite_eq_right go,tag]

def prepare (m : Memory) (x : Entry) (d : Nat) (atNode : Ref) : Nat → Plan
  | 0 => start x d atNode
  | fuel + 1 =>
    match atNode with
    | .leaf _ => start x d atNode
    | .node id =>
      let row := m.node id
      if row.test < d then
        if bit x.key row.test then
          let down := m.prepare x d row.right fuel
          down.up id row.test row.left down.head
        else
          let down := m.prepare x d row.left fuel
          down.up id row.test down.head row.right
      else start x d atNode

theorem prepare_eq (ok : Models m t) (x : Entry) (d : Nat) (room : (patch x d t).steps ≤ n) :
    m.prepare x d t.top n = patch x d t := by
  induction t generalizing n with
  | tip => cases n <;> rfl
  | fork p i l r ihl ihr =>
    obtain ⟨row,left,right⟩ := ok.fork
    cases n with
    | zero =>
      rw [patch] at room
      split at room
      · split at room <;> simp [Plan.up] at room
      simp [start] at room
    | succ n =>
      rw [top,prepare,row,patch]
      rw [patch] at room
      by_cases go : i < d
      · cases sel : bit x.key i <;> simp only [go,sel,ite_true,Bool.false_eq_true,ite_false,
          Plan.up,Nat.succ_le_succ_iff] at room ⊢
        · rw [ihl left room]
        rw [ihr right room]
      simp only [ite_eq_right go]

end Memory
end BeeKEMVariants.Dynamic.Directory
