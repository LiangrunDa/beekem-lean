module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryTrace

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

open Tree

structure Heap where
  top : Option Ref
  used : Nat
  mem : Memory

namespace Heap

def empty (m : Memory) : Heap := ⟨none,0,m⟩

structure Layout (s : Index) (h : Heap) : Prop where
  root : h.top = s.root.map Tree.top
  size : h.used = s.used
  packed : ∀ t, s.root = some t → h.mem.Models t ∧ t.Clean

variable {s : Index} {h : Heap} {t : Tree} {d : Nat} {x : Entry} {m : Memory}

theorem initial (m : Memory) : Layout Index.empty (empty m) :=
  ⟨rfl,rfl,fun _ eq ↦ by contradiction⟩

theorem bound (valid : s.Valid) (root : s.root = some t) (e : Entry) (mem : t.Has e) :
    e.id < s.used := by
  apply valid.bound (q := e.key)
  rw [Index.lookup,Index.read,root]
  exact (find_iff (valid.shape _ root) ..).mpr mem

def read (h : Heap) (q : Bits) : Option Nat × Nat :=
  match h.top with
  | none => (none,1)
  | some r =>
    let e := h.mem.route q r (span q+1)
    let cmp := compareBits q e.1.key
    (if cmp.1 = span q then some e.1.id else none,e.2+cmp.2+1)

theorem navigated (ok : Layout s h) (valid : s.Valid) (root : s.root = some t) (q : Bits) :
    h.mem.route q t.top (span q+1) = candidate q t :=
  Memory.route_eq (valid.shape _ root) (ok.packed _ root).1 q
    (candidate_cost (valid.shape _ root) (Nat.zero_le _))

theorem read_eq (ok : Layout s h) (valid : s.Valid) (q : Bits) :
    h.read q = s.read q := by
  rw [read,ok.root,Index.read]
  cases root : s.root with
  | none => rfl
  | some t =>
    simp only [Option.map_some,navigated ok valid root]
    rfl

structure Command where
  top : Option Ref
  slot : Nat
  fresh : Bool
  lines : List Line
  steps : Nat

def command (h : Heap) (q : Bits) : Command :=
  match h.top with
  | none => ⟨some (.leaf h.used),h.used,true,[],2⟩
  | some root =>
    let e := h.mem.route q root (span q+1)
    let cmp := compareBits q e.1.key
    if cmp.1 = span q then ⟨h.top,e.1.id,false,[],e.2+cmp.2+1⟩
    else
      let a := h.mem.prepare ⟨q,h.used⟩ cmp.1 root (cmp.1+1)
      ⟨some a.head,h.used,true,a.ops,e.2+cmp.2+a.steps+2⟩

def commit (h : Heap) (q : Bits) (a : Command) : Heap :=
  if a.fresh then
    ⟨a.top,h.used+1,⟨Function.update h.mem.key h.used q, writes h.mem.node a.lines⟩⟩
  else h

def inserted (m : Memory) (x : Entry) (d : Nat) (t : Tree) : Memory :=
  ⟨Function.update m.key x.id x.key,writes m.node (patch x d t).ops⟩

theorem inserted_ok (mOk : m.Models t) (proper : t.Clean) (shape : Good 0 t)
    (before : ∀ e, t.Has e → e.id < x.id) (d : Nat) :
    (inserted m x d t).Models (place x d t).1 ∧ (place x d t).1.Clean := by
  have path := place_graft x d t
  have fresh : x.id ∉ t.nodes.map Prod.fst := by
    intro hit
    obtain ⟨e,mem,eq⟩ := shape.branch hit
    exact (before e mem).ne eq
  have clean := path.clean proper fresh
  refine ⟨⟨?_, (patch_spec x d t).1.rows.sound clean mOk.nodes⟩,clean⟩
  intro e mem
  rcases (path.mem e).mp mem with rfl | prior
  · exact Function.update_self ..
  exact (Function.update_of_ne (before e prior).ne _ _).trans (mOk.keys _ prior)

structure Executed (h : Heap) (q : Bits) (a : Command) (reply : Index.Reply) : Prop where
  layout : Layout reply.state (h.commit q a)
  slot : a.slot = reply.slot
  fresh : a.fresh = reply.fresh
  steps : a.steps = reply.frames
  writes : a.lines.length ≤ 2
  stable : ∀ i < h.used, (h.commit q a).mem.key i = h.mem.key i

theorem commit_old (h : Heap) (q : Bits) (a : Command) :
    ∀ i < h.used, (h.commit q a).mem.key i = h.mem.key i := by
  intro i hi
  rw [commit]
  split
  · exact Function.update_of_ne hi.ne _ _
  rfl

theorem execute (ok : Layout s h) (valid : s.Valid) (q : Bits) :
    Executed h q (command h q) (s.intern q) := by
  simp only [command,ok.root,ok.size,Index.intern]
  cases root : s.root with
  | none =>
    refine ⟨⟨rfl,congrArg (·+1) ok.size,?_⟩,rfl,rfl,rfl,Nat.zero_le _,commit_old h q _⟩
    intro t eq
    have ht : t = .tip ⟨q,s.used⟩ := (Option.some.inj eq).symm
    subst t
    refine ⟨⟨?_,fun _ bad ↦ by contradiction⟩,List.nodup_nil⟩
    intro y mem
    have same : y = ⟨q,s.used⟩ := mem
    subst y
    change Function.update h.mem.key h.used q s.used = q
    rw [ok.size,Function.update_self]
  | some t =>
    simp only [Option.map_some,navigated ok valid root]
    split
    · exact ⟨ok,rfl,rfl,rfl,Nat.zero_le _,commit_old h q _⟩
    · let d := (compareBits q (candidate q t).1.key).1
      let x : Entry := ⟨q,s.used⟩
      have good := valid.shape _ root
      obtain ⟨ready,proper⟩ := ok.packed _ root
      obtain ⟨small,cost⟩ := patch_charges good x (Nat.zero_le d)
      have route := Memory.prepare_eq ready x d cost
      have corr := inserted_ok ready proper good (x := x) (bound valid root) d
      have agree := patch_spec x d t
      dsimp only [x,d] at route
      rw [route]
      refine ⟨⟨congrArg some agree.1.head,congrArg (·+1) ok.size,?_⟩,
        rfl,rfl,?_,small,commit_old h q _⟩
      · intro v eq
        have same : v = (place x d t).1 := (Option.some.inj eq).symm
        subst v
        simp only [commit,ite_true,ok.size]
        exact corr
      · dsimp only [x,d] at agree
        simp only [agree.2]

end Heap
end BeeKEMVariants.Dynamic.Directory
