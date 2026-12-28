module

public import Proofs.BeeKEMVariants.D1.Paths.Traverse

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage D1Path

variable {M Q n v z j : ℕ} {s : Open.Slice} {w : Version Q M} {f : D1Reset.Header Q M}
  {C : Local} {src : Source (Symbol Q M)} {keys : ℕ → Option Word} {sk : Word}
  {r : Run}

structure Exact (r : Run) (v n : ℕ) : Prop where
  descent : r.down = Nat.log 2 v
  keys : r.keyReads = 1
  path : Sized r.toWork v
  depth : Nat.log 2 v ≤ Nat.clog 2 n

structure Rates where
  fixed : ℕ
  key : ℕ
  down : ℕ
  up : ℕ
  box : ℕ
  share : ℕ
  xor : ℕ
  write : ℕ

def Run.cost (r : Run) (p : Rates) :=
  p.fixed + r.keyReads*p.key + r.down*p.down + r.parentReads*p.up +
    (r.parentReads+r.topReads)*p.box + r.shares*p.share + r.shares*p.xor +
      r.replacements*p.write

def Run.blocks (r : Run) := r.cost ⟨3,1,1,1,1,1,1,1⟩

def Run.records (r : Run) := r.down + (r.down+1) + (r.parentReads+1)

theorem Exact.weighted (ok : Exact r v n) (p : Rates) :
    let d := Nat.log 2 v
    r.cost p = p.fixed + p.key + d*p.down + d*p.up + (d+1)*p.box +
      (d+1)*p.share + (d+1)*p.xor + (d+1)*p.write := by
  obtain ⟨a,b,c,e⟩ := ok.path
  rw [Run.cost,ok.keys,one_mul,ok.descent,a,b,e,c]

theorem Exact.counts (ok : Exact r v n) :
    let d := Nat.log 2 v
    r.down = d ∧ r.parentReads = d ∧ r.topReads = 1 ∧ r.keyReads = 1 ∧
    r.shares = d+1 ∧ r.replacements = d+1 ∧ r.blocks = 8+6*d ∧
    r.blocks ≤ 8+6*Nat.clog 2 n ∧ r.records = 2+3*d ∧ r.records ≤ 2+3*Nat.clog 2 n := by
  obtain ⟨a,b,c,e⟩ := ok.path
  refine ⟨ok.descent,a,b,ok.keys,c,e.trans c,?_⟩
  have le := ok.depth
  rw [Run.blocks,ok.weighted,Run.records,ok.descent,a]
  dsimp only
  omega

structure AtLeaf (f : D1Reset.Header Q M) (w : Version Q M) (v j : ℕ) : Prop where
  root : f.out.root = w.nodes 1
  mark : f.mark = some v
  leaf : v ∈ leaves w.n
  named : w.nodes v = .leaf (Birth.tag Q M j)
  wired : Wired w.n w.nodes

theorem AtLeaf.seek (ok : AtLeaf f w v j) :
    D1Path.seek f.out.root v = ⟨v,.leaf (tag Q M j),ancestors w.nodes v,Nat.log 2 v⟩ := by
  obtain ⟨lo,hi⟩ := leaf_iff.mp ok.leaf
  rw [ok.root,seek_spec ok.wired (by omega) hi,ok.named]

theorem run_spec (C : Local) (z : ℕ) (located : AtLeaf f w v j)
    (aligned : Aligned src w.nodes w.n s) (held : keys j = some sk) :
    ∃ r, run C z src keys f = some r ∧ r.value = Open.receive C z s v sk ∧
      Exact r v w.n := by
  obtain ⟨lo,hi⟩ := leaf_iff.mp located.leaf
  obtain ⟨out,eq,result,count⟩ := walk_eq C z aligned (by omega) hi sk
  refine ⟨⟨out,Nat.log 2 v,1⟩,?_,result,rfl,rfl,count,?_⟩
  · rw [run,located.mark,Option.bind_some,descend,located.seek]
    simp [show tag Q M j = Sum.inl j from rfl,held,eq]
  simpa only [Heap.length] using depth hi

theorem run_missing (C : Local) (z : ℕ) (src : Source (Symbol Q M))
    (located : AtLeaf f w v j) (miss : keys j = none) : run C z src keys f = none := by
  rw [run,located.mark,Option.bind_some,descend,located.seek]
  simp [show tag Q M j = Sum.inl j from rfl,miss]

theorem no_member (C : Local) (z : ℕ) (src : Source (Symbol Q M)) (keys : ℕ → Option Word)
    (off : f.mark = none) : run C z src keys f = none := by simp [run,off]

end BeeKEMVariants.Dynamic.D1Traverse
