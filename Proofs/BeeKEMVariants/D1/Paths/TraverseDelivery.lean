module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseRaw

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {p : Frontier.Inputs S W m t r}
  {d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z))}
  {w : Stage.Public Q M (P z).PK (Bits (bits z))}
  {mem : i ∈ w.idx.state.hist.seen} {f : D1Reset.Frame Q M}
  {src : Source (Symbol Q M)} {wallet : ℕ → Option Word}

def SliceAt (W : Wire P) (z : ℕ) (w : Stage.Public Q M (P z).PK (Bits (bits z))) (i : ℕ) :=
  Recover.slice W z M (Recover.latestPacket w.messages (w.idx.state.hist.dag.atEvent i))

def WalletAt (S : Setup P bits) (z : ℕ)
    (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z)))
    (w : Stage.Public Q M (P z).PK (Bits (bits z))) (x : Fin M) (R : Retention) (j : ℕ) :=
  (Recover.encodeHeld (message S z) (D1Correct.hold d w x R)).lookup j

theorem locate (result : D1Correct.Result p z d w i mem x j b q v)
    (ok : D1Reset.Coherent x l w.idx.state.hist (w.idx.state.hist.dag.atEvent i)
      (w.idx.book i) f) :
    AtLeaf f.header (w.idx.book i) v j := by
  refine ⟨ok.output.root,?_,result.path.leaf,result.path.name,ok.fit.wired⟩
  rw [D1Reset.Frame.header]
  exact ok.station.trans ((D1Path.loc_spec ok.fit).mpr
    ⟨result.path.leaf,j,result.key,result.path.name⟩)

theorem open_result (result : D1Correct.Result p z d w i mem x j b q v)
    (atLeaf : AtLeaf f.header (w.idx.book i) v j)
    (align : Aligned src (w.idx.book i).nodes (w.idx.book i).n (SliceAt W z w i))
    (held : wallet j = some (message S z (d (member M b)).1.pair.2)) :
    ∃ out, run p.program z src wallet f.header = some out ∧
      out.word = List.ofFn (d (session M q)).1.word ∧ Exact out v (w.idx.book i).n := by
  obtain ⟨out,h,got,ok⟩ := run_spec p.program z atLeaf align held
  exact ⟨out,h,congrArg Prod.fst (got.trans result.path.decode),ok⟩

theorem recover_eq (result : D1Correct.Result p z d w i mem x j b q v)
    (row : (w.idx.state.hist.event i).row.isSome)
    (atLeaf : AtLeaf f.header (w.idx.book i) v j)
    (align : Aligned src (w.idx.book i).nodes (w.idx.book i).n (SliceAt W z w i))
    (R : Retention) (resident : wallet j = WalletAt S z d w x R j) :
    (run p.program z src wallet f.header).map Run.value =
      D1Correct.recover p z d w i mem x R := by
  have key := resident.trans (D1Correct.hold_lookup (S := S) (d := d) result.path.source x R)
  rw [result.path.recover mem row result.key R]
  split
  · rename_i keep
    rw [ite_eq_left keep] at key
    obtain ⟨out,got,word,cost⟩ := open_result result atLeaf align key
    rw [got,Option.map_some,Run.value,word,cost.path.2.2.1]
  rename_i gone
  rw [ite_eq_right gone] at key
  rw [run_missing p.program z src atLeaf key]
  rfl

theorem window (result : D1Correct.Result p z d w i mem x j b q v)
    (atLeaf : AtLeaf f.header (w.idx.book i) v j)
    (align : Aligned src (w.idx.book i).nodes (w.idx.book i).n (SliceAt W z w i))
    (resident : wallet j = WalletAt S z d w x (.last k) j) :
    let out := run p.program z src wallet f.header
    (D1Recovery.age w.idx.state.hist i x < k →
      ∃ u, out = some u ∧ u.word = List.ofFn (d (session M q)).1.word ∧
        Exact u v (w.idx.book i).n) ∧
    (k ≤ D1Recovery.age w.idx.state.hist i x → out = none) := by
  have key := resident.trans
    (D1Correct.hold_lookup (S := S) (d := d) result.path.source x (.last k))
  simp only [D1Correct.last_keeps mem result.key] at key
  constructor
  · intro young
    exact open_result result atLeaf align (key.trans (ite_eq_left young))
  intro expired
  exact run_missing p.program z src atLeaf (key.trans (ite_eq_right expired.not_gt))

theorem actual_eq (result : D1Correct.Result p z d w i mem x j b q v)
    (row : (w.idx.state.hist.event i).row.isSome)
    (atLeaf : AtLeaf f.header (w.idx.book i) v j)
    (align : Aligned src (w.idx.book i).nodes (w.idx.book i).n (SliceAt W z w i))
    (resident : wallet j = WalletAt S z d w x (.last k) j) :
    (if i ∈ w.idx.state.hist.inbox x then
       (run p.program z src wallet f.header).map Run.value else none) =
      Recover.actual p z k d w i x := by
  rw [recover_eq result row atLeaf align _ resident,← result.inbox]
  rfl

end BeeKEMVariants.Dynamic.D1Traverse
