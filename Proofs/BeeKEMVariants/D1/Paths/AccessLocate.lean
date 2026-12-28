module

public import Proofs.BeeKEMVariants.D1.Paths.AccessMeter

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
open D1Traverse
variable {cell : Entry Q M} {β : Type} {w : Wallet Q β}
  {C : Local} {encode : β → Word} {src : Source (Symbol Q M)}

structure Located (cell : Entry Q M) (v j : ℕ) : Prop where
  row : cell.live
  mark : cell.frame.mark = some v
  leaf : (D1Path.seek cell.frame.out.root v).here = .leaf (.inl j)
  down : (D1Path.seek cell.frame.out.root v).down = Nat.log 2 v

theorem located {hdr : D1Reset.Header Q M} {ver : Version Q M} {f : Fin Q → Bool}
    (live : cell.live) (origin : AtLeaf hdr ver v j)
    (same : Address.Same f e hdr cell.frame) : Located cell v (e j).val := by
  have path := Address.seek_rename (Address.symbol (M := M) f e) hdr.out.root v
  rw [origin.seek] at path
  refine ⟨live,same.mark.trans origin.mark,?_,?_⟩
  · rw [same.root,path]
    rfl
  rw [same.root,path]

theorem Located.expired (ok : Located cell v j)
    (miss : w.read k encode j = none) (C : Local) (z : ℕ) (src : Source (Symbol Q M)) :
    measure w k encode C z src cell =
      some (.expired (Nat.log 2 v) (w.scan k j).2) := by
  have none : (w.scan k j).1 = Option.none := by
    rw [Wallet.read] at miss
    exact Option.map_eq_none_iff.mp miss
  rw [measure,ite_eq_left ok.row,ok.mark]
  dsimp only
  rw [ok.leaf]
  dsimp only
  rw [none,ok.down]

theorem Located.success (ok : Located cell v j) {y : Run}
    (hit : D1Traverse.run C z src (w.read k encode) cell.frame = some y) :
    measure w k encode C z src cell = some (.opened y 3) := by
  rw [D1Traverse.run,ok.mark,Option.bind_some,descend] at hit
  dsimp only at hit
  rw [ok.leaf] at hit
  rw [measure,ite_eq_left ok.row,ok.mark]
  dsimp only
  rw [ok.leaf]
  dsimp only
  dsimp only [Sum.elim_inl,Wallet.read] at hit
  cases found : (w.scan k j).1 with
  | none =>
    rw [found] at hit
    contradiction
  | some sk =>
    rw [found] at hit
    rw [three_reads w k j (by simp only [found,ne_eq,reduceCtorEq,not_false_eq_true])]
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at hit
    cases opened : walk C z src v ((sk.map encode).getD [])
        (D1Path.seek cell.frame.out.root v).stack with
    | none =>
      rw [opened] at hit
      contradiction
    | some u =>
      rw [opened] at hit
      simp only [Option.bind_some,Option.some.injEq] at hit
      simp only [← hit,opened,Option.map_some]

end BeeKEMVariants.Dynamic.D1Access
