module

public import Proofs.BeeKEM.PPT.Frontier.LitFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

variable {P : Suite} {m q h n : Nat}

def blank (m q : Nat) : Profile m q := ⟨fun _ ↦ false,fun _ ↦ 0⟩

def pool (x : Draw P m q h) : Index m q h → P.PK :=
  fun a ↦ table x ((code m q h).symm a)

private theorem rebuilt (j : Wide.Slot q) (x : Draw P m q h) (vs : Fin h → Version P) :
    Levels.rebuild (blank m q) j x (pool x) vs = table x := by
  funext a
  rcases a with u | ⟨s,l⟩ | ⟨s,l⟩
  · rfl
  · change pool x (code m q h (spare s l)) = table x (spare s l)
    rw [pool,Equiv.symm_apply_apply]
  · simp [Levels.rebuild,Levels.fromSlot,blank,Profile.mark]

private theorem rendered (hh : 0 < h) (fill : P.SK) (j : Wide.Slot q)
    (x : Draw P m q h) (vs : Fin h → Version P) :
    Levels.render (blank m q) hh fill j (pool x) x vs =
      Levels.stage (blank m q) hh fill x 0 := by
  simp only [Levels.render,rebuilt,Levels.stage]
  apply congrArg (Levels.machine (blank m q) hh (table x) x)
  funext s l
  simp [blank,Levels.rest]

private theorem blended (g : MapKey P n) (j : Wide.Slot q) (x : Draw P m q h)
    (a : Plain.Grid n q h) (d : Fin h → Bits n) :
    Levels.blend g (blank m q) x a j (Derived.tags x j) d = Select.raw g x := by
  funext s l
  by_cases eq : s = j
  · subst s
    simp [Levels.blend,blank,Select.raw]
  · simp [Levels.blend,Function.update_of_ne eq,Levels.matrix,blank]

theorem stage (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (i j : Wide.Slot q) (b : Bool)
    (w : Plain.Reserve P n m q h) (vs : Fin h → Version P) (d : Fin h → Bits n) :
    let x := w.1.1.1
    Online.record hh g fill k pad i j b (pool x) w (Derived.tags x j)
      (A (Derived.tags x)) vs d (blank m q) =
    (Levels.firstTree (blank m q) hh g fill k A pad x).eval
      (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend w.1.1.2 pad)) := by
  simp only [Online.record,rebuilt,rendered,blended,Levels.firstTree]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
