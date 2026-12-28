module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineRender

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Slot q) (b : Bool) (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (B : Player P n m) (vs : Fin h → Version P) (d : Fin h → Bits n)

def record (M : Profile m q) : Transcript (User m) :=
  let x := w.1.1.1
  (tree M hh fill k pad (rebuild M j x pool vs) (book M.leaves x)
    (render M hh fill j pool x vs) B (blend g M x w.2 j aux d)).eval
      (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend w.1.1.2 pad))

theorem observe_record (M : Profile m q) (test : Transcript (User m) → Bool) :
    observe M test hh g fill k pad i j b pool w aux B vs d =
      test (record hh g fill k pad i j b pool w aux B vs d M) := rfl

theorem record_run (M : Profile m q) :
    let D := driver hh g fill pad j pool w aux vs d M
    record hh g fill k pad i j b pool w aux B vs d M =
      D.run k (FlexEnd.At.cut i b) (Position.extend w.1.1.2 pad) (none,∅)
        (B (.inl (.ready D.input.initial))) := by
  let D := driver hh g fill pad j pool w aux vs d M
  exact (D.run_value k (FlexEnd.At.cut i b) (Position.extend w.1.1.2 pad) (none,∅)
    (B (.inl (.ready D.input.initial))) 0 id).symm

def trial (c : Code F h) : Transcript (User m) :=
  record hh g fill k pad i j b pool w aux B vs d c.profile

theorem causal (F : Mask m q) :
    Causal (F := F) (trial hh g fill k pad i j b pool w aux B vs d) := by
  intro a c e same
  have sync := compare hh g fill pad j pool w aux vs d same (c.leaves.trans e.leaves.symm)
  rw [trial,trial,record_run,record_run]
  rw [← sync.initial]
  exact sync.through k _ _ (Nat.succ_pos _) _

def select (F : Mask m q) : Code F h :=
  solve hh (trial hh g fill k pad i j b pool w aux B vs d)

theorem select_iff (c : Code F h) :
    pick F hh (record hh g fill k pad i j b pool w aux B vs d c.profile) = c ↔
      c = select hh g fill k pad i j b pool w aux B vs d F :=
  (causal hh g fill k pad i j b pool w aux B vs d F).fixed_iff hh c

theorem sum_trials (F : Mask m q) {α : Type} [AddCommMonoid α]
    (f : Code F h → Transcript (User m) → α) :
    let R := trial (F := F) hh g fill k pad i j b pool w aux B vs d
    let s := select hh g fill k pad i j b pool w aux B vs d F
    (∑ c : Code F h, if pick F hh (R c) = c then f c (R c) else 0) = f s (R s) :=
  (causal hh g fill k pad i j b pool w aux B vs d F).sum hh
    (fun c ↦ f c (trial hh g fill k pad i j b pool w aux B vs d c))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
