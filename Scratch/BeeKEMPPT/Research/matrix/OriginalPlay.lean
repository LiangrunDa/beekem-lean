import Scratch.BeeKEMPPT.Research.matrix.OriginalProbe
import Scratch.BeeKEMPPT.Research.matrix.OriginalDraw

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide MeasureTheory SingleChallenge Batch.Path
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ}
    (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)

abbrev world (u : Toss S z m q h) := sample S z m q h u
abbrev board (m q : ℕ) := generate m q h hh (S.K z) (S.e z)
abbrev inputs (u : Toss S z m q h) := (board S z hh m q).publicInputs (world S z u)
abbrev actor (u : Toss S z m q h) := A (Wide.Derived.tags (world S z u))

def output (u : Toss S z m q h) (p : Live.Public.Root (User m) (P z)) : Bits (bits z) :=
  Wide.Derived.transform (S.enc z) (S.decode z) (world S z u) p.op
    ((board S z hh m q).rootOutput (world S z u) p)

def localRead (I : Live.Public.Inputs (User m) (P z)) (tag : Wide.Slot q → (P z).SK)
    (p : Live.Public.Root (User m) (P z)) : Bits (bits z) :=
  let j := Repeated.slot q p.op
  if j = i then S.pad z
  else S.enc z ((P z).share (I.patch p.author p.op p.tree).top (tag j))

def other (u : Toss S z m q h) :=
  localRead S z i (inputs S z hh u) (fun j ↦ (pair S z (u.2 j).1.1).2)

theorem other_eq (u : Toss S z m q h) (p : Live.Public.Root (User m) (P z))
    (away : Repeated.slot q p.op ≠ i) :
    other S z hh i u p = output S z hh u p := by
  have corr : (S.K z).sk (Wide.Derived.tags (world S z u) (Repeated.slot q p.op)) =
      (pair S z (u.2 (Repeated.slot q p.op)).1.1).2 := S.pointwise z _
  simp only [other, localRead, away, ↓reduceIte, output, Data.rootOutput, board, generate,
    Wide.Derived.transform, S.parse z _, inputs, Data.publicInputs, Tree.plan_top]
  rw [← corr]
  exact congrArg (S.enc z) ((S.K z).symmetry _ _)

def fresh (u : Toss S z m q h) (d : ℕ) : (P z).PK × (P z).SK :=
  if hd : d < h then pair S z (u.1 (Wide.focus i ⟨d, hd⟩))
  else pair S z (u.2 i).1.2

theorem fresh_key (u : Toss S z m q h) (d : ℕ) :
    (fresh S z i u d).1 = (Wide.tape hh (world S z u) i).key d := by
  by_cases hd : d < h <;> simp only [fresh, Wide.tape, hd, ↓reduceDIte] <;> rfl

theorem fresh_pair (u : Toss S z m q h) (d : ℕ) :
    (S.K z).sk (fresh S z i u d).1 = (fresh S z i u d).2 := by
  unfold fresh
  split <;> exact S.pointwise z _

def real (u : Toss S z m q h) (p : Live.Public.Root (User m) (P z)) : Bits (bits z) :=
  S.enc z ((P z).share (Wide.Derived.tags (world S z u) i) (fresh S z i u p.tree.depth).2)

theorem real_eq (u : Toss S z m q h) (p : Live.Public.Root (User m) (P z))
    (atSlot : Repeated.slot q p.op = i) :
    real S z i u p = output S z hh u p := by
  rw [real, ← fresh_pair, fresh_key S z hh]
  simp only [output, board, Data.rootOutput, generate, Wide.Derived.transform, S.parse z _, atSlot]

def hit (w : Trial S z m q h) : Option (Live.Public.Root (User m) (P z)) :=
  ((inputs S z hh w.1).tree (actor S z A w.1) k).locate i.val
    (fun p _ ↦ other S z hh i w.1 p) (Position.extend w.2 (S.pad z))

def challenge (w : Trial S z m q h) : Bits (bits z) :=
  ((hit S z hh A k i w).map (real S z i w.1)).getD (S.pad z)

def result (w : Trial S z m q h) (y : Bits (bits z)) : Bool :=
  read (inputs S z hh w.1) (actor S z A w.1) k i w.2 (S.pad z) (other S z hh i w.1) y

def score (w : Trial S z m q h) (y : Bits (bits z)) : ℝ :=
  if result S z hh A k i w y then 1 else 0

def gain (w : Trial S z m q h) : ℝ :=
  contrast (challenge S z hh A k i w) (score S z hh A k i w)

abbrev event (b : Bool) :=
  Position.single ((board S z hh m q).derivedView
    (Wide.Derived.transform (S.enc z) (S.decode z)) (fun x ↦ A (Wide.Derived.tags x)) k)
    (Game.Accept k true) (q+1) i.val b

theorem candidate_hit (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (w : Trial S z m q h) :
    candidate (inputs S z hh w.1) (actor S z A w.1) k i w.2 (S.pad z)
      (output S z hh w.1) = challenge S z hh A k i w := by
  exact candidate_eq _ _ _ _ _ _ _ _ _ (queries _) (other_eq S z hh i w.1) (real_eq S z hh i w.1)

theorem result_iff (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (w : Trial S z m q h) (u : Bits (bits z)) (b : Bool) :
    result S z hh A k i w (if b then challenge S z hh A k i w else u) = true ↔
    ((world S z w.1, w.2),u) ∈ event S z hh A k i b := by
  rw [← candidate_hit S z hh A k i queries]
  exact observed _ _ _ _ _ _ _ _ (queries _) (other_eq S z hh i w.1) u b

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
