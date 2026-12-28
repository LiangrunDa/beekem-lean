import Proofs.BeeKEM.PPT.Frontier.TallyEndpoints
import Proofs.BeeKEM.Security.LivePublicReplay
import Proofs.BeeKEM.Security.WidePosition

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide MeasureTheory SingleChallenge Batch.Path

section
variable {P : Suite} {n m q : ℕ}
    (I : Live.Public.Inputs (User m) P) (A : Wide.Player P n m)
    (k : ℕ) (i : Wide.Slot q) (t : Position.Prefix (Bits n) (q+1)) (pad : Bits n)
    (out other : Live.Public.Root (User m) P → Bits n)

def candidate : Bits n :=
  (((I.tree A k).fill out).value i.val (Position.extend t pad)).getD pad

def read (z : Bits n) : Bool :=
  Wide.judge k (I.select k i.val (Position.extend t pad) pad z (fun p _ ↦ other p) A)

theorem observed (queries : Game.QueryBound A (q+1))
    (away : ∀ p, Repeated.slot q p.op ≠ i → other p = out p)
    (u : Bits n) (b : Bool) :
    read I A k i t pad other (if b then candidate I A k i t pad out else u) = true ↔
    Position.observe (Game.Accept k true) b u
      (((I.tree A k).fill out).probe i.val (Position.extend t u)) := by
  have eq : (I.tree A k).fill (Public.omitRoot i.val pad other) =
      (I.tree A k).fill (Public.omitRoot i.val pad out) := by
    refine Wide.fill_eq (I.tree_all k queries) fun p hp ↦ ?_
    unfold Public.omitRoot
    split
    · rfl
    · rename_i ne
      exact away p (fun same ↦ ne ((Repeated.slot_val hp).symm.trans (congrArg Fin.val same)))
  let d := (I.tree A k).fill out
  have same : d.probe i.val (Position.extend t u) = d.probe i.val (Position.extend t pad) :=
    ReadTree.probe_prefix _ fun j hj ↦ by simp [Position.extend, hj.trans i.isLt]
  rw [read, Wide.judge_iff, I.select_eq k i.val _ pad _ other, eq, Public.Program.fill_mask,
    (I.tree_once A k out).mask_continuation, same]
  unfold candidate
  cases hit : d.probe i.val (Position.extend t pad) with
  | none =>
    dsimp only [d] at hit
    simp [ReadTree.continuation, Position.observe, hit]
  | some p =>
    dsimp only [d] at hit
    simp [ReadTree.continuation, Position.observe, hit, ReadTree.value]

theorem locate_other {T : Type} {B : Public.Program (User m) P n T}
    (valid : B.All (fun p ↦ Repeated.slot q p.op = i ↔ p.op - 1 = i.val))
    (away : ∀ p, Repeated.slot q p.op ≠ i → other p = out p) :
    B.locate i.val (fun p _ ↦ out p) (Position.extend t pad) =
    B.locate i.val (fun p _ ↦ other p) (Position.extend t pad) := by
  induction B with
  | stop => rfl
  | reveal p _ ih | ask p _ _ ih =>
    simp only [Public.Program.locate]
    by_cases eq : p.op - 1 = i.val
    · simp [eq]
    · rw [dite_eq_right eq, dite_eq_right eq, away _ (fun h ↦ eq (valid.1.mp h))]
      exact ih _ (valid.2 _)

theorem candidate_eq (target : Public.Root (User m) P → Bits n)
    (queries : Game.QueryBound A (q+1))
    (away : ∀ p, Repeated.slot q p.op ≠ i → other p = out p)
    (atSlot : ∀ p, Repeated.slot q p.op = i → target p = out p) :
    candidate I A k i t pad out =
      (((I.tree A k).locate i.val (fun p _ ↦ other p) (Position.extend t pad)).map target).getD pad := by
  have good := I.tree_slot k queries i
  rw [candidate, Public.Program.locate_value, locate_other i t pad out other good away]
  cases hit : (I.tree A k).locate i.val (fun p _ ↦ other p) (Position.extend t pad) with
  | none => rfl
  | some p =>
    obtain ⟨eq, spec⟩ := Public.Program.locate_spec _ good hit
    simp only [Option.map_some, Option.getD_some, atSlot p (spec.mpr eq)]

end

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n q : ℕ}
    (D : Data U Ω P n) (f : Transform Ω n)
    (A : Ω → Game.Player U (Controller.Reply n (Reply U P))) (k : ℕ)
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem sliced (queries : ∀ x, Game.QueryBound (A x) (q+1)) :
    diff (fun b ↦ (law μ (uniform n)).real (D.derivedEvent f A k b)) =
    ∑ i : Wide.Slot q, diff (fun b ↦ (Position.finiteLaw μ (uniform n) (q+1)).real
      (Position.single (D.derivedView f A k) (Game.Accept k true) (q+1) i.val b)) := by
  have once : ∀ x, (D.derivedView f A k x).Once (fun _ ↦ True) :=
    fun x ↦ (D.publicInputs x).tree_once (A x) k _
  simp only [diff, D.derived_first, measureReal_def, D.derived_last f A k μ queries]
  refine (Position.sum (Game.Accept k true) once (law μ (uniform n)) (q+1)).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg₂ (· - ·) (Position.single_eq _ _ _ _ i.isLt.le true)
    (Position.single_eq _ _ _ _ i.isLt.le false)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
