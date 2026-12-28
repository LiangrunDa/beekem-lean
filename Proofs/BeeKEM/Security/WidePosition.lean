module

public import Proofs.BeeKEM.Security.WideRates

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {U T : Type}

theorem fill_eq {t : Public.Program U P n T} {ok : Public.Root U P → Prop}
    {f g : Public.Root U P → Bits n} (valid : t.All ok)
    (eq : ∀ p, ok p → f p = g p) : t.fill f = t.fill g := by
  induction t with
  | stop => rfl
  | ask p _ _ ih | reveal p _ ih =>
    rw [Public.Program.fill, Public.Program.fill, eq _ valid.1]
    exact congrArg _ (funext fun z ↦ ih z (valid.2 z))

def outputs (roots : Slot q → Bits n) (p : Public.Root (User m) P) : Bits n :=
  roots (Repeated.slot q p.op)

variable (k : Nat) (A : Player P n m) (I : Public.Inputs (User m) P)
    (i : Slot q) (t : Position.Prefix (Bits n) (q+1)) (pad z : Bits n)
    (roots : Slot q → Bits n)

theorem score_position (range : (I.tree A k).All (fun p ↦ p.op ≤ q+1))
    (once : ((I.tree A k).fill (outputs roots)).Once (fun _ ↦ True)) :
    score k A I i t pad z roots = true ↔ Public.accept k z
      (((I.tree A k).fill (outputs roots)).continuation i.val (Position.extend t pad)) := by
  let masked := fun p : Public.Root (User m) P ↦
    if Repeated.slot q p.op = i then pad else roots (Repeated.slot q p.op)
  have same : (I.tree A k).fill (Public.omitRoot i.val pad masked) =
      (I.tree A k).fill (Public.omitRoot i.val pad (outputs roots)) := by
    refine fill_eq range fun p hp ↦ ?_
    simp [masked, Public.omitRoot, outputs, Fin.ext_iff, Repeated.slot_val hp]
    exact fun h ne ↦ absurd h ne
  rw [score, judge_iff]
  change (∃ tr, I.select k i.val (Position.extend t pad) pad z (fun p _ ↦ masked p) A =
    some tr ∧ Game.Accept k true tr) ↔ _
  rw [I.select_eq k i.val _ pad z masked, same, Public.Program.fill_mask,
    once.mask_continuation]
  cases ((I.tree A k).fill (outputs roots)).continuation i.val (Position.extend t pad) <;>
    simp [Public.accept]

theorem observe_position (range : (I.tree A k).All (fun p ↦ p.op ≤ q+1))
    (once : ((I.tree A k).fill (outputs roots)).Once (fun _ ↦ True)) (b : Bool) :
    score k A I i t pad (if b then roots i else z) roots = true ↔
      Position.observe (Game.Accept k true) b z
        (((I.tree A k).fill (outputs roots)).probe i.val (Position.extend t z)) := by
  let d := (I.tree A k).fill (outputs roots)
  have same : d.probe i.val (Position.extend t z) = d.probe i.val (Position.extend t pad) :=
    ReadTree.probe_prefix _ fun j hj ↦ by simp [Position.extend, hj.trans i.isLt]
  rw [score_position _ _ _ _ _ _ _ _ range once]
  change Public.accept k _ (d.continuation i.val _) ↔ Position.observe _ b z (d.probe _ _)
  rw [same]
  cases hit : d.probe i.val (Position.extend t pad) with
  | none => simp [Public.accept, ReadTree.continuation, hit, Position.observe]
  | some p =>
    have val : ((I.tree A k).fill (outputs roots)).value i.val (Position.extend t pad) =
        some p.1 := by change d.value _ _ = _; rw [ReadTree.value, hit]; rfl
    rw [Public.Program.locate_value] at val
    obtain ⟨r, loc, eq⟩ := Option.map_eq_some_iff.mp val
    obtain ⟨pos, bound⟩ := Public.Program.locate_spec _ range loc
    have idx : Repeated.slot q r.op = i := Fin.ext ((Repeated.slot_val bound).trans pos)
    have key : roots i = p.1 := by rw [← idx]; exact eq
    simp [Public.accept, ReadTree.continuation, hit, Position.observe, key]

end Proofs.BeeKEM.Security.Live.Wide
