import Scratch.BeeKEMPPT.Research.matrix.OriginalScreen

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide

variable {P : Suite} {m q b : ℕ}
    (I : Public.Inputs (User m) P) (A : Wide.Player P b m)
    (k : ℕ) (i : Wide.Slot q) (t : ℕ → Bits b) (pad y : Bits b)
    (out other : Public.Root (User m) P → Bits b)

theorem select_cut (queries : Game.QueryBound A (q+1))
    (away : ∀ p, Repeated.slot q p.op ≠ i → other p = out p) :
    Wide.judge k (I.select k i.val t pad y (fun p _ ↦ other p) A) = true ↔
    let d := (I.tree A k).fill out
    let u := Function.update t i.val y
    (d.probe i.val u).isSome = true ∧
      Screen.Accept k i.val (d.eval (ReadTree.cut (i.val+1) u)) := by
  have eq : (I.tree A k).fill (Public.omitRoot i.val pad other) =
      (I.tree A k).fill (Public.omitRoot i.val pad out) := by
    refine Wide.fill_eq (I.tree_all k queries) fun p hp ↦ ?_
    unfold Public.omitRoot
    split
    · rfl
    · rename_i ne
      exact away p (fun same ↦ ne ((Repeated.slot_val hp).symm.trans (congrArg Fin.val same)))
  rw [Wide.judge_iff, I.select_eq k i.val _ pad _ other, eq, Public.Program.fill_mask,
    (I.tree_once A k out).mask_continuation, ReadTree.continuation]
  let u := Function.update t i.val y
  have same : ((I.tree A k).fill out).probe i.val t =
      ((I.tree A k).fill out).probe i.val u :=
    ReadTree.probe_prefix _ (fun j hj ↦ (Function.update_of_ne hj.ne _ _).symm)
  rw [same]
  have spec := (I.tree_once A k out).probe_spec i.val u
  change _ ↔ (((I.tree A k).fill out).probe i.val u).isSome = true ∧ Screen.Accept k i.val (((I.tree A k).fill out).eval (ReadTree.cut (i.val+1) u))
  cases hit : ((I.tree A k).fill out).probe i.val u with
  | none => simp
  | some pair =>
    obtain ⟨v, f⟩ := pair
    obtain ⟨x,c,seen⟩ := I.tree_probe k A out _ hit
    rw [hit] at spec
    have ev : ((I.tree A k).fill out).eval (ReadTree.cut (i.val+1) u) = f y :=
      spec.2.trans (congrArg f (Function.update_self _ _ _))
    have mark : Screen.Marked i.val (f y) := ⟨⟨x,c,(seen y).1⟩, ⟨x,(seen y).2⟩⟩
    simp [Screen.Accept, ev, mark]

theorem guarded_cut (queries : Game.QueryBound A (q+1))
    (away : ∀ p, Repeated.slot q p.op ≠ i → other p = out p)
    (ls : Screen.Lists I) (known : P.PK → Bool)
    (retain : ∀ pol, Screen.Accept k i.val (((I.tree A k).fill out).eval pol) →
      Screen.Accept k i.val (((I.tree (Screen.player known A) k).fill out).eval pol)) :
    Wide.judge k (I.select k i.val t pad y (fun p _ ↦ other p) A) =
    Wide.judge k (I.guarded k i.val t pad y (fun p _ ↦ other p) (fun _ ↦ true)
      (fun _ ↦ known) A) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro yes
    obtain ⟨hit, good⟩ := (select_cut I A k i t pad y out other queries away).mp yes
    have final := retain _ good
    have keep : keepsProbe i.val (Function.update t i.val y) out
        (I.tree A k) (I.tree (Screen.player known A) k) :=
      keeps_script i.val _ out I k known (none,∅) 0 id (fun _ ↦ rfl) _
    have chosen := (select_cut I (Screen.player known A) k i t pad y out other
      (Screen.queries known queries) away).mpr ⟨keep final.1.2 hit,final⟩
    obtain ⟨tr,run,ok⟩ := (Wide.judge_iff _ _).mp chosen
    exact (Wide.judge_iff _ _).mpr ⟨tr,screen_execute i.val t _ I k known pad y ls
      (none,∅) false (A (.inl (.ready I.initial))) run ok.2,ok⟩
  · intro yes
    obtain ⟨tr,run,ok⟩ := (Wide.judge_iff _ _).mp yes
    rw [Public.Inputs.guarded_iff] at run
    exact (Wide.judge_iff _ _).mpr ⟨tr,run.1,ok⟩

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
