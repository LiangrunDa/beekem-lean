module

public import Proofs.BeeKEM.Security.CommonEngine
public import Proofs.BeeKEM.Security.LiveSelectiveReads

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

variable {use : User m → Nat → Prop} {a : Strategy (User m) (Archive.Response (User m) P n)}

theorem gate_reads (check : Nat → P.PK → Bool) (reads : Public.ReadsOnly use a) :
    Public.ReadsOnly use (Gate.guard check a) := by
  induction a with
  | stop => trivial
  | ask r next ih =>
    rw [Gate.guard]
    constructor
    · rintro u c rfl no z w
      simp only [Gate.pass, ↓reduceIte, reads.1 u c rfl no z w]
    · intro y
      dsimp only
      split
      · exact ih _ (reads.2 _)
      · trivial

theorem screen_reads (known : P.PK → Bool) (reads : Public.ReadsOnly use a) :
    Public.ReadsOnly use (Screen.guard known a) := by
  induction a with
  | stop => trivial
  | ask r next ih =>
    rw [Screen.guard]
    constructor
    · rintro u c rfl no z w
      simp only [Screen.pass, Archive.snapshotReply, List.all_nil, ↓reduceIte, reads.1 u c rfl no z w]
    · intro y
      dsimp only
      split
      · exact ih _ (reads.2 _)
      · trivial

theorem monitor_reads (M : Mask m q) (tab : Table P m q h) (bk : Book P)
    {A : Player P n m} (reads : Public.Reads use A) :
    Public.Reads use (monitor M tab bk A) :=
  fun y ↦ gate_reads _ (screen_reads _ (reads y))

def Includes (F : Component m q) (use : User m → Nat → Prop) : Prop :=
  ∀ t, F.Accept t → ∀ i a c, use a c → Query.challenge a c (i.val+1) ∈ t.log →
    Query.update a (i.val+1) ∈ t.log → F.mask.row i = true

variable {F : Component m q} (inc : Includes F use)

include inc in
theorem inactive (I : Public.Inputs (User m) P) {A : Player P n m}
    (reads : Public.Reads use A) (k : Nat) (out : Public.Root (User m) P → Bits n)
    (t : Nat → Bits n) (i : Slot q) (off : F.mask.row i = false) :
    F.test (((I.tree A k).fill out).eval (ReadTree.cut i.val t)) =
      F.test (((I.tree A k).fill out).eval (ReadTree.cut (i.val+1) t)) := by
  have eq := (I.tree_once A k out).probe_spec i.val t
  cases hit : ((I.tree A k).fill out).probe i.val t with
  | none =>
    rw [hit] at eq
    exact congrArg F.test eq
  | some p =>
    obtain ⟨v,f⟩ := p
    rw [hit] at eq
    rw [eq.1, eq.2]
    by_cases same : f v = f (t i.val)
    · rw [same]
    obtain ⟨a,c,enabled,seen⟩ := I.tree_active k out t reads hit same
    have fails (z : Bits n) : F.test (f z) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact Bool.false_ne_true (off.symm.trans
        (inc _ yes i a c enabled (seen z).1 (seen z).2))
    rw [fails, fails]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
