module

public import Proofs.BeeKEM.Security.PhaseLearningGreedyFirst

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Greedy

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

variable {F : Feature m q W} {pool : Set (Trace m)}
    {v : Fin n → Trace m} {c : Fin n → Fin B}
    {Y : Fin (n+1) → Trace m} {i : Fin B}

def Similar (F : Feature m q W) (k B : Nat) (x y : Trace m) : Prop :=
  Easier F k B x y ∧ Easier F k B y x

def Few (F : Feature m q W) (k B : Nat) (s : Set (Trace m)) : Prop :=
  ∀ f : Fin B → Trace m, (∀ a, f a ∈ s) →
    ∃ a b, a ≠ b ∧ Similar F k B (f a) (f b)

def Protects (F : Feature m q W) (k B : Nat) (x : Trace m) (s : Set (Trace m)) : Prop :=
  ∀ (D : Online m q B) i, ∃ E : Online m q B,
    Serves F k E i x ∧ ∀ y ∈ s, Serves F k D i y → Serves F k E i y

def Sparse (F : Feature m q W) (k B : Nat) (pool : Set (Trace m)) : Prop :=
  ∀ x ∈ pool, ∃ s, Protects F k B x s ∧ Few F k B (pool \ s)

def patch (D E : Online m q B) (i : Fin B) : Online m q B where
  initial a := if a = i then E.initial a else D.initial a
  read a := if a = i then E.read a else D.read a

theorem patch_at (D E : Online m q B) (i : Fin B) (x : Trace m) :
    Serves F k (patch D E i) i x ↔ Serves F k E i x := by
  simp only [Serves,Online.planWith,Pack.RowPlan.selected,patch,↓reduceIte]

theorem patch_other (D E : Online m q B) {i a : Fin B} (no : a ≠ i) (x : Trace m) :
    Serves F k (patch D E i) a x ↔ Serves F k D a x := by
  simp only [Serves,Online.planWith,Pack.RowPlan.selected,patch,ite_eq_right no]

theorem Few.free {s : Set (Trace m)} (few : Few F k B s) (ok : Fits F k v c)
    (first : First F k v c) : ∃ i, ∀ j, c j = i → v j ∉ s := by
  by_contra! h
  choose g exactGroup bad using h
  obtain ⟨a,b,ne,sim⟩ := few (v ∘ g) bad
  have same : c (g a) = c (g b) :=
    le_antisymm (first.le ok sim.1) (first.le ok sim.2)
  exact ne ((exactGroup a).symm.trans (same.trans (exactGroup b)))

theorem Sparse.extension (h : Sparse F k B pool) (pos : 0 < B)
    (inside : ∀ a, Y a ∈ allowed pool) (ok : Fits F k (Y ∘ Fin.succ) c)
    (first : First F k (Y ∘ Fin.succ) c) :
    ∃ j, Fits F k Y (Fin.cons j c) := by
  obtain ⟨D,pass⟩ := (Labeling.clear_iff.mp ok)
  rcases inside 0 with yes | blank
  · obtain ⟨s,replace,few⟩ := h _ yes
    obtain ⟨a,unblocked⟩ := few.free ok first
    obtain ⟨E,serve,keep⟩ := replace D a
    refine ⟨a,fits_cons (D := patch D E a) ?_ ((patch_at ..).mpr serve)⟩
    intro j
    change Serves F k (patch D E a) (c j) (Y j.succ)
    by_cases same : c j = a
    · rw [same,patch_at]
      rcases inside j.succ with y | empty
      · apply keep
        · exact by_contra fun no ↦ unblocked j same ⟨y,no⟩
        rw [← same]
        exact pass j
      · exact Joint.empty_valid empty _
    · exact (patch_other D E same _).mpr (pass j)
  exact ⟨⟨0,pos⟩,fits_cons pass (Joint.empty_valid blank _)⟩

theorem Sparse.fits (pos : 0 < B) (h : Sparse F k B pool)
    (v : Fin n → Trace m) (inside : ∀ a, v a ∈ allowed pool) :
    Fits F k v (label F pos k n v) := by
  induction n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n ih =>
    rw [label]
    exact pick_fits pos (h.extension pos inside (ih (v ∘ Fin.succ) fun i ↦ inside i.succ)
      (label_first F pos k _))

theorem Sparse.trains (pos : 0 < B) (h : Sparse F k B pool) :
    Trains k (plan F pos) pool := trains_of_fit _ fun _ ↦ h.fits pos

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Greedy
