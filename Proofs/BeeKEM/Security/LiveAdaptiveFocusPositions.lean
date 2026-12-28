module

public import Proofs.BeeKEM.Security.LiveAdaptiveFocus

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Wide Wide.Select

variable {n m L : Nat} {a b : User m} {xs : List (User m)}
    {T : Interval.Offsets m L} {use : User m → Nat → Bool} {s : Rules (User m) P n}

theorem restricted (good : (a :: b :: xs).Nodup) (ok : Uniform (a :: b :: xs) s.tail)
    (assign : Assigned T (selected use) a b xs) (p : Nat) (watch : Watch) :
    Restricted T (selected use) (player use s a b xs p watch) :=
  ⟨reads_uniform use s _ _ _ _ _ ok, fun _ ↦ ⟨a,b,xs,p,watch,_,good,assign,
    observable use s _ _ _ _ _ ok, rfl⟩⟩

def offsets (a : User m) (more : Nat) (pos : Fin L → Nat) (first : Fin L) :
    Interval.Offsets m L where
  person _ := a
  gap r := more + 1 + pos r
  fallback := first

def subset [DecidableEq U] (users : List U) (pos : Fin L → Fin users.length)
    (u : U) (_ : Nat) := decide (∃ r, u = users[(pos r).val])

theorem assigned_subset (good : (a :: b :: xs).Nodup) (pos : Fin L → Fin (a :: b :: xs).length)
    (first : Fin L) (narrow : ∀ u c, use u c = true → subset (a :: b :: xs) pos u c = true) :
    Assigned (offsets a xs.length (fun r ↦ (pos r).val) first) (selected use) a b xs := by
  intro j lt c pick
  obtain ⟨r, eq⟩ := of_decide_eq_true (narrow _ c pick)
  have idx : j = (pos r).val := good.getElem_inj_iff.mp eq
  refine ⟨r, rfl, ?_⟩
  rw [idx]
  rfl

def focus [DecidableEq U] (a u : U) (_ : Nat) := decide (u = a)

def single (a : User m) (more rank : Nat) := offsets a more (fun _ : Fin 1 ↦ rank) 0

theorem assigned_single (good : (a :: b :: xs).Nodup) (j : Fin (a :: b :: xs).length) :
    Assigned (single a xs.length j.val) (selected (focus (a :: b :: xs)[j.val])) a b xs := by
  intro l lt c pick
  have idx : l = j.val := good.getElem_inj_iff.mp (of_decide_eq_true pick)
  refine ⟨0, rfl, ?_⟩
  rw [idx]
  rfl

theorem restricted_first (good : (a :: b :: xs).Nodup) (ok : Uniform (a :: b :: xs) s.tail)
    (p : Nat) (watch : Watch) :
    Restricted (single a xs.length 0) (selected (focus a)) (player (focus a) s a b xs p watch) :=
  restricted good ok (assigned_single good ⟨0, by simp⟩) p watch

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered
