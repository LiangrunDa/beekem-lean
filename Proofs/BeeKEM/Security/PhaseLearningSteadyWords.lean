module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyWallet
public import Proofs.BeeKEM.Security.PhaseLearningTeachSingle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open Wide Wide.Select Wide.Select.Common
open Pack (Feature throughRow Labeling)

variable {m q W B : Nat} {v u : Transcript (User m)} {a : Fin B}
    {pool : Set (Transcript (User m))} {C : Teach.Plan m q B (W+1)}

namespace Journal

structure Words (m q W : Nat) where
  data : Vector (Vector (List (Query (User m))) W) (q+1)

namespace Words

def make (f : Wide.Slot q → Fin W → Transcript (User m)) : Words m q W :=
  ⟨Vector.ofFn fun s ↦ Vector.ofFn fun i ↦ word s (f s i)⟩

variable (D : Words m q W)

def entry (s : Wide.Slot q) (i : Fin W) := D.data[s.val][i.val]

theorem made (f : Wide.Slot q → Fin W → Transcript (User m)) (s : Wide.Slot q) (i : Fin W) :
    (make f).entry s i = word s (f s i) := by simp only [entry,make,Vector.getElem_ofFn,Fin.eta]

def find (s : Wide.Slot q) (xs : List (Query (User m))) : Option (Fin W) :=
  (List.ofFn id).find? fun i ↦ Labeling.sameLog xs (D.entry s i)

def tag : Option (Fin W) → Fin (W+1)
  | none => 0
  | some i => i.succ

theorem injective : Function.Injective (tag (W := W)) := by
  intro a b
  cases a <;> cases b <;> simp [tag]
  exact Ne.symm (Fin.succ_ne_zero _)

def field : Feature m q (W+1) :=
  ⟨fun s xs ↦ tag (D.find s (key xs))⟩

def Listed (t : Transcript (User m)) : Prop :=
  ∀ s, (least q t).row s = true → ∃ i, D.entry s i = word s t

theorem listed (f : Wide.Slot q → Fin W → Transcript (User m))
    (hit : ∀ s, (least q u).row s = true → ∃ i, word s (f s i) = word s u) :
    (make f).Listed u :=
  fun s on ↦ (hit s on).imp fun i eq ↦ (made f s i).trans eq

theorem same {s : Wide.Slot q} {xs ys : List (Query (User m))}
    (hit : ∃ i, D.entry s i = ys) (eq : D.find s xs = D.find s ys) : xs = ys := by
  obtain ⟨i,rfl⟩ := hit
  cases search : D.find s (D.entry s i) with
  | none =>
    have listed : i ∈ List.ofFn (id : Fin W → Fin W) := List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (List.find?_eq_none.mp search i listed ((Labeling.sameLog_iff _ _).mpr rfl)).elim
  | some j =>
    have left : Labeling.sameLog xs (D.entry s j) = true := List.find?_some (p := fun t ↦ Labeling.sameLog xs (D.entry s t)) (eq.trans search)
    have right : Labeling.sameLog (D.entry s i) (D.entry s j) = true :=
      List.find?_some (p := fun t ↦ Labeling.sameLog (D.entry s i) (D.entry s t)) search
    exact ((Labeling.sameLog_iff ..).mp left).trans ((Labeling.sameLog_iff ..).mp right).symm

theorem match_iff {s : Wide.Slot q} (listed : D.Listed u) (on : (least q u).row s = true) :
    D.field.row v s = D.field.row u s ↔ word s v = word s u := by
  simp only [Feature.row,field,Sum.inr.injEq,Prod.mk.injEq,true_and]
  exact ⟨fun eq ↦ D.same (listed s on) (injective eq),
    fun eq ↦ congrArg (tag ∘ D.find s) eq⟩

theorem preserves (test : Replayed v) (train : Replayed u) (listed : D.Listed u) :
    Preserves D.field v u :=
  Preserves.of_word test train (fun _ _ _ eq ↦ congrArg (tag ∘ D.find _) eq)
    (fun _ on ↦ (D.match_iff listed on).mp)

theorem linked (field : C.field = D.field) (test : Replayed v)
    (ready : ∀ u ∈ pool, C.keep u = true → C.group u = a → Replayed u ∧ D.Listed u) :
    C.Linked v a pool := by
  intro u member keep group
  obtain ⟨r,l⟩ := ready u member keep group
  rw [field]
  exact D.preserves test r l

end Words
end Journal

end Proofs.BeeKEM.Security.Live.Phase.Learning
