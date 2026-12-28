module

public import Proofs.BeeKEMVariants.D1.Play.Joint

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)
open Preload

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

def Along (f g : Point Q M → W) : Diagram Q M W → Prop
  | .leaf _ => True
  | .ask a next => f a = g a ∧ Along f g (next (f a))

variable {t : Diagram Q M W} {f g : Point Q M → W} {seen : Set (Addr Q M)}

theorem Along.agree (h : Along f g t) : t.run f = t.run g := by
  induction t with
  | leaf => rfl
  | ask a next ih =>
    rw [Along] at h
    rw [Tree.run,Tree.run,← h.1]
    exact ih _ h.2

theorem same_choices (h : t.Fresh Prod.fst seen) (f : Point Q M → W) (base : Addr Q M → W) :
    ∃ I : Addr Q M → W, Along (I ∘ Prod.fst) f t ∧ ∀ i ∈ seen, I i = base i := by
  induction t generalizing base seen with
  | leaf => exact ⟨base,trivial,fun _ _ ↦ rfl⟩
  | ask a next ih =>
    obtain ⟨I,ok,kept⟩ := ih (f a) (h.2 (f a)) (Function.update base a.1 (f a))
    have ea : I a.1 = f a := (kept _ (Set.mem_insert _ _)).trans (Function.update_self ..)
    refine ⟨I,?_,?_⟩
    · simp only [Along,Function.comp_apply,ea,true_and]
      exact ok
    intro i mem
    have ne : i ≠ a.1 := fun eq ↦ h.1 (eq ▸ mem)
    rw [kept _ (Set.mem_insert_of_mem _ mem),Function.update_of_ne ne]

theorem Along.unsave {a : Report Q M P S W} (h : Along f g (save r a t)) : Along f g t := by
  induction t with
  | leaf => trivial
  | ask j next ih =>
    simp only [save,Along] at h
    exact ⟨h.1,ih _ h.2⟩

theorem Along.unprompt {i : Option (Point Q M)} {next : Option W → Diagram Q M W}
    (h : Along f g (prompt i next)) :
    i.map f = i.map g ∧ Along f g (next (i.map f)) := by
  cases i with
  | none => exact ⟨rfl,h⟩
  | some a => exact ⟨congrArg some h.1,h.2⟩

theorem Along.responds {e : Setup Q M P S W}
    {next : Reply M P S W → Strategy (Fin M) (Reply M P S W)}
    (h : Along f g (diagram e s (.ask r next))) (time : s.idx.state.log.length = q.val) :
    let a := respond e s q r ((loc s q r).map f)
    (loc s q r).map f = (loc s q r).map g ∧
      Along f g (diagram e a.state (next a.reply)) := by
  have le := time.trans_lt q.isLt
  have eq : (⟨_,le⟩ : Fin Q) = q := Fin.ext time
  rw [diagram] at h
  simp only [dite_eq_left le,eq] at h
  obtain ⟨at_q,later⟩ := h.unprompt
  exact ⟨at_q,later.unsave⟩

end BeeKEMVariants.Dynamic.Play
end
