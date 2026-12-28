module

public import Proofs.BeeKEM.Security.Programs

@[expose] public section

namespace Proofs.BeeKEM.Security.Averaging

open Finset

section Sampler

variable {B C : Type*}

def Slot.translate (v : Slot B) (f : B → C) : Slot C :=
  match v with
  | .idle => .idle
  | .run a invert => .run (f a) invert

def Row.translate (r : Row B) (f : B → C) : Row C :=
  ⟨fun j ↦ (r.forward j).translate f, fun j ↦ (r.backward j).translate f⟩

def Sampler.translate (s : Sampler B) (f : B → C) : Sampler C :=
  ⟨s.challenges, s.layers, s.active, fun i ↦ (s.table i).translate f⟩

theorem Row.slot_translate (r : Row B) (f : B → C) (L h j : Nat) :
    (r.translate f).slot L h j = (r.slot L h j).translate f := by
  unfold Row.slot
  split_ifs <;> rfl

theorem Slot.play_translate (v : Slot B) (f : B → C) (call : C → Bool) :
    (v.translate f).play call = v.play (fun a ↦ call (f a)) := by
  cases v <;> rfl

theorem Sampler.play_translate (s : Sampler B) (f : B → C) (call : C → Bool) (i j : Nat) :
    play (s.translate f).challenges (s.translate f).layers (s.translate f).active
      (s.translate f).table call i j =
    play s.challenges s.layers s.active s.table (fun a ↦ call (f a)) i j := by
  simp only [translate, play, Row.slot_translate, Slot.play_translate]

theorem Slot.allows_translate (v : Slot B) (f : B → C) (ok : C → Prop) :
    (v.translate f).Allows ok ↔ v.Allows (fun a ↦ ok (f a)) := by
  cases v <;> rfl

theorem Sampler.allows_translate (s : Sampler B) (f : B → C) (ok : C → Prop) :
    (s.translate f).Allows ok ↔ s.Allows (fun a ↦ ok (f a)) := by
  simp only [translate, Allows, Row.slot_translate, Slot.allows_translate]

theorem Sampler.Allows.translate {s : Sampler B} {ok : B → Prop} {good : C → Prop}
    (h : s.Allows ok) (f : B → C) (safe : ∀ a, ok a → good (f a)) :
    (s.translate f).Allows good := by
  rw [allows_translate]
  intro i hi j hj
  have hv := h i hi j hj
  generalize (s.table i).slot s.layers (s.active i) j = slot at hv ⊢
  cases slot with
  | idle => trivial
  | run a _ => exact safe a hv

theorem Slot.prob_translate (v : Slot B) (f : B → C) (K : C → Bool → ℝ) (b : Bool) :
    prob K (v.translate f) b = prob (fun a ↦ K (f a)) v b := by
  cases v <;> rfl

theorem Sampler.prob_translate (s : Sampler B) (f : B → C) (K : C → Bool → ℝ) (b : Bool) :
    (s.translate f).prob K b = s.prob (fun a ↦ K (f a)) b := by
  simp only [translate, prob, uniform, Row.slot_translate, Slot.prob_translate]

theorem Sampler.gap_translate (s : Sampler B) (f : B → C) (K : C → Bool → ℝ) :
    (s.translate f).gap K = s.gap (fun a ↦ K (f a)) := by
  rw [gap, gap, prob_translate, prob_translate]

theorem Sampler.prob_translate_on {s : Sampler B} {ok : B → Prop}
    {H : B → Bool → ℝ} {K : C → Bool → ℝ} (h : s.Allows ok) (f : B → C)
    (law : ∀ a, ok a → ∀ b, K (f a) b = H a b) (b : Bool) :
    (s.translate f).prob K b = s.prob H b := by
  rw [prob_translate]
  unfold prob uniform
  congr 1
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  have hv := h i (mem_range.mp hi) j (mem_range.mp hj)
  generalize (s.table i).slot s.layers (s.active i) j = slot at hv ⊢
  cases slot with
  | idle => rfl
  | run a invert => simp only [Averaging.prob, law a hv]

theorem Sampler.gap_translate_on {s : Sampler B} {ok : B → Prop}
    {H : B → Bool → ℝ} {K : C → Bool → ℝ} (h : s.Allows ok) (f : B → C)
    (law : ∀ a, ok a → ∀ b, K (f a) b = H a b) :
    (s.translate f).gap K = s.gap H := by
  rw [gap, gap, prob_translate_on h f law, prob_translate_on h f law]

end Sampler

variable {B C : Nat → Type*} {H : ∀ z, B z → Bool → ℝ} {K : ∀ z, C z → Bool → ℝ}
    {allowed : Programs B → Prop} {permit : Programs C → Prop}

def Programs.translate (p : Programs B) (f : ∀ z, B z → C z) : Programs C :=
  fun z k ↦ (p z k).translate (f z)

theorem Secure.of_translate_on (sec : Secure K permit) (f : ∀ z, B z → C z)
    (ok : ∀ z, B z → Prop) (law : ∀ z a, ok z a → ∀ b, K z (f z a) b = H z a b)
    (legal : ∀ p, allowed p → ∀ z k, 1 ≤ k → (p z k).Allows (ok z))
    (valid : ∀ p, allowed p → permit (p.translate f)) : Secure H allowed := by
  intro p hp
  refine (sec _ (valid p hp)).mono fun z k pos ↦ ?_
  rw [Programs.translate, Sampler.gap_translate_on (legal p hp z k pos) (f z) (law z)]

theorem Secure.of_translate (sec : Secure K permit) (f : ∀ z, B z → C z)
    (law : ∀ z a b, K z (f z a) b = H z a b)
    (valid : ∀ p, allowed p → permit (p.translate f)) : Secure H allowed := by
  intro p hp
  refine (sec _ (valid p hp)).mono fun z k _ ↦ ?_
  have eq : (fun a ↦ K z (f z a)) = H z := funext fun a ↦ funext (law z a)
  rw [Programs.translate, Sampler.gap_translate, eq]

end Proofs.BeeKEM.Security.Averaging
