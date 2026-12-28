module

public import Proofs.BeeKEMVariants.D1.Retry.Lift

/-!
One distinguished attempt. If it fails, the rest of the budget is spent
according to the right-hand rule. All future evaluations are on the current
attempt's environment. All probabilities below will be sampled, never read.
-/

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Replay
open Finset BeeKEM.Retry
open scoped BigOperators

variable {B : ℕ} {α β : Type} [Fintype α]
variable (g : α → β) (T : Tree B β) (sel : Select B β) (F : Score B β)
  (R : ℕ) (r : Bool) (i : ℕ) (s : Rule)

def weight (b : Fin B) (d : Env B β) := (1 - mass (attempt g sel b s d))^i

def stage (b : Fin B) (d : Env B β) (y : Coins B β) :=
  weight g sel i (low r) b d *
    (trial sel b s d y).elim (restart g sel F (R-1-i) (high r) b d) (F b)

def directTest (b q : Fin B) (d : Env B β) (y : Coins B β) :=
  if keyed T sel r b q d then stage g sel F R r i s b d y else 0

def forward (d : Env B β) (y : Coins B β) :=
  (sel d).elim 0 fun b ↦ stage g sel F R r i s b d y

def insideTest (a : Fin B) (j : ℕ) (d : Env B β) (x y : Coins B β) :=
  if down T sel r d = some a then
    weight g (down T sel r) j 2 a d *
      (trial (down T sel r) a 2 d x).elim 0 (fun e ↦ forward g sel F R r i s e y)
  else 0

variable (b : Fin B) (d : Env B β)

theorem mean_stage :
    (𝔼 y : Coins B α, stage g sel F R r i s b d (g ∘ y)) =
    weight g sel i (low r) b d *
      step (attempt g sel b s d) (F b) (restart g sel F (R-1-i) (high r) b d) := by
  simp only [stage, step, attempt, mul_expect]

def intensity (b : Fin B) (d : Env B β) :=
   𝔼 y : Coins B α, (stage g sel F R r i (low r) b d (g ∘ y) -
                      stage g sel F R r i (high r) b d (g ∘ y))

theorem intensity_eq :
    intensity g sel F R r i b d =
    weight g sel i (low r) b d *
      (step (attempt g sel b (low r) d) (F b) (restart g sel F (R-1-i) (high r) b d) -
       step (attempt g sel b (high r) d) (F b) (restart g sel F (R-1-i) (high r) b d)) := by
  rw [intensity, expect_sub_distrib, mean_stage, mean_stage, mul_sub]

theorem replace [Nonempty α] :
    restart g sel F R (low r) b d - restart g sel F R (high r) b d =
      ∑ k ∈ range R, intensity g sel F R r k b d := by
  simp_rw [intensity_eq]
  exact replace_one ..

variable {T sel F d b} {C : Change B β} {q : Fin B} {e : Env B β}

theorem Protected.weight_eq (p : Protected T C sel F) (ord : Ordered T)
    (ch : C.rel q d e) (use : Uses T d q b) (eq : Agree T d e b) :
    weight g sel i s b d = weight g sel i s b e := by
  unfold weight mass
  congr 2
  refine expect_congr rfl fun x _ ↦ ?_
  have pairs := C.later ch (use.before ord) s (g ∘ x)
  have has := use.move ord (same_tree T d b s (g ∘ x))
  have conv := p.opposite ord pairs has (eq.next s (g ∘ x))
  simp only [attempt,trial,conv]
  split <;> rfl

theorem Protected.stage_eq (p : Protected T C sel F) (ord : Ordered T)
    (ch : C.rel q d e) (use : Uses T d q b) (eq : Agree T d e b) (y : Coins B β) :
    stage g sel F R r i s b d y = stage g sel F R r i s b e y := by
  rw [stage,stage,Protected.weight_eq g i _ p ord ch use eq,
    Protected.restart_eq g p ord ch use eq]
  have pairs := C.later ch (use.before ord) s y
  have has := use.move ord (same_tree T d b s y)
  have conv := p.opposite ord pairs has (eq.next s y)
  simp only [trial]
  by_cases h : sel (start d b s y) = some b
  · rw [ite_eq_left h,ite_eq_left (conv.mp h),Option.elim_some,Option.elim_some,
      (p pairs has h).2.2]
  rw [ite_eq_right h,ite_eq_right (mt conv.mpr h)]

theorem Protected.direct_eq (p : Protected T C sel F) (ord : Ordered T)
    (ch : C.rel q d e) (y : Coins B β) :
    directTest g T sel F R r i s b q d y = directTest g T sel F R r i s b q e y := by
  unfold directTest
  by_cases k : keyed T sel r b q d
  · obtain ⟨ke,eq⟩ := p.match_leaf ch r k
    rw [ite_eq_left k, ite_eq_left ke]
    exact Protected.stage_eq g R r i s p ord ch (.base ((keyed_iff _).mp k).1) eq y
  have ke : ¬keyed T sel r b q e := fun h ↦ k (p.match_leaf (C.rev ch) r h).1
  rw [ite_eq_right k, ite_eq_right ke]

end BeeKEMVariants.Dynamic.Replay
end
