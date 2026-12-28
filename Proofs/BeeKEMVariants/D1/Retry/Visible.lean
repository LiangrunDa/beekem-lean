module

public import Proofs.BeeKEMVariants.D1.Retry.Inside

/-! A change at slot a preserving its public record and all exposed payloads.
Only an already chosen later slot may continue the comparison on new coins. -/

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Replay
open Finset BeeKEM.Retry
open scoped BigOperators
variable {B : ℕ} {α β : Type}

structure SameView (T : Tree B β) where
  atSlot : Fin B → Env B β → Env B β → Prop
  stable : ∀ {a d e b}, atSlot a d e → a < b → ∀ s x,
    atSlot a (start d b s x) (start e b s x)
  refs : ∀ {a d e}, atSlot a d e → ∀ r b, T.edge r b d = T.edge r b e

variable {T : Tree B β} {V : SameView T} {sel : Select B β} {F : Score B β}
  {a b : Fin B} {d e : Env B β}

structure Public (V : SameView T) (sel : Select B β) (F : Score B β) : Prop where
  path : ∀ {a d e}, V.atSlot a d e → sel d = sel e
  score : ∀ {a d e j}, V.atSlot a d e → a ≤ j → sel d = some j → F j d = F j e

theorem Public.gate (p : Public V sel F) (v : V.atSlot a d e)
    (le : a ≤ b) (w : ℝ) :
    (if sel d = some b then F b d else w) = if sel e = some b then F b e else w := by
  rw [← p.path v]
  split
  · exact p.score v le (by assumption)
  rfl

theorem Public.coin (p : Public V sel F) (v : V.atSlot a d e)
    (lt : a < b) (s : Rule) (y : Coins B β) (w : ℝ) :
    (trial sel b s d y).elim w (F b) = (trial sel b s e y).elim w (F b) := by
  have q := p.gate (V.stable v lt s y) lt.le w
  unfold trial
  dsimp only
  split_ifs at q ⊢ <;> exact q

variable (g : α → β) [Fintype α]

theorem Public.restart_eq (p : Public V sel F) (v : V.atSlot a d e)
    (lt : a < b) (R : ℕ) (s : Rule) :
    restart g sel F R s b d = restart g sel F R s b e := by
  unfold restart
  induction R with
  | zero => rfl
  | succ n ih =>
    rw [first,first,ih]
    exact expect_congr rfl fun x _ ↦ p.coin v lt s (g ∘ x) _

theorem Public.weight_eq (p : Public V sel F) (v : V.atSlot a d e)
    (lt : a < b) (i : ℕ) (s : Rule) :
    weight g sel i s b d = weight g sel i s b e := by
  unfold weight mass
  congr 2
  refine expect_congr rfl fun x _ ↦ ?_
  simp only [attempt,trial,p.path (V.stable v lt s (g ∘ x))]
  split <;> rfl

theorem Public.stage_eq (p : Public V sel F) (v : V.atSlot a d e)
    (lt : a < b) (R : ℕ) (r : Bool) (i : ℕ) (s : Rule) (y : Coins B β) :
    stage g sel F R r i s b d y = stage g sel F R r i s b e y := by
  rw [stage,stage,Public.weight_eq g p v lt,Public.restart_eq g p v lt,p.coin v lt]

theorem Public.child (p : Public V sel F) (ord : Ordered T)
    (R : ℕ) (r : Bool) (s : Rule) :
    Public V (down T sel r) (returnTo g sel F R s) where
  path := by
    intro i d e v
    simp only [down,p.path v,V.refs v]
  score := by
    intro i d e j v le take
    rw [down] at take
    cases h : sel d with
    | none => simp [h] at take
    | some k =>
      rw [h,Option.bind_some] at take
      have eq : T.edge r k d = .fork j := by
        cases u : T.edge r k d <;> simp [u, Child.inner] at take
        exact congrArg Child.fork take
      rw [returnTo,returnTo,← p.path v,h]
      exact Public.restart_eq g p v (le.trans_lt (ord.2 _ _ _ _ eq)) R s

omit [Fintype α] in
theorem Public.changed (p : Public V sel F) {s t : Rule} {x y : Coins B β}
    (v : V.atSlot b (start d b s x) (start d b t y)) (w : ℝ) :
    (trial sel b s d x).elim w (F b) = (trial sel b t d y).elim w (F b) := by
  have q := p.gate v le_rfl w
  unfold trial
  dsimp only
  split_ifs at q ⊢ <;> exact q

theorem Public.patch (p : Public V sel F) {s t : Rule} {x y : Coins B β}
    (v : V.atSlot b (start d b s x) (start d b t y)) (R : ℕ) (r : Bool) (i : ℕ) :
    stage g sel F R r i s b d x = stage g sel F R r i t b d y := by
  rw [stage,stage,p.changed v]

theorem Public.quiet (p : Public V sel F) (r : Bool)
    (skip : ∀ b d, T.edge r b d = .skip → ∀ x,
      V.atSlot b (start d b (low r) x) (start d b (high r) x))
    (R : ℕ) : Quiet g T sel F R r := by
  intro b d h
  unfold restart
  induction R with
  | zero => rfl
  | succ n ih =>
    rw [first,first,ih]
    exact expect_congr rfl fun y _ ↦ p.changed (skip b d h (g ∘ y)) _

theorem down_parent {r : Bool} (h : down T sel r d = some a) :
    ∃ b, sel d = some b ∧ T.edge r b d = .fork a := by
  cases e : sel d with
  | none => simp [down,e] at h
  | some b =>
    refine ⟨b,rfl,?_⟩
    cases k : T.edge r b d <;> simp [down,e,k,Child.inner] at h
    exact congrArg Child.fork h

theorem Public.anchor (p : Public V sel F) (ord : Ordered T)
    {x x' : Coins B β} (v : V.atSlot a (start d a 2 x) (start d a 2 x'))
    (R : ℕ) (r : Bool) (i j : ℕ) (s : Rule) (y : Coins B β) :
    insideTest g T sel F R r i s a j d x y =
    insideTest g T sel F R r i s a j d x' y := by
  unfold insideTest
  split
  · have change := (Public.child g p ord R r s).path v
    simp only [trial,← change]
    split
    · rename_i ok
      obtain ⟨b,hsel,edge⟩ := down_parent ok
      rw [Option.elim_some,Option.elim_some,forward,forward,← p.path v,hsel,
        Option.elim_some,Option.elim_some,Public.stage_eq g p v (ord.2 _ _ _ _ edge)]
    rfl
  rfl

theorem Public.terminal (p : Public V sel F)
    {x y y' : Coins B β} {R i j : ℕ} {r : Bool} {s t : Rule}
    (v : ∀ b, sel (start d a 2 x) = some b → T.edge r b (start d a 2 x) = .fork a →
      V.atSlot b (start (start d a 2 x) b s y) (start (start d a 2 x) b t y')) :
    insideTest g T sel F R r i s a j d x y =
    insideTest g T sel F R r i t a j d x y' := by
  unfold insideTest
  split
  · simp only [trial]
    split
    · rename_i ok
      obtain ⟨b,hsel,edge⟩ := down_parent ok
      rw [Option.elim_some,Option.elim_some,forward,forward,hsel,
        Option.elim_some,Option.elim_some,Public.patch g p (v b hsel edge)]
    rfl
  rfl

end BeeKEMVariants.Dynamic.Replay
end
