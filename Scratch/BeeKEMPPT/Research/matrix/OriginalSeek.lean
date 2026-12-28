import Scratch.BeeKEMPPT.Research.matrix.OriginalProgram
import Proofs.BeeKEM.Security.LiveGuardExact

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide

variable {P : Suite} {m q b : ℕ} {I J : Public.Inputs (User m) P}
    {k : ℕ} {i : Wide.Slot q} {t : ℕ → Bits b} {pad y : Bits b}
    {out : Public.Root (User m) P → Bits b}
    {pick : Public.Root (User m) P → Bool} {give : User m → P.PK → Bool}
    {s : Public.State (User m) P} {req : Request (User m)}

theorem inspected (perm : Public.permits i.val pick s.1 req = true)
    {x : User m} {tree : Tree (User m) P} (yes : inspect i s req = some (x,tree)) :
    Public.boundary s.1 = i.val + 1 ∧ pick ⟨x, i.val+1, tree⟩ = true := by
  cases hs : s.1 <;> cases req <;> simp only [inspect, hs] at yes <;> try contradiction
  split at yes
  · rename_i good
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj yes)
    rw [hs, Public.permits, ite_eq_left good.symm, good.1] at perm
    exact ⟨good.1, perm⟩
  · contradiction

theorem unchecked_next (old : Public.Approved i.val (fun _ ↦ false) s.1)
    (miss : inspect i s req = none) :
    Public.Approved i.val (fun _ ↦ false) (I.plain k s req).state.1 := by
  refine (I.plain_approved k i.val _ s req).mpr ⟨old, ?_⟩
  cases hs : s.1 <;> cases req <;> try rfl
  rename_i g u
  simp only [inspect, hs, ite_eq_right_iff] at miss
  unfold Public.permits
  split
  · rename_i good
    have impossible := miss good.symm
    contradiction
  · rfl

theorem before_move (hist : Public.Covered s.1 (fun p ↦ 0 < p.op))
    (old : Public.Approved i.val (fun _ ↦ false) (I.plain k s req).state.1)
    {b' : Bool × Controller.Reply b (Reply (User m) P)}
    (ok : Public.move i.val t pad y out false req (I.plain k s req) = some b') :
    b'.1 = false ∧ Public.move i.val t pad pad out false req (I.plain k s req) = some b' := by
  unfold Public.move at ok ⊢
  cases e : (I.plain k s req).reply with
  | inl r => rw [e] at ok; obtain rfl := Option.some.inj ok; exact ⟨rfl,rfl⟩
  | inr a =>
    cases a with
    | none => rw [e] at ok; obtain rfl := Option.some.inj ok; exact ⟨rfl,rfl⟩
    | some p =>
      have ne : p.op - 1 ≠ i.val := by
        intro eq
        exact Bool.false_ne_true
          ((Public.Inputs.plain_passed (fun _ ↦ false) hist p e eq).2.mp old)
      simp only [e, ne, false_and, ↓reduceIte] at ok ⊢
      obtain rfl := Option.some.inj ok
      exact ⟨rfl,rfl⟩

def Before (I J : Public.Inputs (User m) P) (k : ℕ) (i : Wide.Slot q)
    (give : User m → P.PK → Bool) : Prop :=
  ∀ s r, Public.boundary s.1 ≤ i.val + 1 → inspect i s r = none →
    I.checkHeld k give s.1 r = true → I.plain k s r = J.plain k s r

theorem seek_guard_under (Inv : Public.State (User m) P → Prop)
    (step : ∀ s r, Inv s → Inv (I.plain k s r).state)
    (before : ∀ s r, Inv s → Public.boundary s.1 ≤ i.val+1 → inspect i s r = none →
      I.checkHeld k give s.1 r = true → I.plain k s r = J.plain k s r)
    (inv : Inv s)
    (hist : Public.Covered s.1 (fun p ↦ 0 < p.op))
    (old : Public.Approved i.val (fun _ ↦ false) s.1)
    {a : Strategy (User m) (Controller.Reply b (Reply (User m) P))}
    {tr : Transcript (User m)}
    (ok : I.guardRun k i.val t pad y out pick give false s a = some tr) :
    Public.boundary s.1 ≤ i.val + 1 ∧
      ∃ x tree, seek J k i t pad out s a = some (x,tree) ∧ pick ⟨x,i.val+1,tree⟩ = true := by
  induction a generalizing s tr with
  | stop v => simp [Public.Inputs.guardRun] at ok
  | ask r next ih =>
    rw [Public.Inputs.guardRun] at ok
    split at ok
    · rename_i permit
      obtain ⟨perm, valid⟩ := Bool.and_eq_true_iff.mp permit
      rw [seek]
      cases hv : inspect i s r with
      | some pair =>
        obtain ⟨x,tree⟩ := pair
        have h := inspected perm hv
        exact ⟨h.1.le,x,tree,rfl,h.2⟩
      | none =>
        dsimp only at ok
        cases hm : Public.move i.val t pad y out false r (I.plain k s r) with
        | none => simp [hm] at ok
        | some v =>
          simp only [hm, Option.bind_some, Option.map_eq_some_iff] at ok
          obtain ⟨tr', rest, _⟩ := ok
          have h' := unchecked_next (I := I) (k := k) old hv
          obtain ⟨early, mov⟩ := before_move hist h' hm
          rw [early] at rest
          obtain ⟨le, result⟩ := ih v.2 (step s r inv) (I.plain_positive k s r hist) h' rest
          have here := (I.plain_mono k s r).trans le
          dsimp only
          rw [← before s r inv here hv valid, mov]
          exact ⟨here, result⟩
    · contradiction

theorem seek_guard (before : Before I J k i give)
    (hist : Public.Covered s.1 (fun p ↦ 0 < p.op))
    (old : Public.Approved i.val (fun _ ↦ false) s.1)
    {a : Strategy (User m) (Controller.Reply b (Reply (User m) P))}
    {tr : Transcript (User m)}
    (ok : I.guardRun k i.val t pad y out pick give false s a = some tr) :
    Public.boundary s.1 ≤ i.val + 1 ∧
      ∃ x tree, seek J k i t pad out s a = some (x,tree) ∧ pick ⟨x,i.val+1,tree⟩ = true := by
  exact seek_guard_under (fun _ ↦ True) (fun _ _ _ ↦ trivial)
    (fun a r _ ↦ before a r) trivial hist old ok

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
