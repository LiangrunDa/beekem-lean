module

public import Proofs.BeeKEMVariants.D1.Probe.Obstruction

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalShared ProbeLimit

variable {B c u w : ℕ} {X : Type} [Fintype A] [Fintype V] [DecidableEq A]

omit [Fintype A] [Fintype V] in
def Costs (m : Machine d k A V X) (s q : ℕ) (y : Bits d) (f : Row d k) :=
  ∃ mem edits o, Updates m.code (m.load y) m.base mem edits ∧
    Run m.code (m.code (m.query f (labels y f))) mem o ∧ o.answer = true ∧
    (s < (Updates.touched edits).card ∨ q < o.initial.card)

theorem concrete (eq : B = scale q u w c)
    (size : Fintype.card A * Fintype.card V ≤ 2 ^ w * rows B q ^ c)
    {m : Machine (B^4) (6*q+3) A V X}
    {goal : Test (B^4) (6*q+3)}
    (truth : ∀ y f b, goal y f b ↔ matchesAt y f b)
    (all : m.Executes (fun _ ↦ True) (fun _ ↦ True) goal) :
    ∃ y f, Costs m (B^4*u) q y f := by
  have big : 10 * (q+1) ≤ B := by unfold scale at eq;omega
  let defaultRow : Row (B^4) (6*q+3) := fun _ ↦ ⟨0, Nat.pow_pos (by omega)⟩
  by_contra no
  apply no_layout eq size (Nat.mul_comm _ _).le
  suffices b : m.Bounded (B^4*u) q goal from ⟨b.layout truth⟩

  intro y
  obtain ⟨mem,edits,load,_,outputs⟩ := all y
  refine ⟨mem,edits,load,?_,?_⟩
  · apply Nat.le_of_not_lt
    intro high
    obtain ⟨o,test,ans,_⟩ := outputs defaultRow (labels y defaultRow)
    exact no ⟨y,defaultRow,mem,edits,o,load,test,ans.mpr
      ((truth ..).mpr (positive y defaultRow)),Or.inl high⟩
  intro f b
  obtain ⟨o,run,ans,_⟩ := outputs f b
  refine ⟨o,run,ans,?_⟩
  intro yes
  have same : labels y f = b := funext ((truth ..).mp (ans.mp yes))
  apply Nat.le_of_not_lt
  intro high
  subst b
  exact no ⟨y,f,mem,edits,o,load,run,yes,Or.inr high⟩

open D1LocalReady

theorem accepted_cost (eq : B = scale q u w c)
    (size : Fintype.card A * Fintype.card V ≤ 2 ^ w * rows B q ^ c)
    {m : Machine (B^4) (6*q+3) A V X}
    (all : m.Executes (fun _ ↦ True) (fun _ ↦ True) (D1LocalShared.query (B^4) (6*q+3))) :
    let d := B^4
    let k := 6*q+3
    ∃ (y : Bits d) (f : Row d k),
      let qs := build d k ++ privateSteps d k y ++ [lookup d k f (labels y f)]
      Accepted (Ledger.init (population d k).root) qs ∧
      qs.length ≤ 3+13*d+(13+k)*rows B q ∧
      (execute (population d k) qs).hist.seen.card = 1+8*d+7*rows B q ∧
      (∀ init, List.IsPrefix init qs → Small (execute (population d k) init).hist) ∧
      Costs m (d*u) q y f := by
  have big : 10 * (q+1) ≤ B := by unfold scale at eq;omega
  have pos : 0 < B ^ 4 := Nat.pow_pos (by omega)
  have cols : columns (B^4) (6*q+3) = rows B q :=
    max_eq_right (Nat.pow_pos (by omega))
  obtain ⟨y,f,bad⟩ := concrete eq size (query_iff (B^4) (6*q+3)) all
  have t := counts _ _ y f (labels y f)
  rw [← cols]
  exact ⟨y,f,(accepts_iff ..).mpr (positive y f),t.2.1,t.2.2.1,t.2.2.2,bad⟩

end BeeKEMVariants.Dynamic.Probe
