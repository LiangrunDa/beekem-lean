module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayCompile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
open Target (Choice ViewState Required advance)

variable {P : Suite} {n m q : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {i : Choice m q} {w : ViewState (User m)}
    {a b : Strategy (User m) R} {r s : Request (User m)}

variable {C : Actor (User m) R σ} {st : Nat × σ}

theorem moved (go : ((machine k C).move st).value = .inr r) :
    ∃ t, (C.move st.2).value = .inr t := by
  cases h : (C.move st.2).value with
  | inl b => simp [machine,h,waiting] at go
  | inr t => exact ⟨t,rfl⟩

theorem reached (seen : (machine k C).Reached d st) :
    ∃ j, j ≤ d ∧ C.Reached j st.2 := by
  induction seen with
  | start y => exact ⟨0,le_rfl,.start y⟩
  | @after d st r seen go y ih =>
    obtain ⟨j,le,old⟩ := ih
    obtain ⟨t,h⟩ := moved go
    simp only [machine]
    split
    · exact ⟨j,Nat.le_succ_of_le le,old⟩
    exact ⟨j+1,Nat.succ_le_succ le,old.after h y⟩

theorem within (bound : C.Within d u) (k : Nat) :
    (machine k C).Within d (u+u+8) := by
  constructor
  · intro y
    have h := bound.boot y
    simp only [machine]
    omega
  · intro j s seen le
    obtain ⟨i,lt,old⟩ := reached seen
    have h := bound.move _ _ old (lt.trans le)
    simp only [machine]
    omega
  intro j s r seen lt go y
  obtain ⟨i,le,old⟩ := reached seen
  obtain ⟨t,h⟩ := moved go
  have H := bound.move _ _ old (le.trans lt.le)
  have L := bound.resume _ _ _ old (le.trans_lt lt) h y
  simp only [machine]
  split <;> simp only <;> omega

theorem realize (i : Choice m q) (C : Actor (User m) R σ)
    (ok : ∀ y, Room i 0 (none,∅) (C.player (q+1) y)) :
    (machine i.2.2.2.val C).player (q+1) = player i.2.2.2.val (C.player (q+1)) := by
  funext y
  have : Nonempty R := ⟨y⟩
  exact compile _ _ _ _ _ (fits (ok y) (C.queryBound _ y) (Nat.zero_add _))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
