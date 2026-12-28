module

public import Proofs.BeeKEM.Security.LiveBroadcastRosterProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open MeasureTheory SingleChallenge

variable {Ω : Type} [MeasurableSpace Ω] {m limit n q : Nat} (plan : Fin (limit+1) → Stage m)
    (which : Ω → Dynamic.Picker.Selector P m limit) (vote : Bool → Bool)
    (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1)) (k : Nat)
    (fits : Chosen q plan) (μ : Measure Ω)

def index (which : Ω → Dynamic.Picker.Selector P m limit) (D : Data (User m) Ω P (n+1))
    (x : Ω) := Dynamic.Picker.choice (which x) (D.initial x)

include fits

theorem branch_mass (i : Fin (limit+1)) (pos : 0 < k) (le : k ≤ (plan i).late)
    (requested : User m → Bool) :
    let s := plan i
    let A := fun x ↦ (program n plan (which x) vote).player (q+1)
    (law μ (uniform (n+1))).real {ω | index which D ω.1 = i ∧
      GroupEvent s.members.founder s.members.second s.members.others s.early k requested
        ((D.derived f).game.run (A ω.1) k (fun _ ↦ false) ω)} =
      if vote (requested s.members.founder) then μ.real {x | index which D x = i} *
        (1/2)^(s.members.others.length+2) else 0 := by
  intro s A
  refine Eq.trans ?_ (Machine.joint s.early s.watch D f k s.late (fun _ ↦ false)
    vote s.members.distinct (Nat.succ_le_succ (fits i)) (fun _ ↦ rfl) pos le μ requested
    {x | index which D x = i})
  apply congrArg (law μ (uniform (n+1))).real
  ext ⟨x,t⟩
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro eq
  have same := (actual plan (which x) vote D f k (fun _ ↦ false) x t q).1
  unfold index at eq
  rw [eq] at same
  exact iff_of_eq (congrArg (GroupEvent _ _ _ _ k requested) same)

omit [MeasurableSpace Ω] in
theorem accepted_iff (w : Nat → Bool) (x : Ω) (t : Nat → Bits (n+1)) :
    let r := (plan (index which D x)).late
    let A := (program n plan (which x) id).player (q+1)
    let tr := (D.derived f).game.run A k w (x,t)
    Game.Accept k true tr ↔ 0 < k ∧ k ≤ r ∧ tr.guess = true := by
  let i := index which D x
  dsimp only
  rw [(actual plan (which x) id D f k w x t q).1]
  exact Machine.accepted_iff (plan i).early (plan i).watch D f k (plan i).late w
    (plan i).members.distinct (Nat.succ_le_succ (fits i)) x t

noncomputable def weighted : ℝ :=
  μ.real {x | 0 < k ∧ k ≤ (plan (index which D x)).late} * (1/2)

theorem probability :
    let A := fun x ↦ (program n plan (which x) id).player (q+1)
    (law μ (uniform (n+1))).real {ω | Game.Accept k true
      ((D.derived f).game.run (A ω.1) k (fun _ ↦ false) ω)} = weighted plan which D k μ := by
  intro A
  refine Eq.trans ?_ (Adaptive.bit_law (n := n) μ
    {x | 0 < k ∧ k ≤ (plan (index which D x)).late} true)
  apply congrArg (law μ (uniform (n+1))).real
  ext ⟨x,t⟩
  simp only [Set.mem_ofPred_eq]
  let i := index which D x
  have iff := accepted_iff plan which D f k fits (fun _ ↦ false) x t
  dsimp only at iff
  dsimp only [A]
  rw [iff, ← and_assoc]
  apply and_congr_right
  rintro ⟨pos,le⟩
  rw [(actual plan (which x) id D f k _ x t q).1]
  have first := (Machine.selected (plan i).early (plan i).watch D f k (plan i).late
    x t (fun _ ↦ false) id (plan i).members.distinct (Nat.succ_le_succ (fits i))
    (fun _ ↦ rfl) pos le).1
  exact iff_of_eq (congrArg (· = true) first)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
