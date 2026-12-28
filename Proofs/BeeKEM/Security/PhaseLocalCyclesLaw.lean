module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesList

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n k r e j o c d : Nat} {P : Suite}
    {a b x y u : User m} {xs work : List (User m)}
    {t w : Row (User m)} {rows : List (Row (User m))}
    {g : DAG} {s : View} {qs pre post : List (Query (User m))}

open IdealSecret

variable {users : List (User m)} {h : Public.Group (User m) P} {C : User m → Nat}
  {used : Finset (User m × Nat)} {msg : Observe P n m}

open MeasureTheory SingleChallenge

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (good : (a :: b :: xs).Nodup) (k r d : Nat)
    (pick : Picker (a :: b :: xs) n) (vote : Bits n → Bool)

local notation "A" => lottery a b xs r d pick vote

noncomputable def mass (pick : Picker users n) (who : Nat → User m) (d : Nat) :=
  ∏ i ∈ Finset.range d, (uniform n).real {v | (pick v).val = who i}

include good

theorem joint (E : Set Ω) (who : Nat → User m) (z : Bool) :
    (law μ (uniform n)).real {ω | ω.1 ∈ E ∧
      Outcome d who z ((D.derived f).game.run A k (fun _ ↦ false) ω)} =
      μ.real E * (mass pick who d * (uniform n).real {v | vote v = z}) := by
  let F (i : Nat) : Set (Bits n) :=
    if i = d then {v | vote v = z} else {v | (pick v).val = who i}
  have eq : {ω : Coins Ω (Bits n) | ω.1 ∈ E ∧
      Outcome d who z ((D.derived f).game.run A k (fun _ ↦ false) ω)} =
      E ×ˢ Set.pi (↑(Finset.range (d+1)) : Set Nat) F := by
    ext ⟨x,t⟩
    rw [Set.mem_ofPred,Set.mem_prod,outcome_iff D f good]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨heads,last⟩ i mem
      have lt := Finset.mem_range.mp mem
      by_cases h : i = d
      · subst i; simpa [F] using last
      simpa [F,h] using heads i (by omega)
    intro given
    refine ⟨fun i lt ↦ ?_,?_⟩
    · simpa [F,lt.ne] using given i (Finset.mem_range.mpr (show i < d+1 by omega))
    simpa [F] using given d (Finset.mem_range.mpr (Nat.lt_succ_self d))
  rw [eq,measureReal_def,law_cylinder _ _ _ _ _ (fun _ _ ↦ Set.to_countable _ |>.measurableSet),
    Finset.prod_range_succ,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_prod]
  have last : F d = {v | vote v = z} := ite_eq_left rfl
  rw [last]
  apply congrArg (μ.real E * ·)
  apply congrArg (· * (uniform n).real {v | vote v = z})
  apply Finset.prod_congr rfl
  intro i hi
  rw [show F i = {v | (pick v).val = who i} from ite_eq_right (Finset.mem_range.mp hi).ne]
  rfl

variable [IsProbabilityMeasure μ]

theorem outcome (who : Nat → User m) (z : Bool) :
    (law μ (uniform n)).real {ω | Outcome d who z ((D.derived f).game.run A k
      (fun _ ↦ false) ω)} =
      mass pick who d * (uniform n).real {v | vote v = z} := by
  simpa using joint μ D f good k r d pick vote Set.univ who z

theorem scored (room : d = 0 ∨ 0 < k ∧ k ≤ r) (who : Nat → User m) :
    (law μ (uniform n)).real {ω |
      let T := (D.derived f).game.run A k (fun _ ↦ false) ω
      names T = pattern d who ∧ Game.Accept k true T} =
      mass pick who d * (uniform n).real {v | vote v = true} := by
  rw [←outcome μ D f good k r d pick vote who true]
  apply congrArg
  ext ⟨x,t⟩
  have ok := accepted_iff D f good k r d pick vote x t
  have last := (ideal_path k t r d pick vote good D f x).2
  simp only [Set.mem_ofPred_eq,Outcome,ok,room,true_and,last]

theorem original_scored (room : d = 0 ∨ 0 < k ∧ k ≤ r) (who : Nat → User m) :
    (law μ (uniform n)).real {ω |
      let T := D.controller.source.game.run A k (fun _ ↦ false) ω
      names T = pattern d who ∧ Game.Accept k true T} =
      mass pick who d * (uniform n).real {v | vote v = true} := by
  rw [←D.original]
  exact scored μ D Data.unchanged good k r d pick vote room who

theorem attainable (room : d = 0 ∨ 0 < k ∧ k ≤ r) (who : Nat → User m)
    (choose : ∀ i < d, ∃ key, (pick key).val = who i) (yes : ∃ key, vote key = true) :
    0 < (law μ (uniform n)).real {ω |
      let T := (D.derived f).game.run A k (fun _ ↦ false) ω
      names T = pattern d who ∧ Game.Accept k true T} := by
  have positive (E : Set (Bits n)) (h : E.Nonempty) : 0 < (uniform n).real E := by
    obtain ⟨v,hv⟩ := h
    apply lt_of_lt_of_le _ (measureReal_mono (Set.singleton_subset_iff.mpr hv))
    rw [uniform_real_singleton]
    positivity
  rw [scored μ D f good k r d pick vote room who]
  exact mul_pos (Finset.prod_pos fun i hi ↦ positive _ (choose i (Finset.mem_range.mp hi)))
    (positive _ yes)

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
