module

public import Proofs.BeeKEM.Security.LiveGrowingChoiceLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice

open MeasureTheory IdealSecret SingleChallenge Batch.Path Wide

variable {P : Suite} {n m q h k r L : Nat} {a b : User m} {xs : List (User m)}

section Pointwise

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) (good : (a :: b :: xs).Nodup)
    (pick : Decide (User m) P) (guess : Judges (User m) P n)

include good in
theorem certificate (k r : Nat) (i : Wide.Slot q)
    (which : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5) :
    let tr := (D.derived f).game.run (player a b xs r pick guess) k w ω
    Certified ((scheme a b q).mask i (part a tr)) k (i.val+1) tr := by
  intro tr
  have tag : part a tr = pick (D.initial ω.1) := (derived r pick guess D f k w ω good).2
  rw [tag]
  exact (history D f k r w ω good pick guess).certified (swap good _) which

end Pointwise

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] [Countable P.PK] [MeasurableSingletonClass P.PK]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (f : Transform (Draw P m q h) n) (w : Nat → Bool)
    (good : (a :: b :: xs).Nodup) (test : P.PK → Fin 2)

def inspect (a : User m) (test : P.PK → Fin 2) : Decide (User m) P :=
  fun tab ↦ test (tab a)

def event (a : User m) (k c : Nat) (j : Fin 2) (tr : Transcript (User m)) : Prop :=
  Screen.Accept k c tr ∧ Screen.Accept k (c+1) tr ∧ part a tr = j

local notation "D" => generate m q h hh K e
local notation "μ" => law (draws S m q h) (uniform n)
local notation "B" => player a b xs r (inspect a test) (fun _ _ ↦ true)
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w

include good

theorem probability (pos : 0 < k) (le : k ≤ r) (j : Fin 2) :
    μ {ω | event a k (xs.length+3) j (run ω)} = S.pairs {z | test z.1 = j} := by
  have first : MeasurePreserving Prod.fst (μ) (draws S m q h) := measurePreserving_fst
  let E := {z : P.PK × P.SK | test z.1 = j}
  have measurable : MeasurableSet E := (Set.to_countable {p | test p = j}).measurableSet.preimage
    measurable_fst
  have project := (name_preserving S (Wide.init a)).comp first
  refine Eq.trans ?_ (project.measure_preimage measurable.nullMeasurableSet)
  apply congrArg
  ext ω
  have ok := scored r (inspect a test) D f k w ω good pos le
  have eq := (derived r (inspect a test) (fun _ _ ↦ true) D f k w ω good).2
  change (Screen.Accept _ _ _ ∧ Screen.Accept _ _ _ ∧ part a (run ω) = j) ↔
    inspect a test ((D).initial ω.1) = j
  exact ⟨fun hit ↦ eq.symm.trans hit.2.2, fun hit ↦ ⟨ok.1, ok.2, eq.trans hit⟩⟩

theorem two_needed (two : 2 ≤ k) (le : k ≤ r) (enough : xs.length+4 ≤ q+1)
    (mass : ∀ j, S.pairs {z | test z.1 = j} ≠ 0) (Ms : Fin L → Select.Mask m q)
    (covered : ∀ᵐ ω ∂μ, Screen.Accept k (xs.length+3) (run ω) →
      ∃ l, Certified (Ms l) k (xs.length+4) (run ω)) : 2 ≤ L := by
  have branch (j : Fin 2) : ∃ ω l,
      History (lead a b j) (lead b a j) xs k r (run ω) ∧
      Certified (Ms l) k (xs.length+4) (run ω) := by
    have nonzero : μ {ω | event a k (xs.length+3) j (run ω)} ≠ 0 := by
      rw [probability hh K e S f w good test (by omega) le j]
      exact mass j
    obtain ⟨ω, hit, cert⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae nonzero
      (ae_restrict_of_ae covered)
    obtain ⟨l, ok⟩ := cert hit.1
    have eq : inspect a test ((D).initial ω.1) = j :=
      (derived r (inspect a test) (fun _ _ ↦ true) D f k w ω good).2.symm.trans hit.2.2
    refine ⟨ω, l, ?_, ok⟩
    rw [← eq]
    exact history D f k r w ω good (inspect a test) _
  obtain ⟨ω, i, left, ok⟩ := branch 0
  obtain ⟨ω', j, right, ok'⟩ := branch 1
  have ne := History.different (a := a) (b := b) left good right enough two ok ok'
  have diff : i ≠ j := fun eq ↦ ne (congrArg Ms eq)
  omega

theorem probability_original (pos : 0 < k) (le : k ≤ r) (j : Fin 2) :
    μ {ω | event a k (xs.length+3) j ((D).controller.source.game.run B k w ω)} =
      S.pairs {z | test z.1 = j} := by
  rw [← (D).original]
  exact probability hh K e S Data.unchanged w good test pos le j

theorem two_needed_original (two : 2 ≤ k) (le : k ≤ r) (enough : xs.length+4 ≤ q+1)
    (mass : ∀ j, S.pairs {z | test z.1 = j} ≠ 0) (Ms : Fin L → Select.Mask m q)
    (covered : ∀ᵐ ω ∂μ, let tr := (D).controller.source.game.run B k w ω
      Screen.Accept k (xs.length+3) tr → ∃ l, Certified (Ms l) k (xs.length+4) tr) : 2 ≤ L := by
  rw [← (D).original] at covered
  exact two_needed hh K e S Data.unchanged w good test two le enough mass Ms covered

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
  [MeasurableSpace P.Coins] [Countable P.PK] [MeasurableSingletonClass P.PK] in
theorem two_suffice (enough : xs.length+4 ≤ q+1) :
    ∃ Ms : Fin 2 → Select.Mask m q, ∀ ω, Certified (Ms (part a (run ω))) k (xs.length+4) (run ω) := by
  let i : Wide.Slot q := ⟨xs.length+3, enough⟩
  exact ⟨(scheme a b q).mask i, fun ω ↦ certificate D f w ω good (inspect a test)
    (fun _ _ ↦ true) k r i (.inl rfl)⟩

omit good [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem test_of_keys [DecidableEq P.PK] {p p' : P.PK} (ne : p ≠ p')
    (left : S.pairs {z | z.1 = p} ≠ 0) (right : S.pairs {z | z.1 = p'} ≠ 0) (j : Fin 2) :
    S.pairs {z | (if z.1 = p then (0 : Fin 2) else 1) = j} ≠ 0 := by
  have one : j = 0 ∨ j = 1 := by omega
  rcases one with rfl | rfl
  · exact ne_of_gt (lt_of_lt_of_le (pos_of_ne_zero left)
      (measure_mono fun _ eq ↦ ite_eq_left eq))
  · exact ne_of_gt (lt_of_lt_of_le (pos_of_ne_zero right)
      (measure_mono fun _ eq ↦ ite_eq_right (fun same ↦ ne (same.symm.trans eq))))

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice
