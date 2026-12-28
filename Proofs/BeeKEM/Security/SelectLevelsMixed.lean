module

public import Mathlib.Data.Finset.Sum

public import Proofs.BeeKEM.Security.SelectLevelsReplayPool

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (Coord)
open Finset

abbrev Seed (m q h : Nat) := (User m → Bool) × (Slot q → Fin (h+1))

def encode (i : Slot q) (x : Seed m q h) : Profile m q where
  initial := x.1
  keep j := if j = i then h else if j < i then (x.2 j).val else 0

variable (i : Slot q) (x : Seed m q h)

theorem cap (j : Slot q) : (encode i x).keep j ≤ h := by
  simp only [encode]
  split_ifs <;> omega

theorem deep : (encode i x).keep i = h := by simp [encode]

def pool (m h : Nat) (i : Slot q) : Pool m q h i where
  Ω := Seed m q h
  finite := inferInstance
  live := inferInstance
  trial := encode i
  cap := cap i
  deep x := (deep i x).ge

variable (s : Finset (Coord m q)) (M : Profile m q)

def Agrees (x : Seed m q h) : Prop :=
  (∀ u ∈ s.toLeft, x.1 u = M.initial u) ∧
  (∀ j ∈ s.toRight, (x.2 j).val = M.keep j)

def price (h : Nat) (s : Finset (Coord m q)) :=
  2^s.toLeft.card * (h+1)^s.toRight.card

theorem price_le (hh : 0 < h) : price h s ≤ (h+1)^s.card := by
  unfold price
  conv => rhs; rw [← card_toLeft_add_card_toRight,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem pattern_bound (hh : 0 < h) (len : s.card ≤ q-1) : price h s ≤ (h+1)^(q-1) :=
  (price_le s hh).trans (Nat.pow_le_pow_right (Nat.succ_pos _) len)

def matching (h : Nat) : Finset (Seed m q h) :=
  univ.filter fun x ↦ (∀ u ∈ s.toLeft, x.1 u = M.initial u) ∧
    (∀ j ∈ s.toRight, (x.2 j).val = M.keep j)

theorem matching_iff : x ∈ matching s M h ↔ Agrees s M x :=
  (mem_filter.trans (and_iff_right (mem_univ _)))

theorem many (bound : ∀ j, M.keep j ≤ h) :
    2^(m+1-s.toLeft.card) * (h+1)^(q+1-s.toRight.card) ≤ (matching s M h).card := by
  let X := ({u // u ∉ s.toLeft} → Bool) × ({j // j ∉ s.toRight} → Fin (h+1))
  let build : X → Seed m q h := fun r ↦
    (fun u ↦ if hu : u ∈ s.toLeft then M.initial u else r.1 ⟨u,hu⟩,
     fun j ↦ if hj : j ∈ s.toRight then ⟨M.keep j,Nat.lt_succ_of_le (bound j)⟩ else r.2 ⟨j,hj⟩)
  have good (r : X) : build r ∈ matching s M h := by
    rw [matching_iff]
    exact ⟨fun u hu ↦ by simp [build,hu],fun j hj ↦ by simp [build,hj]⟩
  let f : X → ↥(matching s M h) := fun r ↦ ⟨_,good r⟩
  have inj : Function.Injective f := by
    intro r t eq
    have e : build r = build t := congrArg Subtype.val eq
    apply Prod.ext
    · funext u
      simpa only [build,dite_eq_right u.property] using congrFun (congrArg Prod.fst e) u.val
    funext j
    simpa only [build,dite_eq_right j.property] using congrFun (congrArg Prod.snd e) j.val
  simpa only [X,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_subtype_compl (fun u ↦ u ∈ s.toLeft),
    Fintype.card_subtype_compl (fun j ↦ j ∈ s.toRight),User,Slot,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

theorem lower (bound : ∀ j, M.keep j ≤ h) :
    Fintype.card (Seed m q h) ≤ price h s * (matching s M h).card := by
  have users : s.toLeft.card ≤ m+1 := (card_le_univ _).trans (Fintype.card_fin _).le
  have slots : s.toRight.card ≤ q+1 := (card_le_univ _).trans (Fintype.card_fin _).le
  refine le_trans ?_ (Nat.mul_le_mul_left _ (many s M bound))
  unfold price
  rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.add_sub_of_le users,Nat.add_sub_of_le slots]
  simp [Seed,User,Slot]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed
