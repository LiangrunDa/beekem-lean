module

public import Proofs.BeeKEM.Security.LotterySharingFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

open Neighborhood (Coord value)
open CoveringArray (Agrees)

def uniform (label : Coord m q → Coord m q) : Profiles m q 1 :=
  fun _ _ ↦ ⟨fun _ ↦ false, some ∘ label⟩

def Consistent (label : Coord m q → Coord m q) (s : Finset (Coord m q))
    (v : CoveringArray.Row (Coord m q)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, label a = label b → v a = v b

variable (label : Coord m q → Coord m q) (i : Slot q)
    (t : Transcript (User m)) (s : Finset (Coord m q)) (v : CoveringArray.Row (Coord m q))

theorem labelled (j : Fin 1) : (uniform label i j).need s = s.image label := by
  ext x
  simp [Layout.mem, uniform]

theorem read_label (j : Fin 1) (r : CoveringArray.Row (Coord m q)) (a : Coord m q) :
    (uniform label i j).read r a = r (label a) := by
  simp [Layout.read,uniform]

theorem uniform_iff (j : Fin 1) :
    (∃ r, Agrees s v ((uniform label i j).read r)) ↔ Consistent label s v := by
  constructor
  · rintro ⟨r,eq⟩ a ha b hb same
    rw [← eq a ha, ← eq b hb, read_label, read_label, same]
  · intro ok
    refine ⟨fun c ↦ decide (∃ a ∈ s, label a = c ∧ v a = true), ?_⟩
    intro a ha
    rw [read_label, Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨fun ⟨b,hb,eq,mark⟩ ↦ (ok _ ha _ hb eq.symm).trans mark,
      fun h ↦ ⟨a,ha,rfl,h⟩⟩

theorem accepts_iff (j : Fin 1) :
    Accepts (uniform label) d k i t j ↔
    ((Pins.positions k i t).image label).card ≤ d ∧
    Consistent label (Pins.positions k i t) (value (reference m q i t)) := by
  rw [Accepts, labelled, uniform_iff]

def block (width : Nat) : Coord m q → Coord m q
  | .inl _ => .inl 0
  | .inr j => .inr ⟨j.val / width, (Nat.div_le_self _ _).trans_lt j.isLt⟩

def blocks (q width : Nat) := q / width + 2

theorem block_count (width : Nat) :
    (s.image (block width)).card ≤ blocks q width := by
  let key : Coord m q → Nat := Sum.elim (fun _ ↦ 0) (fun j ↦ j.val+1)
  have inj : Set.InjOn key (↑(s.image (block width))) := by
    intro a ha b hb same
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    cases a <;> cases b <;> simp_all [block,key,Fin.ext_iff]
  rw [← Finset.card_image_of_injOn inj]
  refine le_trans (Finset.card_le_card (t := Finset.range (blocks q width)) ?_) (Finset.card_range _).le
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
  rw [Finset.mem_range]
  cases b with
  | inl => simp [blocks,key,block]
  | inr j =>
    have le : j.val / width ≤ q / width := Nat.div_le_div_right (Nat.le_of_lt_succ j.isLt)
    simp only [blocks,key,block,Sum.elim_inr]
    omega

theorem by_blocks (width : Nat)
    (coherent : Consistent (block width) (Pins.positions k i t) (value (reference m q i t))) :
    ∃ a, Accepts (uniform (block width)) (blocks q width) k i t a :=
  ⟨0,(accepts_iff ..).mpr ⟨block_count _ width,coherent⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing
