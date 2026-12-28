module

public import Proofs.BeeKEM.Security.OracleRandomBitsProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

open Live.Wide.Select.Lottery.AddressSampler (finite_draw)
open Flex.Machine (Address)

def address (Q h : Nat) : Generator Address :=
  if zero : Q = 0 ∨ h = 0 then
    ⟨1,by decide,fun _ ↦ ⟨(0,0),2⟩⟩
  else
    ⟨Q * (2*h), Nat.mul_pos (by omega) (by omega),fun i ↦
      let a : Fin Q × Fin (2*h) := finProdFinEquiv.symm i
      ⟨(a.1.val,a.2.val),8⟩⟩

theorem address_law (Q h : Nat) : (address Q h).Law (Averaging.draw Q h) := by
  unfold address
  split
  · rename_i zero
    refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun a ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      Averaging.draw,Averaging.sites,ite_eq_left zero]
    by_cases eq : (0,0) = a
    · subst a
      simp [Generator.get,finite,Measure.uniformOfFinset_apply,Finset.filter_singleton]
    · simp [Generator.get,finite,Measure.uniformOfFinset_apply,eq,Finset.filter_singleton]
  · exact (finite_draw (by omega : 0 < Q) (by omega : 0 < h)).comp
      (finite_preserving (finProdFinEquiv.symm : Fin (Q*(2*h)) ≃ Fin Q × Fin (2*h)))

def position (r : Nat) : Generator Nat :=
  ⟨max r 1,by omega,fun i ↦ ⟨i.val,1⟩⟩

theorem position_law (r : Nat) : (position r).Law (Position.draw r) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun t ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), Position.draw]
  by_cases ht : t < max r 1
  · have eq : (position r).get ⁻¹' {t} = {⟨t,ht⟩} := by
      unfold position
      ext i
      change i.val = t ↔ i = (⟨t,ht⟩ : Fin (max r 1))
      rw [Fin.ext_iff]
    rw [eq]
    change finite (Fin (max r 1)) {⟨t,ht⟩} = _
    simp [finite,ht]
  · have eq : (position r).get ⁻¹' {t} = ∅ := by
      ext i
      exact iff_false_intro (ne_of_lt (i.isLt.trans_le (le_of_not_gt ht)))
    rw [eq]
    simp [ht]

variable {Q h r : Nat → Nat}

theorem address_fast (pQ : Short Q) (ph : PolyBound h) :
    Generator.Fast (fun z ↦ address (Q z) (h z)) := by
  refine ⟨?_,_,PolyBound.const 8,?_⟩
  · obtain ⟨b,j,le⟩ := pQ.mul (((PolyBound.const 2).mul ph).clog_two)
    refine ⟨b,j,fun z hz ↦ le_trans ?_ (le z hz)⟩
    dsimp only [address]
    split
    · simp
    · exact le_rfl
  · intro z
    by_cases eq : Q z = 0 ∨ h z = 0
    · rw [address,dite_eq_left eq]
      exact fun _ ↦ (by decide : 2 ≤ 8)
    · rw [address,dite_eq_right eq]
      exact fun _ ↦ le_rfl

theorem position_fast (pr : PolyBound r) : Generator.Fast (fun z ↦ position (r z)) := by
  refine ⟨?_,_,PolyBound.const 1,fun _ _ ↦ le_rfl⟩
  obtain ⟨b,j,le⟩ := (pr.add (PolyBound.const 1)).clog_two
  exact ⟨b,j,fun z hz ↦ (Nat.clog_mono_right 2 (by change max (r z) 1 ≤ r z + 1; omega)).trans
    (le z hz)⟩

end Proofs.BeeKEM.Security.Oracle.RandomBits
