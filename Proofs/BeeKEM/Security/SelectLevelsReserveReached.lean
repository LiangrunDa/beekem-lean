module

public import Proofs.BeeKEM.Security.SelectLevelsReserveCompile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}
variable {α : Type} [Policy U α]

open Collect (Bag learn cached charge)

variable {fill : P.SK} {c : α} {base : Bag P} {C : Actor U (Response U P n) σ} {t : Collect.State U P σ}

theorem reached (seen : (machine fill c k C q base).Reached d t) :
    ∃ j, C.Reached j t.localState ∧ j+t.left = q ∧ t.keys.length ≤ base.length+d := by
  induction seen with
  | start y => exact ⟨0,.start y,Nat.zero_add _,le_rfl⟩
  | @after i w req _ go y ih =>
    obtain ⟨j,old,len,room⟩ := ih
    change Collect.move C w = .inr req at go
    change ∃ j, C.Reached j (resume fill c k C w y).value.localState ∧
      j+(resume fill c k C w y).value.left = q ∧ (resume fill c k C w y).value.keys.length ≤ base.length+i+1
    rcases w with ⟨a,_|x,l,s⟩
    · cases a with
      | zero => contradiction
      | succ a =>
        change (C.move s).value = .inr req at go
        simp only [resume,go,forward]
        change j+(a+1) = q at len
        exact ⟨j+1,.after old go _,by omega,room.trans (Nat.le_succ _)⟩
    · exact ⟨j,old,len,(Collect.size _ _).trans (Nat.succ_le_succ room)⟩

theorem billed (orig : C.Within q u) (seen : (machine fill c k C q base).Reached d t)
    (y : Response U P n) :
    (C.move t.localState).steps ≤ u ∧ (resume fill c k C t y).steps ≤ u+1 := by
  obtain ⟨j,old,len,_⟩ := reached seen
  refine ⟨orig.move j _ old (by omega),?_⟩
  rcases t with ⟨a,_|x,l,s⟩
  · cases a with
    | zero => exact Nat.le_add_left _ _
    | succ a =>
      change j+(a+1) = q at len
      simp only [resume]
      cases go : (C.move s).value with
      | inl b => exact Nat.le_add_left _ _
      | inr r =>
        exact (orig.resume j s r old (by omega) go _).trans (Nat.le_succ _)
  · exact Nat.le_add_left _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
