module

public import Proofs.BeeKEM.Security.SelectLevelsReserveBegin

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

open Collect (Bag learn cached charge)

variable {xs : List U} {B : Bag P → Actor U (Response U P n) σ}

def valid (B : Bag P → Actor U (Response U P n) σ) (L t : Nat) : Begin U P n σ → Prop
  | .inl (_,rest,l,_) => rest.length+1+t = L ∧ l.length ≤ t
  | .inr (l,s) => l.length ≤ L ∧ ∃ i, (B l).Reached i s ∧ t = L+i

theorem valid_booting {L t : Nat} (y : Response U P n) (l : Bag P) (ys : List U)
    (room : l.length ≤ t) (len : ys.length+t=L) :
    valid B L t (booting B y l ys).value := by
  cases ys with
  | nil =>
    simp only [List.length_nil,Nat.zero_add] at len
    exact ⟨by omega,0,.start y,by omega⟩
  | cons x ys => exact ⟨len,room⟩

theorem valid_reached {t : Nat} {s : Begin U P n σ} (seen : (beginMachine xs B).Reached t s) :
    valid B xs.length t s := by
  induction seen with
  | start y => exact valid_booting y [] xs (Nat.le_refl 0) rfl
  | @after i s r _ go y ih =>
    rcases s with ⟨_,rest,l,hello⟩|⟨l,s⟩
    · obtain ⟨len,room⟩ := ih
      exact valid_booting hello (learn l y) rest
        ((Collect.size _ _).trans (Nat.succ_le_succ room)) (by omega)
    obtain ⟨len,j,seen,eq⟩ := ih
    exact ⟨len,j+1,.after seen go y,by omega⟩

def startPrice (L u : Nat) := u+L+40

theorem startPrice_poly {L u : Nat → Nat} (pL : PolyBound L) (pu : PolyBound u) :
    PolyBound (fun z ↦ startPrice (L z) (u z)) :=
  (pu.add pL).add (PolyBound.const 40)

theorem prefix_cost (orig : ∀ l, List.length l ≤ xs.length → (B l).Within q u) :
    (beginMachine xs B).Within (xs.length+q) (startPrice xs.length u) := by
  have cost (y : Response U P n) (l : Bag P) (ys : List U) (le : l.length ≤ xs.length) :
      (booting B y l ys).steps ≤ u+6 := by
    cases ys with
    | nil => exact Nat.add_le_add_right ((orig l le).boot y) _
    | cons => exact Nat.le_add_left _ _
  unfold startPrice
  constructor
  · intro y
    have h := cost y [] xs (Nat.zero_le _)
    simp only [beginMachine]
    omega
  · intro i s seen room
    have h := valid_reached seen
    rcases s with ⟨x,rest,l,hello⟩|⟨l,s⟩
    · simp only [beginMachine]
      omega
    obtain ⟨len,j,prior,eq⟩ := h
    have bound := (orig l len).move _ _ prior (by omega)
    simp only [beginMachine]
    omega
  intro i s r seen room go y
  have h := valid_reached seen
  rcases s with ⟨x,rest,l,hello⟩|⟨l,s⟩
  · obtain ⟨len,le⟩ := h
    have bound := cost hello (learn l y) rest ((Collect.size _ _).trans (by omega))
    simp only [beginMachine]
    omega
  obtain ⟨len,j,prior,eq⟩ := h
  have bound := (orig l len).resume _ _ r prior (by omega) go y
  simp only [beginMachine]
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
