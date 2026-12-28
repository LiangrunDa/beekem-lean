module

public import Proofs.BeeKEM.PPT.Frontier.PathBalance
public import Proofs.BeeKEM.PPT.Frontier.PathMix

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open VisibleRoute.Secret (reply player adapt)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Paths

variable {U R Ω S : Type} {m n j k q : Nat} {P : Suite}

abbrev Decision (m : Nat) := Bool ⊕ Request (User m)

def decideAt : Strategy U R → Bool ⊕ Request U
  | .stop b => .inl b
  | .ask u _ => .inr u

def nextAt : Strategy U R → R → Strategy U R
  | .stop b, _ => .stop b
  | .ask _ f, y => f y

variable {r : Nat} {fill : P.SK} {A X Y : Forest m P n r} {s t : Finset (Fin r)}

noncomputable def chooseAt (s : Finset (Fin r)) (X : Forest m P n r) (u : Request (User m)) :=
  fiber s (decideAt ∘ X) (Sum.inr u)

def advance (X : Forest m P n r) (y : Messages m P n) : Forest m P n r :=
  fun i ↦ nextAt (X i) y

inductive Paired (fill : P.SK) (A : Forest m P n r) :
    Nat → Finset (Fin r) → Forest m P n r → Finset (Fin r) → Forest m P n r → Prop
  | start : Paired fill A 0 Finset.univ A Finset.univ A
  | ask {d s X t Y u y y'} : Paired fill A d s X t Y → Replace fill u y y' →
      Paired fill A (d+1) (chooseAt s X u) (advance X y) (chooseAt t Y u) (advance Y y')

def CloseActions (fill : P.SK) (A : Forest m P n r) (ε : ℝ) : Prop :=
  ∀ d s X t Y, Paired fill A d s X t Y → s.Nonempty → t.Nonempty →
    ∀ h : Decision m → ℝ, (∀ c, h c ∈ Set.Icc (0:ℝ) 1) →
      |avg s (h ∘ (decideAt ∘ X)) - avg t (h ∘ (decideAt ∘ Y))| ≤ ε

open Classical in
theorem mem_at {γ : Type} {s : Finset (Fin r)} {x : Fin r → γ} {u : γ} {i : Fin r} :
    i ∈ fiber s x u ↔ i ∈ s ∧ x i = u := Finset.mem_filter

theorem chooseAt_iff {u : Request (User m)} {i : Fin r} : i ∈ chooseAt s X u ↔
    i ∈ s ∧ decideAt (X i) = .inr u := by
  exact mem_at (s := s) (x := decideAt ∘ X)

theorem remaining {u : Request (User m)} (y : Messages m P n)
    (lim : ∀ i ∈ s, (X i).Within (q+1)) :
    ∀ i ∈ chooseAt s X u, (advance X y i).Within q := by
  intro i mem
  obtain ⟨is,move⟩ := chooseAt_iff.mp mem
  have within := lim i is
  unfold advance
  cases e : X i with
  | stop b => simp [e,decideAt] at move
  | ask _ f =>
    rw [e] at within
    exact within y

theorem no_ask {u : Request (User m)}
    (lim : ∀ i ∈ s, (X i).Within 0) (live : (chooseAt s X u).Nonempty) : False := by
  obtain ⟨i,mem⟩ := live
  obtain ⟨is,move⟩ := chooseAt_iff.mp mem
  have within := lim i is
  cases e : X i with
  | stop => simp [e,decideAt] at move
  | ask =>
    rw [e] at within
    exact within

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
