module

public import Proofs.BeeKEM.PPT.Frontier.PathScript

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

abbrev Messages (m : Nat) (P : Suite) (n : Nat) := Response (User m) P n
abbrev History (m : Nat) (P : Suite) (n : Nat) := Script (User m) (Messages m P n)
abbrev Forest (m : Nat) (P : Suite) (n r : Nat) := Fin r → Strategy (User m) (Messages m P n)

variable {r : Nat} {A : Forest m P n r} {fill : P.SK}

inductive Replace (fill : P.SK) : Request (User m) → Messages m P n → Messages m P n → Prop
  | keep (u y) : Replace fill u y y
  | secret (x : User m) (v : Snapshot (User m) P) (dark : VisibleRoute.lit v = false)
      (pk : P.PK) (sk : P.SK) (l : Nat) (pos : 0 < l)
      (shape : v.held = List.replicate l (pk,sk)) :
      Replace fill (.compromise x) (.inl (.snapshot v))
        (.inl (.snapshot {v with held := List.replicate l (pk,fill)}))

def Balanced (fill : P.SK) (A : Forest m P n r) : Prop :=
  ∀ (pre post : History m P n) (u : Request (User m)) y y' b, Replace fill u y y' →
    count A (pre ++ (u,y)::post) b = count A (pre ++ (u,y')::post) b

def Permutes (fill : P.SK) (A : Forest m P n r) : Prop :=
  ∀ (pre post : History m P n) (u : Request (User m)) y y' b, Replace fill u y y' →
    ∃ e : Equiv.Perm (Fin r), ∀ j, Follows (A j) (pre ++ (u,y)::post) b ↔
      Follows (A (e j)) (pre ++ (u,y')::post) b

theorem Permutes.balanced (ok : Permutes fill A) : Balanced fill A := by
  classical
  intro pre post u y y' b change
  obtain ⟨e,h⟩ := ok pre post u y y' b change
  unfold count
  refine Finset.card_bij' (fun j _ ↦ e j) (fun j _ ↦ e.symm j) ?_ ?_
    (fun j _ ↦ e.symm_apply_apply j) (fun j _ ↦ e.apply_symm_apply j)
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and,h]
    exact fun _ ↦ id
  intro j good
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at good ⊢
  exact (h _).mpr (by rwa [e.apply_symm_apply])

def edit (fill : P.SK) (a : Nat) : Nat → History m P n → History m P n
  | _, [] => []
  | d, (u,y)::t => (u,reply fill a d u y)::edit fill a (d+1) t

def Admissible (fill : P.SK) (a : Nat) : Nat → History m P n → Prop
  | _, [] => True
  | d, (u,y)::t => Replace fill u y (reply fill a d u y) ∧ Admissible fill a (d+1) t

theorem follows_edit (fill : P.SK) (a : Nat) (d : Nat)
    (s : Strategy (User m) (Messages m P n)) (t : History m P n) (b : Bool) :
    Follows (adapt fill a d s) t b ↔ Follows s (edit fill a d t) b := by
  induction t generalizing s d with
  | nil => cases s <;> rfl
  | cons p t ih =>
    obtain ⟨u,y⟩ := p
    cases s with
    | stop => rfl
    | ask v next =>
      simp only [adapt,edit,Follows]
      apply and_congr_right
      rintro rfl
      exact ih ..

theorem Balanced.edit_count {a d : Nat} {t : History m P n}
    (ok : Balanced fill A) (good : Admissible fill a d t) (pre : History m P n) (b : Bool) :
    count A (pre ++ t) b = count A (pre ++ edit fill a d t) b := by
  induction t generalizing d pre with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨u,y⟩ := p
    have step := ok pre t u _ _ b good.1
    refine step.trans ?_
    simpa only [List.append_assoc,List.singleton_append,edit] using
      ih good.2 (pre ++ [(u,reply fill a d u y)])

theorem Balanced.equate {a d : Nat} {t : History m P n}
    (ok : Balanced fill A) (good : Admissible fill a d t) (b : Bool) :
    count (fun j ↦ adapt fill a d (A j)) t b = count A t b := by
  classical
  refine Eq.trans ?_ (ok.edit_count good [] b).symm
  simp only [count,List.nil_append]
  exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ follows_edit fill a d (A j) t b)

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
