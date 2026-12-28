module

public import Proofs.BeeKEM.PPT.Frontier.PoolFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Window
open VisibleRoute.Secret (reply player adapt)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Paths

variable {U R Ω S : Type} {m n j k q : Nat} {P : Suite}

abbrev Script (U R : Type) := List (Request U × R)

def Follows : Strategy U R → Script U R → Bool → Prop
  | .stop g, [], b => g = b
  | .ask r next, (s,y) :: t, b => r = s ∧ Follows (next y) t b
  | _, _, _ => False

open Classical in
noncomputable def count (A : Fin n → Strategy U R) (t : Script U R) (b : Bool) : Nat :=
  (Finset.univ.filter (fun a ↦ Follows (A a) t b)).card

theorem length {s : Strategy U R} {t : Script U R} {b : Bool}
    (lim : s.Within q) (hit : Follows s t b) : t.length ≤ q := by
  induction t generalizing s q with
  | nil => exact Nat.zero_le _
  | cons p t ih =>
    cases s with
    | stop => cases hit
    | ask r next =>
      cases q with
      | zero => contradiction
      | succ q => exact Nat.succ_le_succ (ih (lim p.2) hit.2)

variable (G : Game U Ω S R) (k : Nat) (ω : Ω) (w : Nat → Bool)

def trace (j : Nat) (s : S) : Strategy U R → Script U R × Bool
  | .stop g => ([],g)
  | .ask r next =>
    let a := G.call k ω s r (if r.cost = 0 then none else some (w j))
    let t := trace (j+r.cost) a.state (next a.reply)
    ((r,a.reply)::t.1,t.2)

theorem follows_trace (j : Nat) (s : S) (x : Strategy U R) :
    Follows x (trace G k ω w j s x).1 (trace G k ω w j s x).2 := by
  induction x generalizing j s with
  | stop => exact rfl
  | ask _ _ ih => exact ⟨rfl,ih _ _ _⟩

theorem trace_agree (j : Nat) (s : S) (x y : Strategy U R)
    (hit : Follows y (trace G k ω w j s x).1 (trace G k ω w j s x).2) :
    trace G k ω w j s y = trace G k ω w j s x ∧
      G.execute k ω w j s y = G.execute k ω w j s x := by
  induction x generalizing j s y with
  | stop b =>
    cases y with
    | stop d =>
      change d = b at hit
      rw [hit]
      exact ⟨rfl,rfl⟩
    | ask => cases hit
  | ask r next ih =>
    cases y with
    | stop => cases hit
    | ask u f =>
      have eq : u = r := hit.1
      subst u
      let a := G.call k ω s r (if r.cost = 0 then none else some (w j))
      obtain ⟨tr,out⟩ := ih a.reply (j+r.cost) a.state (f a.reply) hit.2
      simp only [trace,Game.execute,a] at tr out ⊢
      rw [tr,out]
      exact ⟨rfl,rfl⟩

theorem trace_iff (j : Nat) (s : S) (x y : Strategy U R) :
    trace G k ω w j s y = trace G k ω w j s x ↔
      Follows y (trace G k ω w j s x).1 (trace G k ω w j s x).2 := by
  constructor
  · intro eq
    rw [← eq]
    exact follows_trace G k ω w j s y
  exact fun hit ↦ (trace_agree G k ω w j s x y hit).1

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
