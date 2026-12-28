module

public import Proofs.BeeKEM.Security.PhaseLearningColorRelay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Relay

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Site Spread)
open HeldOut (Trace)
open Greedy (Serves)

variable {m q B W n k r : Nat} {F : Feature m q W} {v : Fin n → Trace m}
    {pool : Set (Trace m)} {D : Online m q B} {i : Fin B} {a b : Fin n}

def ClosedAt (F : Feature m q W) (D : Online m q B) (i : Fin B) (x : Trace m) : Prop :=
  ((D.planWith F.cut).selected i x).Rostered x.dag x.log

def Cover (F : Feature m q W) (k B : Nat) (pool : Set (Trace m)) : Prop :=
  ∃ D : Online m q B, ∀ x ∈ pool,
    (∃ i, Serves F k D i x) ∧ ∀ i, ClosedAt F D i x

theorem Cover.allowed (pos : 0 < B) (ok : Cover F k B pool) :
    Cover F k B (Greedy.allowed pool) := by
  obtain ⟨D,good⟩ := ok
  refine ⟨D,?_⟩
  rintro x (inlier|empty)
  · exact good _ inlier
  exact ⟨⟨⟨0,pos⟩,Joint.empty_valid empty _⟩,fun _ ↦
    (Joint.empty_valid (k := k) empty _).2.1⟩

def bit (D : Online m q B) (i : Fin B) : Site m q → Bool
  | .inl x => D.initial i x
  | .inr (j,xs) => D.read i j xs

theorem bit_of_spread (served : Serves F k D i (v b))
    (all : ∀ a, ClosedAt F D i (v a)) {y : Site m q}
    (hit : (records F v).Spread (records F v).group b y) :
    bit D i y = true := by
  induction hit with
  | target j ask => exact served.1 j ask
  | leaf t _ j x _ edge old => exact (all t j old).1 x edge
  | row t _ j s _ edge old => exact (all t j old).2 s edge

theorem accepts_of_serves (left : Serves F k D i (v a)) (right : Serves F k D i (v b))
    (all : ∀ t, ClosedAt F D i (v t)) : accepts F k v a b = true := by
  apply (accepts_iff a b).mpr
  intro c hit
  apply Labeling.wallet_iff_permitted.mp left.2.2 c
  have yes := bit_of_spread right all hit
  cases c <;> exact yes

theorem Cover.color (ok : Cover F k B pool) (inside : ∀ a, v a ∈ pool) :
    ∃ c : Fin n → Fin B, ∀ a b, edge F k v a b = true → c a ≠ c b := by
  obtain ⟨D,good⟩ := ok
  choose c pass using fun a ↦ (good _ (inside a)).1
  refine ⟨c,?_⟩
  intro a b bad same
  have both : Serves F k D (c a) (v b) := same.symm ▸ pass b
  have closed := fun t ↦ (good _ (inside t)).2 (c a)
  have no := (edge_false (F := F) (v := v) (k := k) a b).mpr
    ⟨accepts_of_serves (pass a) both closed,accepts_of_serves both (pass a) closed⟩
  rw [bad] at no
  contradiction

theorem on (ok : Cover F k (r+1) pool) : Many.On (rule F) k r pool :=
  fun _ _ inside ↦ task ((ok.allowed (Nat.succ_pos _)).color inside)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Relay
