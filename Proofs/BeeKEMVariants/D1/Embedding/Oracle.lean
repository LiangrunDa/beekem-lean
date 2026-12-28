module

public import Proofs.BeeKEMVariants.D1.Embedding.OneBox

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Embedding
open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

variable {B : ℕ} {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
variable {A : Type} (L : Program B (P z).PK (P z).SK (Bits (bits z)) A)

/-- The first tape carries the receiving key. The selected sender on
the second tape can depend on the first via the full interactive run. -/
structure LocalTest (B : ℕ) (P : ℕ → Suite) (bits : ℕ → ℕ) (z : ℕ) (Ω : Type) where
  q : Fin B
  side : Bool
  locate : Ω → Work P bits z B → Fin B
  finish : Rule → Ω → Work P bits z B → Work P bits z B → ℝ

variable {Ω : Type} (D : LocalTest B P bits z Ω)

abbrev Pool (B : ℕ) (Ω : Type) := Ω × Draws S z B × Draws S z B

def context : Edge.Context (P z) (bits z) (Pool S z B Ω) (Ω × Work P bits z B × Work P bits z B)
    where
  prepare p w := (w.1,supply z (draw S z w.2.1) D.q p,draw S z w.2.2)
  message v := payload S z L (D.locate v.1 v.2.1) v.2.2
  finish _ v t u :=
    D.finish (low D.side) v.1 v.2.1 (inject z v.2.2 (D.locate v.1 v.2.1) D.side t u)

def hide : Prop := ∀ (s : Rule) (w : Ω) (x : Draws S z B) k y,
    D.finish s w (draw S z (putKey D.q x k)) y =
      D.finish s w (supply z (draw S z x) D.q (KeyLaw.generate S z k).1) y

def patch : Prop := ∀ (real : Bool) (w : Ω) (x : Work P bits z B) (y : Draws S z B) t u,
    let b := D.locate w x
    let m := payload S z L b (draw S z y)
    D.finish (mode D.side real) w x (draw S z (putTemp b D.side y (t,u))) =
      D.finish (low D.side) w x (inject z (draw S z y) b D.side (KeyLaw.generate S z t).1
        (datum S z real (x D.q).pair.1 m t u))

theorem at_local (check : patch S z L D) (real : Bool) (p : (P z).PK)
    (w : Ω) (x : Draws S z B) :
    (𝔼 y : Draws S z B, D.finish (mode D.side real) w
      (supply z (draw S z x) D.q p) (draw S z y)) =
    𝔼 y : Draws S z B, Edge.atState S z (context S z L D) real p
      ((context S z L D).prepare p (w,x,y)) := by
  let u := supply z (draw S z x) D.q p
  rw [temp_mean (D.locate w u) D.side]
  refine expect_congr rfl fun y _ ↦ expect_congr rfl fun t _ ↦ ?_
  have hp : (u D.q).pair.1 = p := by simp [u,supply]
  have each (m : Bits (bits z)) := check real w u y t m
  dsimp only at each
  refine Eq.trans (expect_congr rfl fun m _ ↦ each m) ?_
  simp only [hp]
  cases real
  · rfl
  simp only [datum,↓reduceIte,Fintype.expect_const]
  rfl

variable [Fintype Ω]

-- Two independent draws expand to a product containing dependent function types.
set_option synthInstance.maxSize 1024

def accept (real : Bool) : ℝ :=
  𝔼 w : Ω, 𝔼 x : Draws S z B, 𝔼 y : Draws S z B,
    D.finish (mode D.side real) w (draw S z x) (draw S z y)

private theorem assemble {K W : Type} [Fintype K] [Fintype W] [Nonempty K]
    (q : Fin B) (f : Ω → Bank B K W → Bank B K W → ℝ)
    (h : K → Ω × Bank B K W × Bank B K W → ℝ)
    (eq : ∀ k w x, (𝔼 y, f w (putKey q x k) y) = 𝔼 y, h k (w,x,y)) :
    (𝔼 w, 𝔼 x, 𝔼 y, f w x y) = 𝔼 k, 𝔼 z, h k z := by
  have loc (w : Ω) : (𝔼 x, 𝔼 y, f w x y) = 𝔼 k, 𝔼 x, 𝔼 y, f w (putKey q x k) y :=
    key_mean q _
  simp only [loc,eq,uniform_product]
  exact expect_comm _ _ _

theorem accept_eq (hidden : hide S z D) (check : patch S z L D) (real : Bool) :
    accept S z D real = Edge.experiment S z (context S z L D) real := by
  have prod : (inferInstance : Fintype (Pool S z B Ω)) =
      @instFintypeProd Ω (Draws S z B × Draws S z B) _
        (@instFintypeProd (Draws S z B) (Draws S z B) _ _) := Subsingleton.elim _ _
  unfold accept Edge.experiment
  dsimp only [inferInstance] at prod
  rw [prod]
  refine assemble D.q (fun w x y ↦ D.finish (mode D.side real) w (draw S z x) (draw S z y))
    (fun k v ↦ Edge.atState S z (context S z L D) real (KeyLaw.generate S z k).1
      ((context S z L D).prepare (KeyLaw.generate S z k).1 v)) ?_
  intro k w x
  refine Eq.trans (expect_congr rfl fun y _ ↦ hidden _ w x k (draw S z y)) ?_
  exact at_local S z L D check real _ w x

theorem single_input (hidden : hide S z D) (check : patch S z L D) :
    accept S z D true - accept S z D false =
      rate S z true (Edge.test S z (context S z L D)) -
      rate S z false (Edge.test S z (context S z L D)) := by
  rw [accept_eq S z L D hidden check,accept_eq S z L D hidden check,Edge.signed]

end BeeKEMVariants.Dynamic.Embedding
end
