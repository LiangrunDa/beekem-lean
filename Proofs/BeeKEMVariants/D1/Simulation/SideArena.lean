module

public import Proofs.BeeKEMVariants.D1.Simulation.SideGame
public import Proofs.BeeKEMVariants.D1.Simulation.SideUniform

@[expose] public section

namespace BeeKEMVariants.Dynamic.Side

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open PPT PPT.Frontier PPT.Frontier.Fields
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r s : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A : ℕ → Type}

noncomputable section

abbrev Clock (bits q : ℕ → ℕ) (z : ℕ) := Fin (D1Bounds.Q q z) → Bits (bits z)
abbrev Supply (S : Setup P bits) (q m : ℕ → ℕ) (z : ℕ) :=
  Embedding.Draws S z (D1Bounds.B q m z)
abbrev Samples (S : Setup P bits) (q m r s : ℕ → ℕ) (z : ℕ) :=
  Bits (r z) × Clock bits q z × (Bits (s z) × Supply S q m z)

def repack (a b : ℕ) (K X : Type) :
    (Bits a × K × (Bits b × X)) ≃ (Bits (a+b) × K × X) where
  toFun o := ((Product.cut a b).symm (o.1,o.2.2.1),o.2.1,o.2.2.2)
  invFun o := ((Product.cut a b o.1).1,o.2.1,(Product.cut a b o.1).2,o.2.2)
  left_inv := by rintro ⟨u,k,v,x⟩; simp
  right_inv := by rintro ⟨t,k,x⟩; simp

def session (p : Inputs S W m q r) (f : Feed) (s : ℕ → ℕ) (z : ℕ)
    (_ : Bits (r z)) (y : Bits (s z) × Supply S q m z) :=
  extend (m := m) S W f z (List.ofFn y.1)
    (Play.external (Q := D1Bounds.Q q z) p z (Stage.anchorAt m z) y.2)

def game (p : Inputs S W m q r) (f : Feed) (s : ℕ → ℕ) (z : ℕ) :=
  Play.Tape.game (session p f s z) (fun h ↦ h.1.idx.state.hist.dag)

def law (_ : Inputs S W m q r) (s : ℕ → ℕ) (z : ℕ) :=
  Play.Tape.law (Bits (r z)) (Clock bits q z) (Bits (s z) × Supply S q m z)

def player (V : Family P bits m r A) (q : ℕ → ℕ) (z : ℕ) :=
  Play.Tape.player (fun u ↦ (V z u).player (D1Bounds.Q q z))

theorem ordinary_run (p : Inputs S W m q r) (C : D1Port.Family P bits m r A)
    (z k : ℕ) (w : ℕ → Bool) (u : Bits (r z)) (g : Clock bits q z) (X : Supply S q m z) :
    (D1.game p z).run (D1.player (q := q) C z) k w (u,g,X) =
      (Play.external (Q := D1Bounds.Q q z) p z (Stage.anchorAt m z) X).run
        (Play.player (C z u) (D1Bounds.Q q z)) k w g :=
  Play.Tape.run_eq (Play.diagramAt (Ω := Bits (r z)) p z (Stage.anchorAt m z) (D1Bounds.Q q z))
    (fun h ↦ h.idx.state.hist.dag) (fun _ _ ↦ rfl)
    (Play.strategy z (D1Bounds.Q q z) (C z)) k w u g X

theorem external_eq (p : Inputs S W m q r) (hs : ComputableInPolyTime s encUnary encUnary)
    (z : ℕ) (X : Supply S q m z) :
    Play.external (Q := D1Bounds.Q q z) (inputs p hs) z (Stage.anchorAt m z) X =
      Play.external (Q := D1Bounds.Q q z) p z (Stage.anchorAt m z) X := by
  have bad_eq (k : ℕ) :
      Recover.bad (Q := D1Bounds.Q q z) (M := D1Bounds.M m z) (inputs p hs) z k =
        Recover.bad (Q := D1Bounds.Q q z) (M := D1Bounds.M m z) p z k := by
    funext d x
    apply Bool.eq_iff_iff.mpr
    rw [Recover.bad_iff,Recover.bad_iff]
    apply not_congr
    constructor <;> intro h <;> exact ⟨h.received,h.value,h.sender⟩
  have ord (k : ℕ) :
      Play.ordinary (Q := D1Bounds.Q q z) (M := D1Bounds.M m z) (inputs p hs) z X k =
        Play.ordinary (Q := D1Bounds.Q q z) (M := D1Bounds.M m z) p z X k := by
    simp only [Play.ordinary,bad_eq]
  simp only [Play.external,ord]

theorem run_eq (p : Inputs S W m q r) (hs : ComputableInPolyTime s encUnary encUnary)
    (f : Feed) (V : Family P bits m r A) (z k : ℕ) (w : ℕ → Bool) (o : Samples S q m r s z) :
    (game p f s z).run (player V q z) k w o =
      (D1.game (inputs p hs) z).run (D1.player (q := q) (composite S W f s V) z) k w
        (repack (r z) (s z) _ _ o) := by
  rcases o with ⟨u,g,v,X⟩
  rw [game,player,Play.Tape.run_eq (session p f s z)
    (fun h ↦ h.1.idx.state.hist.dag) (fun _ _ ↦ rfl)]
  simp only [repack,Equiv.coe_fn_mk]
  refine Eq.trans ?_ (ordinary_run (inputs p hs) (composite S W f s V) z k w
    ((Product.cut (r z) (s z)).symm (u,v)) g X).symm
  simp only [composite,Equiv.apply_symm_apply,external_eq p hs z X]
  exact run S W f z (List.ofFn v)
    (Play.external (Q := D1Bounds.Q q z) p z (Stage.anchorAt m z) X)
    (V z u) k g w (D1Bounds.Q q z) rfl

end

end BeeKEMVariants.Dynamic.Side
