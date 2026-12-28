module

public import Proofs.BeeKEMVariants.D1.Simulation.SideWalk
public import Proofs.BeeKEMVariants.D1.Simulation.SideSecurity
public import Proofs.BeeKEMVariants.D1.Simulation.SideOriginal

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

variable (p : Inputs S W m q r) (hs : ComputableInPolyTime s encUnary encUnary)
    {f : Feed} {V : Family P bits m r A}

noncomputable def used (s : ℕ → ℕ) (f : Feed) (V : Family P bits m r A)
    (z k : ℕ) (w : ℕ → Bool) (o : Samples S q m r s z) : ℕ :=
  usage S W f z (List.ofFn o.2.2.1)
    (Play.external (Q := D1Bounds.Q q z) p z (Stage.anchorAt m z) o.2.2.2)
    k o.2.1 w ((V z o.1).player (D1Bounds.Q q z))

def Actual (s : ℕ → ℕ) (f : Feed) (V : Family P bits m r A) : Prop :=
  f.Time ∧ ∃ b, PolynomiallyBounded b ∧ ∀ z k, 1 ≤ k → ∀ u o,
    used p s f V z k (fun _ ↦ u) o ≤ b z

theorem limited_run (z k : ℕ) (w : ℕ → Bool) (o : Samples S q m r s z)
    {c d : ℕ} (h : used p s f V z k w o ≤ place c d z) :
    (game p (cap c d f) s z).run (player V q z) k w o =
      (game p f s z).run (player V q z) k w o := by
  rcases o with ⟨u,g,v,X⟩
  rw [game,game,player,Play.Tape.run_eq (session p (cap c d f) s z)
    (fun h ↦ h.1.idx.state.hist.dag) (fun _ _ ↦ rfl),
    Play.Tape.run_eq (session p f s z)
      (fun h ↦ h.1.idx.state.hist.dag) (fun _ _ ↦ rfl)]
  exact cap_run S W f z (List.ofFn v)
    (Play.external (Q := D1Bounds.Q q z) p z (Stage.anchorAt m z) X)
    k g w c d ((V z u).player (D1Bounds.Q q z)) h

theorem implements (c d : ℕ) (time : f.Time) (ok : Uniform S W m q r V) :
    ∃ a : Machine.Program, ∀ z k w (o : Samples S q m r s z),
      used p s f V z k w o ≤ place c d z →
      (game p f s z).run (player V q z) k w o =
        (D1.game (inputs p hs) z).run
          (D1.player (q := q) (D1Port.family S W m (total r s) a) z)
          k w (repack (r z) (s z) _ _ o) := by
  obtain ⟨a,e⟩ := D1Port.represents
    (uniform p.size.privateBits (cap_fast c d s q time) ok)
  refine ⟨a,fun z k w o h ↦ ?_⟩
  have eq : D1.player (q := q) (D1Port.family S W m (total r s) a) z =
      D1.player (q := q) (composite S W (cap c d f) s V) z :=
    congrArg Play.Tape.player (funext (e z))
  rw [eq]
  exact (limited_run p z k w o h).symm.trans (run_eq p hs (cap c d f) V z k w o)

theorem simulated (hf : Actual p s f V) (ok : Uniform S W m q r V) :
    ∃ a : Machine.Program, ∀ z k, 1 ≤ k → ∀ u (o : Samples S q m r s z),
      (game p f s z).run (player V q z) k (fun _ ↦ u) o =
        (D1.game (inputs p hs) z).run
          (D1.player (q := q) (D1Port.family S W m (total r s) a) z)
          k (fun _ ↦ u) (repack (r z) (s z) _ _ o) := by
  obtain ⟨time,b,poly,bound⟩ := hf
  obtain ⟨c,d,le⟩ := polynomiallyBounded_iff_le.mp poly
  obtain ⟨a,eq⟩ := implements p hs c d time ok
  exact ⟨a,fun z k hk u o ↦ eq z k _ o ((bound z k hk u o).trans (le z))⟩

end BeeKEMVariants.Dynamic.Side
