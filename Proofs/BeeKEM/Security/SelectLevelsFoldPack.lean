module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAnchor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Levels.Online.Adaptive.Ordinal (Guess Chart)
open TracePlan (Ordered InitialClear ExtraClear roster)

open Adaptive.Greedy (Repeats)
open Adaptive.Ordinal (seed loss costAt)

def relevant (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m := fun z k t ↦
  1 ≤ k ∧ k ≤ q z+2 ∧ Replay.RealLog (q z) (Varying.positive q z) k t ∧
    p z k t ∧ Screen.Accept k (d z).2.2.1.val t

structure Pack (d : Target.Selectors m q) (p : PublicEvent m) (L : Nat → Nat) (r a : Nat) : Prop where
  full : ∀ z k t, relevant d p z k t → Cuts.Full (Varying.positive q z) k (d z).2.2.1 t
  repeats : ∀ z k, Repeats (L z) (relevant d p z k)
    (fun x t ↦ Policy.Affordable (Cuts.total (Varying.positive q z) k (d z).2.2.1 t)
      (Adaptive.Ordinal.loss (Varying.positive q z) k (d z).2.2.1 x t) r (z^a+1))

namespace Pack

variable {d : Target.Selectors m q} {p : PublicEvent m} {r a : Nat}
    (H : Pack d p L r a) (pl : PolyBound L) (pm : PolyBound m) (pq : PolyBound q)

def matchAt {n u b : Nat} (i : Slot n) (pos : 0 < u) (k r v : Nat) (D : Guess b n)
    (t : Transcript (User b)) :=
  Policy.Affordable (Cuts.total pos k i t) (D.budget pos k i t) r v

include H in
theorem select (z k : Nat) :
    ∃ G : Fin (L z) → Guess (m z) (q z),
      ∀ t, relevant d p z k t → ∃ w,
        matchAt (d z).2.2.1 (Varying.positive q z) k r (z^a+1) (G w) t := by
  let i := (d z).2.2.1
  let hh := Varying.positive q z
  let ok := matchAt i hh k r (z^a+1) (b := m z)
  have short : Repeats (L z) (relevant d p z k) (fun x ↦ ok (seed hh i x)) := by
    intro xs all
    obtain ⟨u,v,lt,cheap⟩ := H.repeats z k xs all
    have ⟨_,_,run,_,hit⟩ := all u
    refine ⟨u,v,lt,?_⟩
    dsimp only [ok,matchAt,i,hh]
    rw [Adaptive.Ordinal.budget_seed run hit]
    exact cheap
  obtain ⟨G,_,used⟩ := Adaptive.Greedy.choose (ok := ok) (f := seed hh i)
    ⟨fun _ ↦ false,fun _ ↦ 0⟩ short
  exact ⟨G,used⟩

noncomputable def plans (H : Pack d p L r a) (pl : PolyBound L) : Plans m q where
  size := L
  poly := pl
  entry z k := Classical.choose (H.select z k)

theorem active : RealSub q p ((H.plans pl).active d r a) := by
  intro z k pos le t run yes hit
  have good : relevant d p z k t := ⟨pos,le,run,yes,hit⟩
  have clear := (run.full_roster hit).mp (H.full z k t good)
  exact ⟨clear.1,clear.2,Classical.choose_spec (H.select z k) t good⟩

theorem near : RealSub q p (((H.plans pl).rules pm pq).near d r a) :=
  fun z k pos le t run yes ↦ (H.plans pl).active_sub pm pq d r a z k pos le t run
    (H.active pl z k pos le t run yes)

end Pack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
