module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedSlot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

namespace Leaf

variable {N : Nat → Nat}

namespace Pack

open Storage.Branch (literal focus nonempty)
open Finset (univ mem_univ univ_nonempty)

namespace Column

open Isolated (near far)
open Cutoff (vote)

namespace Shared

variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

variable {c : Target.Selectors m q}

theorem transfer (s : Schedule q) (I I' : Location q) (b z n : Nat)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (run : Bool → Ω → Transcript (User (m z)))
    (ok : ∀ bit ω, (run bit ω).guess = true → I z = I' z) (B : Storage.Table (m z) (q z)) :
    Concentration.pair μ run n (touch s I' b z B) ≤ Concentration.pair μ run n (touch s I b z B) := by
  have step (bit : Bool) :
      {ω | touch s I' b z B (run bit ω)} ⊆ {ω | touch s I b z B (run bit ω)} := by
    intro ω h
    change touch s I' b z B (run bit ω) at h
    change touch s I b z B (run bit ω)
    unfold touch
    rw [ok bit ω h.1]
    exact h
  unfold Concentration.pair Registration.active
  split
  · exact le_rfl
  exact add_le_add (measure_mono (step true)) (measure_mono (step false))

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}

theorem flex_move {l : Label d} (before : Target.FlexBefore c T)
    (yes : Isolated.FlexYes hh S s (require I J l) T)
    (z : Nat) (j : Fin (Phase.Private.count r z)) (bit : Bool)
    (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :
    let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
      (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x)) (s.win z) bit ω
    t.guess = true → I z = position c z ∧ someSlot (require (position c) (restrict c J) l) z (s.win z) t := by
  intro t h
  refine move ?_ (yes z j bit ω h)
  exact (before z j.val (Derived.tags ω.1)).run _ _ _ ω (fun _ ↦ bit)

theorem raw_move {l : Label d} (before : Target.RawBefore c A)
    (yes : Isolated.RawYes hh S s (require I J l) A)
    (z : Nat) (j : Fin (Phase.Private.count r z)) (bit : Bool)
    (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :
    let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
      Data.unchanged (fun _ ↦ rawPlayer q A j.val z) (s.win z) bit ω
    t.guess = true → I z = position c z ∧ someSlot (require (position c) (restrict c J) l) z (s.win z) t := by
  intro t h
  refine move ?_ (yes z j bit ω h)
  exact (before z j.val).run _ _ _ ω (fun _ ↦ bit)

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
