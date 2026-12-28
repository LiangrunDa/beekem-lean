module

public import Proofs.BeeKEM.Security.SelectLevelsFoldColumnRare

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

variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) (X : Trial m q N d)

noncomputable def check (l : Label d) : Spot.Test m q :=
  Leaf.test pm pq pn (X.cell l)

theorem endpoint {U : Suite} {n h : Nat} (l : Label d)
    (G : Data (User (m z)) (Draw U (m z) (q z) h) U n)
    (f : Transform (Draw U (m z) (q z) h) n)
    (B : Draw U (m z) (q z) h → Player U n (m z))
    (bit : Bool) (ω : Coins (Draw U (m z) (q z) h) (Bits n)) :
    let t := Endpoint.run G f (fun x ↦ EndFilter.wrap ((check pm pq pn X l).run z (X.s.win z)) (B x))
      (X.s.win z) bit ω
    Timing.Actual t.dag t.log → t.guess = true → region X z l t := by
  rw [EndFilter.run_filter]
  intro t log yes
  obtain ⟨eq,pass⟩ := EndFilter.kept _ _ yes
  rw [show t = _ from eq]
  exact (Leaf.test_iff pm pq pn _ _ _ _ (eq ▸ log)).mp ⟨eq ▸ yes,pass⟩

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}

noncomputable def flex (T : Tagged P bits m q σ r) (l : Label d) :=
  FinalTests.tagged (check pm pq pn X l) X.s.win T

theorem flex_yes (ok : Fits X H v) (T : Tagged P bits m q σ r) (l : Label d) :
    Isolated.FlexYes hh S X.s (require X.slot (region X) l) (flex pm pq pn X T l) := by
  intro z j bit ω
  simp only [flex,FinalTests.flex_player]
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have pass := endpoint pm pq pn X l G (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer T j.val z (Derived.tags x)) bit ω
  intro yes
  have hit := pass (Timing.actual_derived G _ ω (fun _ ↦ bit) _ (Derived.transform (S.enc z) (S.decode z))) yes
  exact ⟨X.slot z,(((ok z).1 l).2 _ hit).2.1,rfl,hit⟩

noncomputable def raw (A : Phase.Private.Original P bits m σ r) (l : Label d) :=
  FinalTests.original (check pm pq pn X l) X.s.win A

theorem raw_yes (ok : Fits X H v) (A : Phase.Private.Original P bits m σ r) (l : Label d) :
    Isolated.RawYes hh S X.s (require X.slot (region X) l) (raw pm pq pn X A l) := by
  intro z j bit ω
  simp only [raw,FinalTests.raw_player]
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have pass := endpoint pm pq pn X l G Data.unchanged
    (fun _ ↦ rawPlayer q A j.val z) bit ω
  intro yes
  have hit := pass (Timing.actual_derived G _ ω (fun _ ↦ bit) _ Data.unchanged) yes
  exact ⟨X.slot z,(((ok z).1 l).2 _ hit).2.1,rfl,hit⟩

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
