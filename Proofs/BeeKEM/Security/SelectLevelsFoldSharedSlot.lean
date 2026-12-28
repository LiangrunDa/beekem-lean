module

public import Proofs.BeeKEM.Security.SelectLevelsFoldColumnAll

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

def position (c : Target.Selectors m q) : Location q := fun z ↦ (c z).2.2.1

def restrict (c : Target.Selectors m q) (J : Regions m d) : Regions m d :=
  fun z l t ↦ J z l t ∧ Target.At (c z) 0 t.log

theorem exact_slot (atLog : Target.At (c z) 0 t.log) (hit : Screen.Accept k i.val t) :
    i = position c z := by
  obtain ⟨_,_,ask⟩ := hit.2.1
  exact Fin.ext (Nat.succ.inj (atLog.index ask).2.2)

theorem narrow (c : Target.Selectors m q) (ok : Fixed H s I J u) :
    Fixed H s (position c) (restrict c J) u := by
  constructor
  · rintro z l t ⟨h,atLog⟩
    have old := ok.1 z l t h
    rwa [← exact_slot atLog old.2.1]
  rintro z l r ne ⟨t,p,log⟩ ⟨a,y,_⟩
  have eq := exact_slot log (ok.1 z l t p).2.1
  obtain ⟨x,out,j,v,h₁,h₂⟩ := ok.2 z l r ne ⟨t,p⟩ ⟨a,y⟩
  rw [← eq]
  exact ⟨x,out,j,v,fun _ h ↦ h₁ _ h.1,fun _ h ↦ h₂ _ h.1⟩

theorem move {l : Label d} (atLog : Target.At (c z) 0 t.log)
    (yes : someSlot (require I J l) z k t) :
    I z = position c z ∧ someSlot (require (position c) (restrict c J) l) z k t := by
  obtain ⟨i,hit,eq,h⟩ := yes
  exact ⟨eq.symm.trans (exact_slot atLog hit),i,hit,exact_slot atLog hit,h,atLog⟩

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
