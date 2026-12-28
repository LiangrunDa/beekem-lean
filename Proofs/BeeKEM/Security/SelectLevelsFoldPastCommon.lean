module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPastCost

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

theorem common {U : Suite} {n : Nat} {Ω : Type} (w : Schedule q)
    (G : Data (User (m z)) Ω U n) (f : Transform Ω n) (B : Ω → Player U n (m z))
    (d : Target.Selectors m q) (bit : Bool) (ω : Coins Ω (Bits n))
    (before : Target.Before (d z) (B ω.1)) :
    let t := Endpoint.run G f B (w.win z) bit ω
    Many.someSlot u z (w.win z) t → Many.someSlot v z (w.win z) t →
      Many.someSlot (meet u v) z (w.win z) t := by
  rintro t ⟨i,left,yes⟩ ⟨j,right,ok⟩
  have one := before.run G f (w.win z) ω (fun _ ↦ bit)
  obtain ⟨_,_,ask⟩ := left.2.1
  obtain ⟨_,_,see⟩ := right.2.1
  have eq : i = j := Fin.ext (Nat.succ.inj
    ((one.index ask).2.2.trans (one.index see).2.2.symm))
  exact ⟨i,left,yes,eq.symm ▸ ok⟩

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {w : Schedule q}

theorem flex_both {C : FlexCase P bits m q}
    (left : Many.Isolated.FlexYes hh S w u C.player)
    (right : Many.Isolated.FlexYes hh S w v C.player) :
    Many.Isolated.FlexYes hh S w (meet u v) C.player := by
  intro z j bit ω t ht
  exact common w (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer C.player j.val z (Derived.tags x))
    C.d bit ω (C.before z j.val (Derived.tags ω.1)) (left z j bit ω ht) (right z j bit ω ht)

theorem raw_both {C : RawCase P bits m q}
    (left : Many.Isolated.RawYes hh S w u C.player)
    (right : Many.Isolated.RawYes hh S w v C.player) :
    Many.Isolated.RawYes hh S w (meet u v) C.player := by
  intro z j bit ω t ht
  exact common w (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged (fun _ ↦ rawPlayer q C.player j.val z)
    C.d bit ω (C.before z j.val) (left z j bit ω ht) (right z j bit ω ht)

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
