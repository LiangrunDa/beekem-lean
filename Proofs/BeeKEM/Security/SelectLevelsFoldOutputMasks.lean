module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOutputIff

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace Sparse

open Attention (Law)
open Transfer.Output (Trials Thin FlexLimit RawLimit)
open Concentration

def masks (m q : Nat → Nat) : Transfer.Output.Trials m where
  Item z := Mask (m z) (q z)
  hit z k F t := ∀ i : Slot (q z), Screen.Marked i.val t →
    Covers F (Varying.positive q z) k i t

theorem hit_iff {d : Target.Selectors m q} {t : Transcript (User (m z))}
    (one : Target.At (d z) 0 t.log) (mark : Screen.Marked (d z).2.2.1.val t)
    (F : Mask (m z) (q z)) :
    (masks m q).hit z k F t ↔ Covers F (Varying.positive q z) k (d z).2.2.1 t := by
  refine ⟨fun all ↦ all _ mark,fun ok i ask ↦ ?_⟩
  obtain ⟨_,_,hit⟩ := ask.1
  have slot : i = (d z).2.2.1 := Fin.ext (Nat.succ.inj (one.index hit).2.2)
  rw [slot]
  exact ok

variable (pm : PolyBound m) (pq : PolyBound q)

theorem miss_all (D : Book m q) {t : Transcript (User (m z))}
    (missed : Transfer.excluded (condition pq (rules pm pq (D.rules pq))) z k t) :
    miss (fun t ↦ t.guess = true) ((masks m q).hit z k) (D.mask z) t := by
  refine ⟨missed.1.2,?_⟩
  rw [excluded] at missed
  obtain ⟨i,hit,no⟩ := missed
  obtain ⟨p,_,_,bad⟩ := (uncovered_iff (D.rules pq) i t).mp no
  intro a good
  exact bad ⟨a,good i hit.2⟩

theorem select (W : Law m) (w : Schedule q) (a b : Nat) :
    ∃ D : Book m q, D.size = (fun z ↦ 2*z^(a*b+b)+1) ∧
      Thin (masks m q) w W a b (condition pq (rules pm pq (D.rules pq))) := by
  have all (z : Nat) : Nonempty ((masks m q).Item z) :=
    ⟨(⟨fun _ ↦ false,fun _ ↦ false⟩ : Mask (m z) (q z))⟩
  choose C low using fun z ↦ (W z (w.win z)).exhaust (fun t ↦ t.guess = true)
    ((masks m q).hit z (w.win z)) (z^(a*b+b))
  let D : Book m q := ⟨_,((PolyBound.const 2).mul (Limit.power (a*b+b))).add (PolyBound.const 1),C⟩
  refine ⟨D,rfl,fun z j ↦ ?_⟩
  rw [← Nat.cast_pow]
  refine (mul_le_mul_right ((W z _).mono ?_) _).trans (low z j)
  exact fun t hit ↦ ⟨miss_all pm pq D hit.1,hit.2⟩

end Sparse

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
