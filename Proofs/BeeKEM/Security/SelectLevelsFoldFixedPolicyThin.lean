module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixedPolicyPass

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

namespace FixedPolicy

open Reach (Solo Entry Pool budget budget_poly)
open Attention (Law)
open Folded

open Transfer.Output (Thin)
open Survives.Position (norm)
open Concentration

def trials (m q : Nat → Nat) (b : Nat) : Transfer.Output.Trials m where
  Item z := Pool m q b z
  hit z k X t := ∀ p i : Slot (q z), Screen.Marked i.val (record p.val t) →
    Covers (X.val.policy.atLog (record p.val t)) (Varying.positive q z) k i t

theorem hit_iff {d : Target.Selectors m q} {t : Transcript (User (m z))}
    (one : Target.At (d z) 0 t.log) (mark : Screen.Marked (d z).2.2.1.val t)
    {b : Nat} (c : Pool m q b z) :
    (trials m q b).hit z k c t ↔
      Covers (c.val.policy.atLog (norm t)) (Varying.positive q z) k (d z).2.2.1 t := by
  constructor
  · intro all
    specialize all (d z).2.2.2 (d z).2.2.1
    have eq : record (d z).2.2.2.val t = norm t := by
      simp only [Survives.Position.record,Survives.Position.unchanged one,Survives.Position.norm]
    rw [eq] at all
    exact all mark
  intro ok p i ask
  obtain ⟨_,slot,eq⟩ := Survives.Position.coordinates one ask
  rw [eq,slot]
  exact ok

variable (pm : PolyBound m) (pq : PolyBound q)

theorem select (W : Law m) (w : Schedule q) (a b : Nat) :
    ∃ B : Policies.Rules m q, B.size = (fun z ↦ 2*z^(a*b+b)+1) ∧
      (∀ z k j, (B.read z k j).Within (Reach.budget q b z)) ∧
      Thin (trials m q b) w W a b (condition pq (rules pm pq B)) := by
  have all (z : Nat) : Nonempty ((trials m q b).Item z) := ⟨Reach.empty m q b z⟩
  choose C low using fun z ↦ (W z (w.win z)).exhaust (fun t ↦ t.guess = true)
    ((trials m q b).hit z (w.win z)) (z^(a*b+b))
  let B : Policies.Rules m q := {
    size z := 2*z^(a*b+b)+1
    poly := ((PolyBound.const 2).mul (Limit.power (a*b+b))).add (PolyBound.const 1)
    entry z _ j := (C z j).val.policy
    read z _ j := (C z j).val.read
    fee := ⟨_,Reach.budget_poly pq b,fun z _ _ j ↦ (C z j).property⟩ }
  refine ⟨B,rfl,fun z _ j ↦ (C z j).property,fun z j ↦ ?_⟩
  rw [← Nat.cast_pow]
  refine (mul_le_mul_right ((W z _).mono ?_) _).trans (low z j)
  rintro t ⟨missed,paid⟩
  refine ⟨⟨missed.1.2,?_⟩,paid⟩
  rw [excluded] at missed
  obtain ⟨i,_,no⟩ := missed
  obtain ⟨p,mark,_,bad⟩ := (uncovered_iff B i t).mp no
  intro l good
  exact bad ⟨l,good p i mark⟩

end FixedPolicy

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
