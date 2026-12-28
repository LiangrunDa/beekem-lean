module

public import Proofs.BeeKEM.Security.SelectLevelsConeClose

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace History

open Attention Concentration
open Attention (eligible serves missed captured mass remaining sweep)
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {f : Label m σ} {C : Catalog σ} {a b : Nat}

abbrev Schedule (m : Nat → Nat) := Catalog (fun z ↦ Cone.Stamp (m z))

def follows (d : Target.Selectors m q) (C : Schedule m) : PublicEvent m :=
  fun z k t ↦ Screen.Accept k (d z).2.2.1.val t → listed (causal d) C z k t

def compliant (d : Target.Selectors m q) (C : Schedule m) : PublicEvent m :=
  fun z k t ↦ reviewed d z k t ∧ follows d C z k t

noncomputable def plans (d : Target.Selectors m q) (C : Schedule m) : References m q :=
  (C.translate (decode d)).choose

theorem plans_width (d : Target.Selectors m q) (C : Schedule m) :
    (plans d C).width = C.width := (C.translate (decode d)).choose_spec.1

theorem plans_between (d : Target.Selectors m q) (C : Schedule m) :
    BetweenEvents q (overdue d) ((plans d C).pending noEdit d) (exceptFor (follows d C)) := by
  intro z k pos le t run
  have eq := pending_iff (plans d C) d z k pos le t run
  refine ⟨fun late ↦ eq.mpr (.inl late),fun pending ↦ ?_⟩
  rcases eq.mp pending with late|⟨yes,no⟩
  · exact .inl late
  refine .inr fun good ↦ ?_
  obtain ⟨j,eq⟩ := (C.translate (decode d)).choose_spec.2 z k (causal d z k t)
    (good yes.2.2.1)
  apply no j
  unfold plans
  rw [eq]
  exact resolves d z k t yes

def single (s : ∀ z, Nat → Cone.Stamp (m z)) : Schedule m where
  items z k := {s z k}
  width _ := 1
  poly := PolyBound.const 1
  size _ _ := Finset.card_singleton _ |>.le

theorem single_iff (s : ∀ z, Nat → Cone.Stamp (m z)) (d : Target.Selectors m q) (z k t) :
    follows d (single s) z k t ↔
      (Screen.Accept k (d z).2.2.1.val t → Cone.stamp ((d z).2.2.1.val+1) t = s z k) := by
  simp only [follows,listed,causal,single,Finset.mem_singleton]

end History

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
