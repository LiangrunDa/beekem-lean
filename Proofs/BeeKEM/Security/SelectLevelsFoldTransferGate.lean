module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferAll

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

namespace Multiple

open OperationTrace.Multiple (All)
open Phase.Private.Window
variable {D : Library m q} {t : Transcript (User (m z))}

def gate (D : Library m q) (pm : PolyBound m) (pq : PolyBound q) : Spot.Test m q  :=
  ⟨fun z k t ↦
    let x := Cost.check t.dag k t.log
    let y := OperationTrace.Multiple.check (D.entry z) (height (expanded m q) z) k t
    ⟨x.value && !y.value,x.steps + y.steps + 3⟩,_,
    ((Cost.check_poly (pq.add (PolyBound.const 1)) (pq.add (PolyBound.const 1))).add
    (OperationTrace.Multiple.fee_poly pm pq (poly_height (Forecast.poly pm pq)) D.poly)).add (PolyBound.const 3),
    fun z k _ t len views ↦ Nat.add_le_add_right
    (Nat.add_le_add (Cost.check_steps len views) (OperationTrace.Multiple.check_steps (D.entry z) _ k t len views)) 3⟩

variable (D : Library m q) (pm : PolyBound m) (pq : PolyBound q)

theorem gate_eq (z k : Nat) (t : Transcript (User (m z))) :
    t.guess = true ∧ ((gate D pm pq).run z k t).value = true ↔ missed D z k t := by
  rw [← excluded pm pq D]
  change _ ↔ Game.Accept k true t ∧ ¬ All (D.entry z) (height (expanded m q) z) k t
  simp only [gate,Bool.and_eq_true,Cost.check_iff,Bool.not_eq_true',← Bool.not_eq_true,
    OperationTrace.Multiple.checked,Game.Accept]
  tauto

theorem scored (z k : Nat) :
    EndFilter.scored ((gate D pm pq).run z k) k = missed D z k := by
  funext t
  apply propext
  rw [← gate_eq D pm pq]
  exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦ ⟨(by
    obtain ⟨_,hit,_⟩ := (gate_eq D pm pq _ _ _).mp h
    exact hit.1),h.2⟩⟩

theorem endpoint {U : Suite} {n l : Nat} (s : Schedule q)
    (G : Data (User (m z)) (Draw U (m z) (q z) l) U n)
    (f : Transform (Draw U (m z) (q z) l) n)
    (B : Draw U (m z) (q z) l → Player U n (m z))
    (bit : Bool) (ω : Coins (Draw U (m z) (q z) l) (Bits n)) :
    let t := Endpoint.run G f (fun x ↦ EndFilter.wrap ((gate D pm pq).run z (s.win z)) (B x))
      (s.win z) bit ω
    t.guess = true → missed D z (s.win z) t := by
  rw [EndFilter.run_filter]
  intro t yes
  obtain ⟨eq,pass⟩ := EndFilter.kept _ _ yes
  rw [show t = _ from eq]
  exact (gate_eq D pm pq _ _ _).mp ⟨eq ▸ yes,pass⟩

end Multiple

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
