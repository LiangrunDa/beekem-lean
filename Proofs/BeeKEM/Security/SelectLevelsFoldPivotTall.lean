module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotBits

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

namespace Cutoff

open Attention (Law)
open Limit (Near Thin)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

namespace Forcing

open Limit (Demands)
open Replay (RealLog)
open Attention (Law)

variable {p v : Demands m q} {t : Transcript (User (m z))}

namespace Personal

open Storage.Personal (Expensive)
open Storage (stock)

def tall (m q : Nat → Nat) : Demands m q :=
  fun d b z k t ↦ Expensive (stock (m z) (q z) (z^b)) b (z^b) k (d z).2.2.1 t

theorem certified (pm : PolyBound m) (pq : PolyBound q) : ByTables (tall m q) := by
  intro d b
  exact by_tables pm pq (Library.masks m pq (Limit.power b)) (Limit.power b) d b

theorem lower (high : tall m q d b z k t) (s : Finset (User (m z))) (few : s.card ≤ b) :
    z^b < Storage.Personal.price s k (d z).2.2.1 t :=
  Storage.Personal.Expensive.price_lt high few

theorem length_lower (high : tall m q d b z k t) (pos : 0 < z)
    (s : Finset (User (m z))) (few : s.card ≤ b) :
    Nat.log 2 z * b < Storage.Personal.bits s k (d z).2.2.1 t :=
  Storage.Personal.bit_lower pos (lower high s few)

theorem combined (high : tall m q d b z k t) (log : Timing.Actual t.dag t.log)
    (hit : Screen.Accept k (d z).2.2.1.val t) (s H : Finset (User (m z))) (few : s.card ≤ b) :
    z^b < max (Storage.Personal.extra s H k (d z).2.2.1 t)
      (Storage.afterFee (s ∪ H) k (d z).2.2.1 t) :=
  Storage.Personal.Expensive.combined high log hit few H

end Personal

end Forcing

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
