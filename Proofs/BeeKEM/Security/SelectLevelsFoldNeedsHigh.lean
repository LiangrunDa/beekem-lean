module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsScreen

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

open OperationTrace (Locked Heavy errors flip middle)
open Cutoff (FlexGuess RawGuess Enforces scored)
open FinalTests (both negate)

variable {t : Transcript (User (m z))} {D : Library m q}

theorem large.price (ok : large D d L z k t) (log : Timing.Actual t.dag t.log)
    (u : Fin (D.size z)) :
    L z < Separator.fee
      (errors (D.entry z u) (height (expanded m q) z) k (d z).2.2.1 t)
      (errors (flip (D.entry z u)) (height (expanded m q) z) k (d z).2.2.1 t) := by
  simpa only [family,Fin.cases_succ] using ok.2.2.cost log ok.1 ok.2.1 u.succ

theorem large.far (ok : large D d L z k t) (log : Timing.Actual t.dag t.log)
    (u : Fin (D.size z)) (R : Nat) (limit : (q z+1)^R ≤ L z) :
    R < (errors (D.entry z u) (height (expanded m q) z) k (d z).2.2.1 t).card := by
  simpa only [family,Fin.cases_succ] using ok.2.2.far log ok.1 ok.2.1 u.succ R limit

theorem large.early (ok : large D d L z k t) (log : Timing.Actual t.dag t.log)
    {n : Nat} (le : (d z).2.2.1.val ≤ n) : L z < middle n :=
  (ok.2.2.cost log ok.1 ok.2.1 0).trans_le
    (OperationTrace.below le (OperationTrace.clean_flip log ok.1 ok.2.1 _))

theorem large.wide (ok : large D d L z k t) (log : Timing.Actual t.dag t.log) :
    L z < 2^(d z).2.2.1.val :=
  (ok.early log le_rfl).trans_le (Nat.choose_le_two_pow ..)

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
