module

public import Scratch.BeeKEMPPT.LendBooks

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Lend

open Copies (Bank bank)
open Adaptive (Policy Listing Jobs)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Layers (address decode decode_value splitRow rows rowCount direction FlexSheet FlexSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)
open Residual (magnitude Amount)
open Lottery.Retry (mean)
open Levels.Family (cut scale_small)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h r L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => Moving.size L H

variable {G : Moving.Plans m q L r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

open Fields.Layers (polynomial_space system system_time)

theorem view_exists (b : Boxes p) (u : Moving.Printed G)
    (client : FlexControl (channel S W m) W U) :
    ∃ view : Cell → Bool, ComputableInPolyTime view cellEnc encBool ∧
      ∀ (t : Seat m q r) (l : Fin (N t.z))
        (ps : Fin (Wide.count (m t.z) (q t.z) (H t.z)) → (P t.z).PK)
        (side : Plain.Tapes P bits m q H t.z)
        (aux : (P t.z).PK) (vs : Fin (H t.z) → Version (P t.z)) (keys : Fin (H t.z) → (P t.z).DK),
        let J := Moving.batch G H t.z t.k t.a t.i
        let A := flexPlayer (U (clipped q t.z t.k)) t.a.val t.z
        let w := flexViewCode S W t.z ps (p.reserve.code t.z side) aux vs keys
        view (Layers.address (L := N) t l w) =
          (Adaptive.flex (J.policy l) (J.depth l) (J.test l)
            (pos t.z) (S.fill t.z) t.k (S.pad t.z) t.i t.j t.b A (S.enc t.z)).observe
              ps side aux vs keys := by
  obtain ⟨a,bound,time,poly,ok⟩ := client
  obtain ⟨space,fast,le⟩ := polynomial_space p b true
  let srv : Server := ⟨system p b true,system_time p b true,space,fast⟩
  obtain ⟨_,c,d,budget⟩ := srv.budget poly
  refine ⟨Moving.compute u (srv.session c d) a, Moving.compute_time p u _ _ time,?_⟩
  intro t l ps side aux vs keys J A w
  obtain ⟨e,acts⟩ := ok t.z t.k t.a (Function.update (Derived.tags side.1.1.1) t.j aux)
  have eq := Moving.compute_value (t := t) (π := t.tagged U) (D := a) (e := e) u l
    (fun R ↦ (Fields.Layers.Scene.flexible p t ps side aux vs keys R).serves b fast le)
    budget (by simpa only [Ticket.tagged, Phase.Private.fix_eq] using! acts)
  simp only [Function.update_self] at eq
  exact eq

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
