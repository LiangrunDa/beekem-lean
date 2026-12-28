module

public import Proofs.BeeKEM.PPT.Frontier.FairAudit
public import Proofs.BeeKEM.PPT.Frontier.ExtraClient
public import Proofs.BeeKEM.PPT.Frontier.FairRich

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Phase.Traffic
open Lottery.AddressSampler (rank)
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : Nat → Suite} {bits m q r d : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {D : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Tagged P bits m q σ r}

namespace FairRows

abbrev Budget (m q d : Nat → Nat) := Sampler.budget (bitsFor m q) d

theorem tries_time (time : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime (Sampler.tries d) encUnary encUnary :=
  unary_mul' time (unary_add' id' (.const 1))

theorem budget_time (sz : Sizes S m q r) (time : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime (Budget m q d) encUnary encUnary :=
  unary_mul' (Inspect.fairWidth_time sz) (tries_time time)

def inputs (p : Inputs S W m q r) (time : ComputableInPolyTime d encUnary encUnary) :
    Inputs S W m q (Extra.width r (Budget m q d)) :=
  ⟨{ p.size with privateBits := unary_add' p.size.privateBits (budget_time p.size time) },
    p.program,p.good,p.coin⟩

def boxes (b : Boxes p) (time : ComputableInPolyTime d encUnary encUnary) :
    Boxes (inputs p time) := ⟨b.encrypt,b.time,b.ok⟩

theorem rows_time (time : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime (Inspect.fairCount (Sampler.tries d)) encUnary encUnary :=
  Inspect.fairRows_time (tries_time time)

end FairRows

open FairRows

variable (b : Boxes p) (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary)

include b

theorem RawControl.fair (client : RawControl (channel S W m) q B) (c : Bool) :
    RawProtocol (inputs p time) ((sampler m q r).plan d pos)
      (fun a ↦ Extra.expand (Budget m q d) (B a)) c := by
  obtain ⟨u,host⟩ := Host.raw (inputs p time) (boxes b time)
  exact (client.expand p (budget_time p.size time)).protocol channel_standard host
    (Inspect.raw_fair r (inputs p time) (Sampler.tries_pos d pos) (tries_time time) c)

theorem FlexControl.fair (client : FlexControl (channel S W m) W U) (c : Bool) :
    FlexProtocol (inputs p time) ((sampler m q r).plan d pos)
      (fun a ↦ Extra.expand (Budget m q d) (U a)) c := by
  obtain ⟨u,host⟩ := Host.flexible (inputs p time) (boxes b time)
  exact (client.expand p (budget_time p.size time)).protocol channel_standard host
    (Inspect.flex_fair r (inputs p time) (Sampler.tries_pos d pos) (tries_time time) c)

theorem RawClient.last_fair (client : RawClient (channel S W m) q D) (c : Bool) :
    RawProtocol (inputs p time) ((sampler m q r).plan d pos)
      (Last.plainOnly q (Extra.expand (Budget m q d) D)) c := by
  obtain ⟨u,host⟩ := Host.raw (inputs p time) (boxes b time)
  have driver := (client.expand p (budget_time p.size time)).last (inputs p time)
  exact driver.protocol channel_standard host
    (Inspect.raw_fair r (inputs p time) (Sampler.tries_pos d pos) (tries_time time) c)

theorem FlexClient.last_fair (client : FlexClient (channel S W m) W T) (c : Bool) :
    FlexProtocol (inputs p time) ((sampler m q r).plan d pos)
      (Last.tagOnly (Extra.expand (Budget m q d) T)) c := by
  obtain ⟨u,host⟩ := Host.flexible (inputs p time) (boxes b time)
  have driver := (client.expand p (budget_time p.size time)).last (inputs p time)
  exact driver.protocol channel_standard host
    (Inspect.flex_fair r (inputs p time) (Sampler.tries_pos d pos) (tries_time time) c)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
