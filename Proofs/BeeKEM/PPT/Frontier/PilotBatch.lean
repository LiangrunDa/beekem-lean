module

public import Proofs.BeeKEM.PPT.Frontier.PilotFlag
public import Proofs.BeeKEM.PPT.Frontier.PilotRun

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

namespace Pilot

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Sampler.Bucket (half)
open Training (label draw)
open Lottery.Retry (mean)
open Phase.Private (count)

def degree (N : Nat → Nat) := fun z ↦ N z * 2
def addressBits (N : Nat → Nat) := fun z ↦ Nat.clog 2 (degree N z + 1)
abbrev factor (N : Nat → Nat) := fun z ↦ half (degree N z)
abbrev bundle (S : Setup P bits) (m q r N : Nat → Nat) :=
  Extra.width (Training.tape S m q r N) (addressBits N)
abbrev Blocks (S : Setup P bits) (m q N : Nat → Nat) (z : Nat) :=
  Fin ((2 ^ Training.width S m q z)^(N z))

theorem degree_time (time : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (degree N) encUnary encUnary :=
  unary_mul' time (.const 2)

theorem address_time (time : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (addressBits N) encUnary encUnary :=
  binary_clog_two.comp (unary_to_binary.comp (unary_add' (degree_time time) (.const 1)))

theorem factor_poly (time : ComputableInPolyTime N encUnary encUnary) : PolyBound (factor N) :=
  Sampler.Bucket.half_poly (bounded (degree_time time))

theorem factor_pos (N : Nat → Nat) (z : Nat) : 0 < factor N z :=
  Nat.pow_pos (by decide)

def inputs (p : Inputs S W m q r) (time : ComputableInPolyTime N encUnary encUnary) :
    Inputs S W m q (bundle S m q r N) :=
  ⟨{p.size with privateBits := unary_add' (Training.inputs p time).size.privateBits (address_time time)},p.program,p.good,p.coin⟩

def boxes (b : Boxes p) (time : ComputableInPolyTime N encUnary encUnary) :
    Boxes (inputs p time) := ⟨b.encrypt,b.time,b.ok⟩

def actor (S : Setup P bits) (N : Nat → Nat) (T : Phase.Private.Tagged P bits m q σ r) :
    Phase.Private.Tagged P bits m q σ (bundle S m q r N) :=
  Extra.expand (addressBits N) (Extra.expand (Training.extra S m q N) T)

theorem actor_client (p : Inputs S W m q r) (time : ComputableInPolyTime N encUnary encUnary)
    (client : FlexClient (channel S W m) W T) :
    FlexClient (channel S W m) W (actor S N T) :=
  (client.expand p (Training.extra_time p time)).expand (Training.inputs p time) (address_time time)

def pairAt (n : Nat) : Fin (n*2) ≃ Fin n × Fin 2 := finProdFinEquiv.symm

def split (S : Setup P bits) (m q r N : Nat → Nat) (z : Nat)
    (a : Fin (count (bundle S m q r N) z)) :
    Fin (count (Training.tape S m q r N) z) × Fin (factor N z) :=
  (Extra.join (Training.tape S m q r N) (addressBits N) z).symm a

noncomputable def candidates (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z))
    (v : Blocks S m q N z)
    (ids : Wide.Slot (q z) → (P z).PK) (pk : User (m z) → (P z).PK)
    (sk : User (m z) → (P z).SK) (j : Fin (degree N z)) : Option (Mask (m z) (q z)) :=
  let l := pairAt (N z) j
  predict S T z k a i (Training.direction l.2)
    (implant ids pk sk (side S m q z (finFunctionFinEquiv.symm v l.1)))

noncomputable def survey (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) : Porch.Survey P m q (bundle S m q r N) (width m q) :=
  fun z k a i ids pk sk ↦
    let y := split S m q r N z a
    let v := label S m q r N z y.1
    pack (unique (candidates S T N z k v.1 i v.2 ids pk sk) y.2.val)

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
