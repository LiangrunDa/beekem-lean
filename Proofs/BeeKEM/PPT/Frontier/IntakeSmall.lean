module

public import Proofs.BeeKEM.PPT.Frontier.IntakeSum

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Intake

open Phase.Private.Window
open Moving (size)

open RandomBits (keySamples cipherSamples programs Program)
open Phase.Learning.Meter (Generator)
open Levels.Meter
open Levels.Family (flexGames)
open Layers (flexKeys flexCipher)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h l s r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {D : Nat → FlexSheets P bits m q h l}
local notation "N" => sizes m q h
local notation "R" => Layers.width l q
local notation "src" => Plain.inputs m q h S.S bits
local notation "ownLaw" => fun z ↦ Flex.own (src z) (bits z) (h z) (N z)
local notation "suite" => flexGames S m q h (Atomic.length P bits)

open Residual (magnitude Amount)
open Levels.Family (cut add_small)
open RandomBits (clipped)
variable {X Z : Nat → Type} {G : ∀ z, Generator (X z)} {R' : ∀ z, Generator (Z z)}
    {J B : Type} [Fintype J] [Fintype B] {p : Inputs S W m q r}
    {v : ∀ z, Nat → J → X z → Atomic.Key (P z)}
    {c : ∀ z, Nat → B → Z z → Atomic.Cipher (P z)}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem all_small (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (ph : PolyBound h)
    (keys : Shares s S D G v) (cipher : Seals s S D R' c)
    (read : ∀ j, KeyBody (Wire.keyInput S W frame)
      (RandomBits.programs G (fun z k ↦ v z k j)))
    (send : ∀ j, CipherBody S W.ciphertext
      (RandomBits.programs R' (fun z k ↦ c z k j))) :
    UniformSmall (magnitude (cut q (total s S D))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let a : Amount := fun z k ↦ ∑ d : Fin (2 ^ s z),
    diff ((flexKeys (D d.val) z k).prob ((suite).nikeGame z))
  let b : Amount := fun z k ↦ ∑ d : Fin (2 ^ s z),
    diff ((Layers.flexCipher (D d.val) z k).prob ((suite).encryptionGame z))
  have pn := sizes_poly (bounded p.size.members) (bounded p.size.queries) ph
  have u : UniformSmall (magnitude (cut q a)) :=
    group_small (fun j ↦ key_windows p.size p.good hk (read j)) (pn.add (PolyBound.const 1))
      keys.bound
  have w : UniformSmall (magnitude (cut q b)) :=
    group_small (fun j ↦ cipher_windows p.size p.good se (send j)) pn cipher.bound
  have same : total s S D = fun z k ↦ a z k + b z k := by
    funext z k
    simp only [total,a,b,Layers.flexGain,Finset.sum_add_distrib]
  rw [same]
  exact add_small u w

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
