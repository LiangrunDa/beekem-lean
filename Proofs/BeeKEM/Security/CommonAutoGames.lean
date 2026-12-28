module

public import Proofs.BeeKEM.Security.CommonAutoFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {enc : ∀ z, (P z).DK → Bits (bits z)}

structure OriginalGames (m q h L : Nat → Nat) (S : ∀ z, Sources (P z) Unit)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) where
  len : ∀ z, (P z).SK → Nat
  fastH : Oracle.OneKey.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop
  fastE : Oracle.Single.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop
  fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits
      (Raw.PublicSide P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure (Oracle.OneKey.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure (Oracle.Single.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a)
  output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
        (L z * budget q z)) fastO

def rawTests (U : Basic P X bits m q L) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (A : Actors P bits m) (coverage : Bool) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (fun z ↦ L z * budget q z) :=
  let J := spread U.designs
  let pick := Adaptive.rawPick U.designs (scriptsRaw hh e fill U A)
  if coverage then Census.rawPlans J (everyone m) pick hh e fill pad A
  else Route.Meter.rawSeries J pick hh e fill pad A

structure OriginalGames.Accepts (G : OriginalGames m q h L S e)
    (T : Bool → Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z)) : Prop where
  keys : ∀ b, G.fastH (Oracle.OneKey.programs (Direct.left (T b)) (sizes m q h))
  cipher : ∀ b, G.fastE (Oracle.Single.programs (Direct.right (T b)) (sizes m q h))
  root : ∀ b, G.fastO (Direct.terminal (T b))

structure DerivedGames (m q h : Nat → Nat) (S : ∀ z, Sources (P z) Unit)
    (enc : ∀ z, (P z).DK → Bits (bits z)) where
  len : ∀ z, (P z).SK → Nat
  fastH : Oracle.OneKey.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop
  fastE : Oracle.Single.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop
  uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z))
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure (Oracle.OneKey.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure (Oracle.Single.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a)

def flexTests (U : Tagged P X bits m q L) (hh : ∀ z, 0 < h z)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (A : Derived.Actors P bits m q) (coverage : Bool) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (fun z ↦ L z * budget q z) :=
  let J := spread U.designs
  let pick := Adaptive.flexPick U.designs (scripts U hh A fill (fun z ↦ derived (enc z)))
  if coverage then Census.flexPlans J (everyone m) pick hh enc fill pad A
  else Route.Meter.flexSeries J pick hh enc fill pad A

structure DerivedGames.Accepts (G : DerivedGames m q h S enc)
    (T : Bool → Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z)) : Prop where
  keys : ∀ b, G.fastH (Oracle.OneKey.programs (Flex.left (T b)) (fun z ↦ sizes m q h z+1))
  cipher : ∀ b, G.fastE (Oracle.Single.programs (Flex.right (T b)) (sizes m q h))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
