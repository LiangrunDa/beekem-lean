module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles.Meter

open Growing Live.Wave Wide Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Cost (Tick)
open IdealSecret

open MeasureTheory SingleChallenge Batch.Path Wide.Select
open Renew (scheme policies bundle)
open Common.Pack.Meter (Bundle)
open Wide.Select.Lottery (RawPolicy FlexPolicy)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h c u : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

variable {hh : ∀ z, 0 < h z} (v : Dual.Consistent K S) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

variable {Z : Bundle.Class m q (fun _ ↦ 1)}
    {len : ∀ z, (P z).SK → Nat} (pn : PolyBound bits) (pu : PolyBound u)

include v pu pn pm pq ph fixed small room

theorem raw_secure {Y : RawPolicy P bits m (States P bits m)} {A : Raw P bits m}
    (ok : RawFits A q u) (G : Bundle.RawGames h Z Y S len e) (codec : Y.base e fill pad)
    (actor : Y.player (plain A))
    (admit : Z (scheme (policies (tables m q (cut A))) q) (bundle (tables m q (cut A)))) :
    UniformSmall (advantage m q h hh K e S (rawPlayer A)) ∧
      Reliable m q h hh K e S (rawPlayer A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (rawPlayer A)) := by
  rw [←ok.value]
  exact Renew.BranchRule.raw_metered (tables m q (cut A)) v pm pq ph fixed small room pn
    ok.approved G codec (ok.permitted pq pu actor) admit

theorem flex_secure {Y : FlexPolicy P bits m q (States P bits m)} {B : Flex P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z)) (ok : FlexFits B c u)
    (G : Bundle.FlexGames h Z Y S len e enc) (codec : Y.base enc fill pad)
    (actor : Y.player (tagged B))
    (admit : Z (scheme (policies (tables m q c)) q) (bundle (tables m q c))) :
    UniformSmall (Derived.advantage m q h hh K e S (flexPlayer B) enc decode) ∧
      Derived.Reliable m q h hh K e S (flexPlayer B) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (flexPlayer B) enc decode) := by
  rw [←ok.value]
  exact Renew.BranchRule.flex_metered (tables m q c) v pm pq ph fixed small room pn parse
    ok.approved G codec (ok.permitted pq pu actor) admit

end LocalCycles.Meter
end Proofs.BeeKEM.Security.Live.Phase
