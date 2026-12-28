module

public import Proofs.BeeKEM.Security.OracleRandomBitsTape

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.Meter (Fair Primitive)
open Batch.Path (Sources)

variable {P : Nat → Suite} {bits m q h N Q : Nat → Nat}

variable {T : Primitive P}
    (ready : T.Fast) (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)

include ready pm pq ph

theorem extra_fast : Generator.Fast (T.extra m q h) :=
  (ready.keys.vector (sizes_poly pm pq ph)).both (ready.coins.vector (sizes_poly pm pq ph))

include pb

theorem reserve_fast : Generator.Fast (reserve T bits m q h) := by
  have g := bits_fast pb
  have n := pq.add (PolyBound.const 1)
  have side := ((ready.protocol pm pq ph).both (g.array (fun z ↦ number (q z+1)) n)).both g
  exact side.both ((g.vector ph).vector n)

theorem pool_fast : Generator.Fast (pool T bits m q h) := by
  have head := (ready.pairs.first.both ready.pairs).both (bits_fast pb)
  exact (head.both (reserve_fast ready pb pm pq ph)).both
    ((ready.pairs.both (extra_fast ready pm pq ph)).vector ph)

theorem original_fast : Generator.Fast (original T bits m q h) :=
  (pool_fast ready pb pm pq ph).both ((bits_fast pb).vector ph)

theorem tagged_fast : Generator.Fast (tagged T bits m q h) :=
  (pool_fast ready pb pm pq ph).both (ready.keys.vector ph)

theorem public_fast (small : Short Q) : Generator.Fast (publicTape T bits m q h Q) := by
  have people := ready.pairs.first.vector (sizes_poly pm pq ph)
  have sample := (pool_fast ready pb pm pq ph).both people
  have side := (sample.both ((bits_fast pb).vector ph)).both (extra_fast ready pm pq ph)
  exact (address_fast small ph).both side

end Proofs.BeeKEM.Security.Oracle.RandomBits
