module

public import Proofs.BeeKEM.Security.OracleRandomBitsAttach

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

open Live.Wide.Select.Common
open Atomic (Key Cipher Output)

namespace Tagged

variable {D : Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) Q}
    (T : Primitive P) (V : Flex.Machine.Devices D) {u : Nat → Nat}

def shared : Programs (fun z ↦ Key (P z)) :=
  programs (keySamples T (tagged T bits m q h) Q h (fun z ↦ sizes m q h z + 1))
    fun z k x ↦ Flex.Machine.queryOne (V z k) x.1 x.2.1 x.2.2

def encrypted : Programs (fun z ↦ Cipher (P z)) :=
  programs (cipherSamples T (tagged T bits m q h) Q h (sizes m q h))
    fun z k x ↦ Flex.Machine.queryCipher (V z k) x.1 x.2.1 x.2.2

variable {T V} (ready : T.Fast) (pb : PolyBound bits) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (small : Short Q)

include ready pb pm pq ph small

theorem shared_fast (time : Compile.TaggedCost.OneTimed V u) :
    Fast (fun _ ↦ Atomic.keyCost) (shared T V) := by
  obtain ⟨r,pr,ok⟩ := time
  have gen := key_fast ready (tagged_fast ready pb pm pq ph) small ph ((sizes_poly pm pq ph).add (PolyBound.const 1))
  apply fast _ gen pr
  exact fun z k pos x y ↦ Atomic.steps (ok z k pos x.1 x.2.1 x.2.2 y)

theorem encrypted_fast (time : Compile.TaggedCost.SingleTimed V u)
    (len : ∀ z, (P z).SK → Nat) (lengths : ∀ z x y, len z x = len z y) :
    Fast (fun z ↦ Atomic.cipherCost (len z)) (encrypted T V) := by
  obtain ⟨r,pr,ok⟩ := time
  have gen := cipher_fast ready (tagged_fast ready pb pm pq ph) small ph (sizes_poly pm pq ph)
  apply fast _ gen pr
  exact fun z k pos x ↦
    ⟨fun send ↦ Atomic.steps (ok z k pos x.1 x.2.1 x.2.2 send),
      Flex.Machine.queryCipher_legal (V z k) x.1 x.2.1 x.2.2 (len z) (lengths z)⟩

end Tagged

end Proofs.BeeKEM.Security.Oracle.RandomBits
