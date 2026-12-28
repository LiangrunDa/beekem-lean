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

namespace Original

variable {D : Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) Q}
    (T : Primitive P) (V : Compile.Original.Devices D) {u : Nat → Nat}

def shared : Programs (fun z ↦ Key (P z)) :=
  programs (keySamples T (original T bits m q h) Q h (sizes m q h))
    fun z k x ↦ Raw.Machine.queryOne (V z k) x.1 x.2.1 x.2.2

def encrypted : Programs (fun z ↦ Cipher (P z)) :=
  programs (cipherSamples T (original T bits m q h) Q h (sizes m q h))
    fun z k x ↦ Raw.Machine.queryCipher (V z k) x.1 x.2.1 x.2.2

def publicSamples (T : Primitive P) (bits m q h Q : Nat → Nat) (z : Nat) :=
  (publicTape T bits m q h Q z).both (T.pairs z).first

def exposed : Programs (fun z ↦ Output (P z) (bits z)) :=
  programs (publicSamples T bits m q h Q)
    fun z k x y b ↦ Raw.Machine.out (V z k) (x.2,y,b) x.1

variable {T V} (ready : T.Fast) (pb : PolyBound bits) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (small : Short Q)

include ready pb pm pq ph small

theorem shared_fast (time : Compile.Original.OneTimed V u) :
    Fast (fun _ ↦ Atomic.keyCost) (shared T V) := by
  obtain ⟨r,pr,ok⟩ := time
  have gen := key_fast ready (original_fast ready pb pm pq ph) small ph (sizes_poly pm pq ph)
  apply fast _ gen pr
  exact fun z k pos x y ↦ Atomic.steps (ok z k pos x.1 x.2.1 x.2.2 y)

theorem encrypted_fast (time : Compile.Original.SingleTimed V u)
    (len : ∀ z, (P z).SK → Nat) (lengths : ∀ z x y, len z x = len z y) :
    Fast (fun z ↦ Atomic.cipherCost (len z)) (encrypted T V) := by
  obtain ⟨r,pr,ok⟩ := time
  have gen := cipher_fast ready (original_fast ready pb pm pq ph) small ph (sizes_poly pm pq ph)
  apply fast _ gen pr
  exact fun z k pos x ↦
    ⟨fun send ↦ Atomic.steps (ok z k pos x.1 x.2.1 x.2.2 send),
      Raw.Machine.queryCipher_legal (V z k) x.1 x.2.1 x.2.2 (len z) (lengths z)⟩

theorem exposed_fast (time : Compile.Original.OutputTimed V u) :
    Fast (fun _ ↦ Atomic.outputCost) (exposed T V) := by
  obtain ⟨r,pr,ok⟩ := time
  have gen := (public_fast ready pb pm pq ph small).both ready.pairs.first
  apply fast _ gen pr
  exact fun z k pos x y b ↦ Atomic.steps (ok z k pos (x.2,y,b) x.1)

end Original

end Proofs.BeeKEM.Security.Oracle.RandomBits
