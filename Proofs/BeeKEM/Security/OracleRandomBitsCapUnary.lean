module

public import Proofs.BeeKEM.Security.OracleRandomBitsCapIndex
public import Proofs.BeeKEM.Security.OracleUnaryReduction

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.Meter (Generator Primitive)
open Batch.Path (Sources)

variable {P : Nat → Suite} {bits m q h Q : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {T : Primitive P}
variable {ι : Type*}

namespace Original

variable {F : ι → Atomic.Original.Entry P bits} (st : Directory F (clipped q))
    (S : ∀ z, Sources (P z) Unit)
include st

theorem Directory.keys_stabilize :
    Unary.Stabilizes (fun z ↦ keyGap (S z).pairs (S z).keys)
      (fun z ↦ q z + 2) (sharedClass T F) :=
  fun _ ok z k pos ↦ ⟨clipped q z k,clipped_pos q z pos,clipped_le q z k,
    st.shared ok z k pos⟩

theorem Directory.ciphers_stabilize :
    Unary.Stabilizes (fun z ↦ cipherGap (S z).keys (S z).coins)
      (fun z ↦ q z + 2) (encryptionClass T F) :=
  fun _ ok z k pos ↦ ⟨clipped q z k,clipped_pos q z pos,clipped_le q z k,
    st.encryption ok z k pos⟩

theorem Directory.outputs_stabilize (e : ∀ z, (P z).SK ↪ Bits (bits z)) :
    Unary.Stabilizes (fun z ↦ outputGap (S z).pairs (e z))
      (fun z ↦ q z + 2) (publicClass T F) :=
  fun _ ok z k pos ↦ ⟨clipped q z k,clipped_pos q z pos,clipped_le q z k,
    st.publicOutput ok z k pos⟩

end Original

namespace Tagged

variable {F : ι → Atomic.Tagged.Entry P bits} (st : Directory F (clipped q))
    (S : ∀ z, Sources (P z) Unit)
include st

theorem Directory.keys_stabilize :
    Unary.Stabilizes (fun z ↦ keyGap (S z).pairs (S z).keys)
      (fun z ↦ q z + 2) (sharedClass T F) :=
  fun _ ok z k pos ↦ ⟨clipped q z k,clipped_pos q z pos,clipped_le q z k,
    st.shared ok z k pos⟩

theorem Directory.ciphers_stabilize :
    Unary.Stabilizes (fun z ↦ cipherGap (S z).keys (S z).coins)
      (fun z ↦ q z + 2) (encryptionClass T F) :=
  fun _ ok z k pos ↦ ⟨clipped q z k,clipped_pos q z pos,clipped_le q z k,
    st.encryption ok z k pos⟩

end Tagged

end Proofs.BeeKEM.Security.Oracle.RandomBits
