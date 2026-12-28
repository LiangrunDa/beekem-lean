module

public import Proofs.BeeKEMVariants.D1.Wire.CodecPart

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM.Security.PPT Controller Stage

variable {k : Code Word} (f : Field k) (b : ℕ)

abbrev Plan := List (ℕ × Descriptor)

def patternFor (x : ℕ × Packet Word Word) : ℕ × Descriptor := (x.1,layout x.2)

def Good (xs : Patch Word Word) := ∀ x ∈ xs, (bundle f b).valid (pieces x.2)

def putPackets : Patch Word Word → Word → Meter Word
  | [],t => ⟨t,1⟩
  | x :: xs,t =>
    let v := putPackets xs t
    let w := (bundle f b).put (pieces x.2) v.val
    ⟨w.val,w.ticks+v.ticks+16⟩

def getPackets : Plan → Word → Meter (Patch Word Word × Word)
  | [],t => ⟨([],t),1⟩
  | p :: ps,t =>
    let v := (bundle f b).get p.2 t
    let w := getPackets ps v.val.2
    ⟨((p.1,packetOf v.val.1)::w.val.1,w.val.2),v.ticks+w.ticks+18⟩

variable {f b} {xs : Patch Word Word}

theorem putPackets_spec (ok : Good f b xs) (t : Word) :
    let v := putPackets f b xs t
    let bytes := write k (fixed id b) xs
    v.val = bytes ++ t ∧ v.ticks ≤ 220*(bytes.length+xs.length+1) := by
  induction xs with
  | nil => exact ⟨rfl,by change 1 ≤ 220; decide⟩
  | cons x xs ih =>
    have head := ok x (List.mem_cons_self ..)
    have tail := ih fun z h ↦ ok _ (List.mem_cons_of_mem _ h)
    have he := (bundle f b).out _ head (putPackets f b xs t).val
    have hc := (bundle f b).writeCost _ head (putPackets f b xs t).val
    rw [bundle_rate,bundle_code] at hc
    rw [bundle_code] at he
    have split : write k (fixed id b) (x::xs) =
        writePacket k (fixed id b) x.2 ++ write k (fixed id b) xs := rfl
    dsimp only at tail ⊢
    rw [tail.1] at hc
    simp only [putPackets,he]
    simp only [tail.1,split,List.append_assoc,List.length_append,List.length_cons,true_and]
    omega

theorem getPackets_spec (ok : Good f b xs) (t : Word) :
    let bytes := write k (fixed id b) xs
    let v := getPackets f b (xs.map patternFor) (bytes ++ t)
    v.val = (xs,t) ∧ v.ticks ≤ 220*(bytes.length+xs.length+1) := by
  induction xs with
  | nil => exact ⟨rfl,by change 1 ≤ 220; decide⟩
  | cons x xs ih =>
    have head := ok x (List.mem_cons_self ..)
    have tail := ih fun z h ↦ ok _ (List.mem_cons_of_mem _ h)
    have he := (bundle f b).back _ head (write k (fixed id b) xs ++ t)
    have hc := (bundle f b).readCost _ head (write k (fixed id b) xs ++ t)
    rw [bundle_tag,bundle_code,bundle_rate] at hc
    rw [bundle_tag,bundle_code] at he
    have split : write k (fixed id b) (x::xs) =
        writePacket k (fixed id b) x.2 ++ write k (fixed id b) xs := rfl
    dsimp only at tail ⊢
    simp only [split,List.map_cons,List.append_assoc,List.length_append,List.length_cons,getPackets,
      show patternFor x = (x.1,layout x.2) from rfl,he,tail.1,packetOf_pieces,true_and]
    omega

theorem getPackets_all (ok : Good f b xs) :
    let bytes := write k (fixed id b) xs
    let v := getPackets f b (xs.map patternFor) bytes
    v.val = (xs,[]) ∧ v.ticks ≤ 220*(bytes.length+xs.length+1) := by
  simpa only [List.append_nil] using getPackets_spec ok []

end BeeKEMVariants.Dynamic.D1Wire.Codec
