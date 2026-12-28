module

public import Proofs.BeeKEMVariants.D1.Wire.CodecPlan

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM.Security.PPT Stage

variable {M b : ℕ} {k : Code Word}
    (anchor : Fin M) (f : Field k)

def fill (h : Meta.Record (Fin M)) (n : ℕ) : Meta.Record (Fin M) :=
  match h.kind with
  | .inl _ => h
  | .inr d => ⟨h.header,.inr {d with payloadBits := n}⟩

theorem fill_id (v : Meta.Frame (Fin M)) (fit : v.fits) :
    fill (fill v.info 0) v.data.length = v.info := by
  rcases v with ⟨g,⟨h,u|d⟩,bytes,auth⟩
  · rfl
  change bytes.length = d.payloadBits at fit
  dsimp only
  rw [fit]
  rfl

def prepare (b : ℕ) (h : Meta.Record (Fin M)) (group : Word) (xs : Patch Word Word) :
    Meter (Meta.Frame (Fin M) × Word) :=
  let bytes := putPackets f b xs []
  let n := size bytes.val
  let v : Meta.Frame (Fin M) := ⟨group,fill h n.val,bytes.val,[]⟩
  let s := sendBody anchor v []
  ⟨(v,s.val),bytes.ticks+n.ticks+s.ticks+22⟩

def pack (b : ℕ) (h : Meta.Record (Fin M)) (group : Word) (xs : Patch Word Word)
    (auth rest : Word) : Meter (Word × Word) :=
  let s := prepare anchor f b h group xs
  let out := send anchor {s.val.1 with auth := auth} rest
  ⟨(s.val.2,out.val),s.ticks+out.ticks+8⟩

def unpack (b : ℕ) (input : Word) :
    Meter (Meta.Frame (Fin M) × Word × Patch Word Word × Word) :=
  let v := read anchor input
  let s := sendBody anchor v.val.1 []
  let p := plan v.val.1.info
  let x := getPackets f b p.val v.val.1.data
  ⟨(v.val.1,s.val,x.val.1,v.val.2),v.ticks+s.ticks+p.ticks+x.ticks+16⟩

variable {f} {v : Meta.Frame (Fin M)} {xs : Patch Word Word}

structure Ready (f : Field k) (b : ℕ) (v : Meta.Frame (Fin M)) (xs : Patch Word Word) : Prop where
  fit : v.fits
  slots : Plans v.info xs
  good : Good f b xs
  bytes : v.data = write k (fixed id b) xs

theorem prepare_spec (ok : Ready f b v xs) :
    let s := prepare anchor f b (fill v.info 0) v.group xs
    s.val = ({v with auth := []},Meta.signed anchor v) ∧
    s.ticks ≤ 1400*((Meta.signed anchor v).length+xs.length+1) := by
  obtain ⟨h,le⟩ := putPackets_spec ok.good []
  rw [List.append_nil,← ok.bytes] at h
  rw [← ok.bytes] at le
  have cost := sendBody_cost anchor {v with auth := []} []
  have text : Meta.signed anchor {v with auth := []} = Meta.signed anchor v := rfl
  rw [text] at cost
  have sub : v.data.length ≤ (Meta.signed anchor v).length := by
    rw [Meta.signed,List.length_append]
    omega
  simp only [prepare,h,size_val,size_cost,fill_id v ok.fit,sendBody_val,List.append_nil]
  constructor
  · rfl
  omega

theorem pack_spec (ok : Ready f b v xs) (rest : Word) :
    let w := Meta.encode anchor v
    let s := pack anchor f b (fill v.info 0) v.group xs v.auth rest
    s.val = (Meta.signed anchor v,w ++ rest) ∧
    s.ticks ≤ 2700*(w.length+xs.length+1) := by
  obtain ⟨h,le⟩ := prepare_spec anchor ok
  have cost := send_cost anchor v rest
  have sub : (Meta.signed anchor v).length ≤ (Meta.encode anchor v).length := by
    rw [Meta.encode_eq,List.length_append,List.length_append]
    omega
  simp only [pack,h]
  change (Meta.signed anchor v,(send anchor v rest).val) = _ ∧
    _ + (send anchor v rest).ticks + _ ≤ _
  rw [send_val]
  exact ⟨rfl,by omega⟩

theorem unpack_spec (ok : Ready f b v xs) (rest : Word) :
    let w := Meta.encode anchor v
    let r := unpack anchor f b (w ++ rest)
    r.val = (v,Meta.signed anchor v,xs,rest) ∧
    r.ticks ≤ 2700*(w.length+xs.length+1) := by
  obtain ⟨h,le⟩ := getPackets_all ok.good
  rw [← ok.bytes] at h le
  have cost := read_cost anchor v ok.fit rest
  have text := sendBody_cost anchor v []
  have pl := ok.slots.2
  have sub : (Meta.signed anchor v).length ≤ (Meta.encode anchor v).length := by
    rw [Meta.encode_eq,List.length_append,List.length_append]
    omega
  have inside : v.data.length ≤ (Meta.signed anchor v).length := by
    rw [Meta.signed,List.length_append]
    omega
  simp only [unpack,read_val _ _ ok.fit,sendBody_val,List.append_nil,ok.slots.1,h]
  exact ⟨trivial,by omega⟩

end BeeKEMVariants.Dynamic.D1Wire.Codec
