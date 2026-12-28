module

public import Proofs.BeeKEMVariants.D1.Wire.CodecActual

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM.Security.PPT Stage

def same : Word → Word → Meter Bool
  | [],[] => ⟨true,2⟩
  | x::xs,y::ys =>
    if x = y then
      let r := same xs ys
      ⟨r.val,r.ticks+7⟩
    else ⟨false,5⟩
  | _,_ => ⟨false,3⟩

theorem same_spec (x y : Word) : (same x y).val = true ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [same]
  | cons x xs ih =>
    cases y with
    | nil => simp [same]
    | cons y ys => by_cases h : x=y <;> simp [same,h,ih]

theorem same_cost (x y : Word) : (same x y).ticks ≤ 7*x.length+3 := by
  induction x generalizing y with
  | nil => cases y <;> simp [same]
  | cons x xs ih =>
    cases y with
    | nil => simp [same]
    | cons y ys =>
      have := ih ys
      rw [same,List.length_cons]
      split <;> dsimp only <;> omega

variable {M b : ℕ} {k : Code Word} (x : Fin M)

def screen (group w : Word) : Meter (Meta.Frame (Fin M) × Word × Bool) :=
  let v := read x w
  let replay := send x v.val.1 []
  let c := same w replay.val
  let g := same v.val.1.group group
  let n := size v.val.1.data
  let s := sendBody x v.val.1 []
  let ok := c.val && g.val && v.val.2.isEmpty && (n.val == v.val.1.info.payload)
  ⟨(v.val.1,s.val,ok),v.ticks+replay.ticks+c.ticks+g.ticks+n.ticks+s.ticks+24⟩

theorem screen_spec (v : Meta.Frame (Fin M)) (fit : v.fits) :
    let w := Meta.encode x v
    let r := screen x v.group w
    r.val = (v,Meta.signed x v,true) ∧ r.ticks ≤ 3600*(w.length+1) := by
  have a := read_val x v fit []
  have ca := read_cost x v fit []
  rw [List.append_nil] at a ca
  have eq := send_val x v []
  have cb := send_cost x v []
  have cs := sendBody_cost x v []
  have cg := same_cost v.group v.group
  have cc := same_cost (Meta.encode x v) (Meta.encode x v)
  rw [List.append_nil] at eq
  have len : v.data.length = v.info.payload := fit
  have sub : (Meta.signed x v).length ≤ (Meta.encode x v).length := by
    rw [Meta.encode_eq,List.length_append,List.length_append]
    omega
  have small : v.group.length+v.data.length ≤ (Meta.encode x v).length := by
    rw [Meta.length_exact,Meta.contextBits]
    omega
  simp only [screen,a,eq,size_val,size_cost,sendBody_val,List.append_nil,
    (same_spec _ _).2 rfl,List.isEmpty_nil,Bool.true_and]
  constructor
  · rw [len,beq_self_eq_true]
  omega

abbrev Delivery (M : ℕ) := Meta.Record (Fin M) × Meta.Item M × Patch Word Word

structure Receipt (M : ℕ) where
  val : Option (Delivery M)
  ticks : ℕ
  checks : ℕ

def receive (f : Field k) (b : ℕ) (authentic : Meta.Auth M) (group w : Word) : Receipt M :=
  let r := screen x group w
  let v := r.val.1
  if r.val.2.2 then
    if authentic v.info.header.name.1 r.val.2.1 v.auth then
      let p := plan v.info
      let data := getPackets f b p.val v.data
      let ans := if data.val.2.isEmpty then some (v.info,Meta.cachePacket v,data.val.1) else none
      ⟨ans,r.ticks+p.ticks+data.ticks+28,1⟩
    else ⟨none,r.ticks+12,1⟩
  else ⟨none,r.ticks+4,0⟩

variable {f : Field k} {v : Meta.Frame (Fin M)} {xs : Patch Word Word}

theorem receive_spec (ok : Ready f b v xs) (authentic : Meta.Auth M)
    (valid : authentic v.info.header.name.1 (Meta.signed x v) v.auth = true) :
    let w := Meta.encode x v
    let r := receive x f b authentic v.group w
    r.val = some (v.info,Meta.cachePacket v,xs) ∧ r.checks = 1 ∧
      r.ticks ≤ 4000*(w.length+xs.length+1) := by
  obtain ⟨h,c⟩ := screen_spec x v ok.fit
  obtain ⟨eq,le⟩ := getPackets_all ok.good
  rw [← ok.bytes] at eq le
  have fee := ok.slots.2
  have small : v.data.length ≤ (Meta.encode x v).length := by
    rw [Meta.length_exact]
    omega
  simp only [receive,h,valid,ite_true,ok.slots.1,eq,List.isEmpty_nil,true_and]
  omega

theorem receive_eq (ok : Ready f b v xs) (keys : Meta.keyPackets k b v = (xs,[]))
    (authentic : Meta.Auth M)
    (valid : authentic v.info.header.name.1 (Meta.signed x v) v.auth = true) :
    (receive x f b authentic v.group (Meta.encode x v)).val =
      Meta.unpack x authentic v.group k b (Meta.encode x v) := by
  have hit : Meta.accept x authentic v.group (Meta.encode x v) = some v :=
    (Meta.accept_iff ..).mpr ⟨⟨⟨ok.fit,rfl⟩,valid⟩,rfl⟩
  rw [(receive_spec x ok authentic valid).1]
  simp only [Meta.unpack,hit,Option.bind_eq_bind,Option.bind_some,keys]
  rfl

end BeeKEMVariants.Dynamic.D1Wire.Codec
