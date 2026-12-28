module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryRead

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

variable {M b : ℕ} {x : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs : List (Frame M)} {v w : Frame M}
    {h : Handle} {a : Directory.Record M Unit}
variable {f : Codec.Field k} {auth : Meta.Auth M} {fee : Fee M} {group : Word}

structure Reply (M : ℕ) where
  slot : Handle
  target : Option ℕ
  positions : List (Option Handle)
  added : Bool

def reply (a : Depot.ReadyInput M) : Reply M :=
  ⟨a.slot,a.target,a.positions,a.added⟩

structure Step (M : ℕ) where
  state : Store M
  answer : Option (Reply M)
  code : ℕ
  keys : ℕ
  frames : ℕ
  checks : ℕ
  inside : ℕ

def step (d : Store M) (x : Fin M) (f : Codec.Field k) (b : ℕ)
    (auth : Meta.Auth M) (fee : Fee M) (group u : Word) : Step M :=
  let r := inspect x f b auth fee group u
  match r.file with
  | none => ⟨d,none,r.ticks,0,1,r.count,r.inside⟩
  | some a =>
    let out := process d.localDir a.frame
    ⟨d.save out.val a,some (reply out.val),r.ticks,out.ticks,out.val.frames+1,r.count,r.inside⟩

theorem step_codec (d : Store M) (x : Fin M) (f : Codec.Field k) (b : ℕ)
    (auth : Meta.Auth M) (fee : Fee M) (group u : Word) :
    let out := step d x f b auth fee group u
    let codec := Codec.receive x f b auth group u
    out.code = codec.ticks ∧ out.checks = codec.checks ∧
      (codec.val = none → out.state = d ∧ out.answer = none ∧ out.keys = 0) := by
  rw [← inspect_eq x f b auth fee group u]
  simp only [step,Checked.project]
  cases (inspect x f b auth fee group u).file with
  | none => exact ⟨rfl,rfl,fun _ ↦ ⟨rfl,rfl,rfl⟩⟩
  | some a => exact ⟨rfl,rfl,fun e ↦ by contradiction⟩

structure Received (d : Store M) (x : Fin M) (k : Code Word) (b : ℕ) (fee : Fee M)
    (v : Frame M) (r : Step M) : Prop where
  state : r.state = d.commit (expected x k b v)
  answer : r.answer = some (reply (d.localDir.process v))
  dir : r.state.localDir = (d.localDir.collect (some v)).1
  frames : r.frames = (d.localDir.collect (some v)).2
  calls : r.checks = 1
  inside : r.inside = internal x fee v
  code : r.code ≤ 8000*(Meta.encode x v).length
  keys : r.keys ≤ 52*Meta.metadataBits x v.info

theorem Certified.received (c : Certified x f b auth group v) (d : Store M) (fee : Fee M) :
    Received d x k b fee v (step d x f b auth fee group (Meta.encode x v)) := by
  obtain ⟨file,_,count,work,ticks⟩ := c.receive fee
  obtain ⟨eq,price⟩ := process_eq d.localDir x v
  simp only [step,file]
  refine ⟨rfl,?_,?_,?_,count,work,ticks,price⟩
  · exact congrArg (fun a ↦ some (reply a)) eq
  · exact congrArg Depot.ReadyInput.state eq
  exact congrArg (fun a ↦ a.frames+1) eq

structure Entered (x : Fin M) (k : Code Word) (b : ℕ) (pool : Frame M → Prop)
    (vs : List (Frame M)) (s : IndexState M) (v : Frame M) (out : Step M) (r : Reply M) :
    Prop where
  answer : out.answer = some r
  covers : Covers x k b pool (vs++[v]) (Wire.process s v).state out.state
  address : (Wire.process s v).state.book.resolve (Delivery.address v) = some r.slot
  present : out.state.openAt r.slot = some (expected x k b v)
  first : r.added = true ↔ v ∉ vs
  target : r.target = (Wire.who v).bind
    (fun y ↦ (Wire.process s v).state.book.people.lookup (person y))
  positions : r.positions =
    (Wire.names v).map (fun e ↦ (Wire.process s v).state.book.resolve (.inl e))

theorem Received.entered {out : Step M} (r : Received d x k b fee v out)
    (ok : Covers x k b pool vs s d) (unq : Unique pool) (made : pool v) :
    Entered x k b pool vs s v out (reply (d.localDir.process v)) := by
  have act := Depot.process_eq ok.layout ok.valid v
  have done := Wire.process_spec ok.valid v
  have loaded := ok.advance made
  rw [← r.state] at loaded
  have slot : (Wire.process s v).state.book.resolve (address v) =
      some (d.localDir.process v).slot := done.packet.trans (congrArg some act.slot.symm)
  refine ⟨r.answer,loaded,slot,?_,?_,act.target.trans done.target,act.positions.trans done.leaves⟩
  · have read := loaded.read unq made slot
    rw [ite_eq_left (List.mem_append_right _ (List.mem_singleton_self v))] at read
    exact read
  rw [reply,act.added,done.added]
  exact ok.not_yet unq made

end BeeKEMVariants.Dynamic.Delivery
