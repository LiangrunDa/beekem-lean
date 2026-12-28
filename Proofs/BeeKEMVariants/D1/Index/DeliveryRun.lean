module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryStep

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

variable {M b : ℕ} {x : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs : List (Frame M)} {v w : Frame M}
    {h : Handle} {a : Directory.Record M Unit}
variable {f : Codec.Field k} {auth : Meta.Auth M} {fee : Fee M} {group : Word}

structure Result (M : ℕ) where
  state : Store M
  code : ℕ
  keys : ℕ
  frames : ℕ
  control : ℕ
  checks : ℕ
  inside : ℕ

def Result.localCost (out : Result M) := out.code + out.keys + out.frames + out.control
def Result.total (out : Result M) := out.localCost + out.inside

def combine (a : Step M) (tail : Result M) : Result M :=
  ⟨tail.state,a.code+tail.code+10,a.keys+tail.keys,a.frames+tail.frames+1,
    tail.control+24,a.checks+tail.checks,a.inside+tail.inside⟩

def run (x : Fin M) (f : Codec.Field k) (b : ℕ) (auth : Meta.Auth M)
    (fee : Fee M) (group : Word) (d : Store M) : List Word → Result M
  | [] => ⟨d,1,0,1,1,0,0⟩
  | u :: us =>
    let a := step d x f b auth fee group u
    combine a (run x f b auth fee group a.state us)

def lengthBits (us : List Word) := (us.map List.length).sum

def weightBits (x : Fin M) (vs : List (Frame M)) :=
  (vs.map fun v ↦ Meta.metadataBits x v.info).sum

def verifiedCost (x : Fin M) (fee : Fee M) (vs : List (Frame M)) :=
  (vs.map (internal x fee)).sum

def packets (x : Fin M) (vs : List (Frame M)) := vs.map (Meta.encode x)

theorem run_append (x : Fin M) (f : Codec.Field k) (b : ℕ) (auth : Meta.Auth M)
    (fee : Fee M) (group : Word) (d : Store M) (us ws : List Word) :
    (run x f b auth fee group d (us ++ ws)).state =
      (run x f b auth fee group (run x f b auth fee group d us).state ws).state := by
  induction us generalizing d with
  | nil => rfl
  | cons u us ih =>
    rw [List.cons_append,run]
    exact ih (step d x f b auth fee group u).state

theorem codec_all (x : Fin M) (f : Codec.Field k) (b : ℕ) (auth : Meta.Auth M)
    (fee : Fee M) (group : Word) (d : Store M) (us : List Word) :
    let out := run x f b auth fee group d us
    let code := Codec.receiveAll x f b auth group us
    out.code = code.ticks ∧ out.checks = code.val.2 ∧ out.control = 24*us.length+1 := by
  induction us generalizing d with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons u us ih =>
    obtain ⟨rate,count,_⟩ := step_codec d x f b auth fee group u
    obtain ⟨time,times,ctrl⟩ := ih (step d x f b auth fee group u).state
    simp only [run,combine,Codec.receiveAll,rate,count,time,times,ctrl,List.length_cons]
    exact ⟨trivial,trivial,by omega⟩

theorem valid_decode (valid : ∀ v ∈ vs, Certified x f b auth group v) :
    (packets x vs).map (Meta.accept x auth group) = vs.map some := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [packets,List.map_cons,List.map_cons,(valid _ (List.mem_cons_self ..)).accept]
    exact congrArg (some v :: ·) (ih (fun _ h ↦ valid _ (List.mem_cons_of_mem _ h)))

structure Exact (d : Store M) (x : Fin M) (fee : Fee M) (vs : List (Frame M))
    (out : Result M) : Prop where
  state : out.state.localDir = (d.localDir.run (vs.map some)).1
  frames : out.frames = (d.localDir.run (vs.map some)).2
  checks : out.checks = vs.length
  inside : out.inside = verifiedCost x fee vs
  code : out.code ≤ 8000*lengthBits (packets x vs)+10*vs.length+1
  keys : out.keys ≤ 52*weightBits x vs

theorem run_exact (valid : ∀ v ∈ vs, Certified x f b auth group v) (fee : Fee M) (d : Store M) :
    Exact d x fee vs (run x f b auth fee group d (packets x vs)) := by
  induction vs generalizing d with
  | nil => exact ⟨rfl,rfl,rfl,rfl,le_rfl,le_rfl⟩
  | cons v vs ih =>
    let a := step d x f b auth fee group (Meta.encode x v)
    have one : Received d x k b fee v a := (valid _ (List.mem_cons_self ..)).received d fee
    have tail := ih (fun _ h ↦ valid _ (List.mem_cons_of_mem _ h)) a.state
    have eq := tail.state
    have frames := tail.frames
    rw [one.dir] at eq frames
    refine ⟨eq,?_,?_,?_,?_,?_⟩
    · exact congrArg₂ (fun i j ↦ i+j+1) one.frames frames
    · change a.checks + (run x f b auth fee group a.state (packets x vs)).checks = _
      rw [one.calls,tail.checks,List.length_cons,Nat.add_comm]
    · change a.inside + (run x f b auth fee group a.state (packets x vs)).inside = _
      rw [one.inside,tail.inside]
      simp only [verifiedCost,List.map_cons,List.sum_cons]
    · have code := one.code
      have rest := tail.code
      change a.code + (run x f b auth fee group a.state (packets x vs)).code + 10 ≤ _
      simp only [lengthBits,packets,List.map_cons,List.sum_cons,List.length_cons] at rest ⊢
      omega
    have head := one.keys
    have later := tail.keys
    change a.keys + (run x f b auth fee group a.state (packets x vs)).keys ≤ _
    simp only [weightBits,List.map_cons,List.sum_cons] at later ⊢
    omega

end BeeKEMVariants.Dynamic.Delivery
