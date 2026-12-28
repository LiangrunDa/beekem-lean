module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceStored

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space.Archives

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory Delivery

variable {M b : ℕ} {x y : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs ws : List (Frame M)} {v w : Frame M}
    {h : Handle} {a : Directory.Record M Unit}

variable {f : Codec.Field k} {auth : Meta.Auth M} {fee : Fee M} {group : Word}
    {us : List Word} {out : Result M}

def fileCost (d : Store M) (vs : List (Frame M))
    (cost : Directory.Record M Unit → Original M → ℕ) : ℕ :=
  ∑ h ∈ occupied d vs, ((d.localDir.cell h).bind fun r ↦
    (d.openAt h).map (cost r)).getD 0

def retainCost (vs : List (Frame M)) (cost : Frame M → ℕ) := ((retained vs).map cost).sum

theorem project (r : Report x f b auth fee group pool d us vs out)
    (unq : Unique pool) (cost : Directory.Record M Unit → Original M → ℕ)
    (read : Frame M → ℕ)
    (pointwise : ∀ v ∈ retained vs, ∀ h a, Located x k b vs (after vs) out.state v h a →
      cost a (expected x k b v) = read v) :
    fileCost out.state vs cost = retainCost vs read := by
  have eq : occupied out.state vs = ((retained vs).map (slot vs)).toFinset := by
    ext a
    exact (occupied_iff r unq a).trans List.mem_toFinset.symm
  have nd : ((retained vs).map (slot vs)).Nodup := by
    have nd : ((retained vs).map address).Nodup := nodup (Archive.valid_empty ..) vs
    apply (nd.of_map _).map_on
    intro v hv w hw same
    obtain ⟨a,av⟩ := slot_at r ((keep unq r.batch.source v).mp hv)
    obtain ⟨b,bw⟩ := slot_at r ((keep unq r.batch.source w).mp hw)
    refine unq (r.batch.source v ((keep unq r.batch.source v).mp hv))
      (r.batch.source w ((keep unq r.batch.source w).mp hw)) ?_
    exact r.batch.net.covers.valid.book.resolve_unique
      (av.named.trans (congrArg some same)) bw.named
  rw [fileCost,eq,List.sum_toFinset _ nd,List.map_map,retainCost]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v mem
  obtain ⟨a,valid⟩ := slot_at r ((keep unq r.batch.source v).mp mem)
  simp only [Function.comp_apply,valid.localCell,Option.bind_some,valid.raw,
    Option.map_some,Option.getD_some]
  exact pointwise v mem _ _ valid

def rawBits (d : Store M) (vs : List (Frame M)) :=
  fileCost d vs fun _ file ↦ file.raw.length

def linkRows (d : Store M) (vs : List (Frame M)) :=
  fileCost d vs fun info _ ↦ info.links.length

def patchRows (d : Store M) (vs : List (Frame M)) :=
  fileCost d vs fun _ file ↦ file.patch.length

def packedBits (d : Store M) (vs : List (Frame M)) :=
  fileCost d vs fun _ file ↦ file.frame.data.length

def explicitRows (d : Store M) (vs : List (Frame M)) :=
  fileCost d vs fun _ file ↦ (Wire.names file.frame).length

theorem raw (r : Report x f b auth fee group pool d us vs out)
    (unq : Unique pool) :
    rawBits out.state vs = lengthBits (packets x (retained vs)) ∧
      rawBits out.state vs ≤ lengthBits us := by
  have eq : rawBits out.state vs = lengthBits (packets x (retained vs)) := by
    rw [rawBits,project r unq _ (fun v ↦ (Meta.encode x v).length) (fun _ _ _ _ _ ↦ rfl)]
    simp only [retainCost,lengthBits,packets,List.map_map,Function.comp_def]
  refine ⟨eq,?_⟩
  rw [eq,← r.batch.canonical]
  exact List.Sublist.sum_le_sum
    (((subsequence (blank M) vs).map (Meta.encode x)).map List.length) (fun _ _ ↦ Nat.zero_le _)

theorem rows (r : Report x f b auth fee group pool d us vs out) (unq : Unique pool) :
    linkRows out.state vs = refs (retained vs) ∧
    patchRows out.state vs = retainCost vs (fun v ↦ (Meta.keyPackets k b v).1.length) ∧
    packedBits out.state vs = retainCost vs (fun v ↦ v.data.length) ∧
    explicitRows out.state vs = retainCost vs (fun v ↦ (Wire.names v).length) := by
  unfold linkRows patchRows packedBits explicitRows
  refine ⟨project r unq _ (fun v ↦ (Meta.cachePacket v).refs.length) ?_,
    project r unq _ _ (fun _ _ _ _ _ ↦ rfl),project r unq _ _ (fun _ _ _ _ _ ↦ rfl),
    project r unq _ _ (fun _ _ _ _ _ ↦ rfl)⟩
  exact fun _ _ _ _ valid ↦ valid.wired.length_eq.symm

end BeeKEMVariants.Dynamic.Space.Archives
