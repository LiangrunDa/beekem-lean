module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceDepot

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

def readRaw (x : Fin M) (k : Code Word) (b : ℕ) (u : Word) : Option (Original M) :=
  (Meta.checked x u).map fun v ↦ ⟨v,(Meta.keyPackets k b v).1,u⟩

theorem accepted (r : Report x f b auth fee group pool d us vs out)
    (mem : v ∈ vs) :
    Meta.accept x auth group (Meta.encode x v) = some v := by
  have seen : some v ∈ us.map (Meta.accept x auth group) := by
    rw [r.batch.accepted]
    exact List.mem_map.mpr ⟨v,mem,rfl⟩
  obtain ⟨u,_,ok⟩ := List.mem_map.mp seen
  rw [((Meta.accept_iff ..).mp ok).1.1.2]
  exact ok

theorem readback (r : Report x f b auth fee group pool d us vs out)
    (unq : Unique pool) (used : h ∈ occupied out.state vs) :
    ∃ v ∈ retained vs, ∃ a, Located x k b vs (after vs) out.state v h a ∧
      readRaw x k b (Meta.encode x v) = out.state.openAt h ∧
      Meta.accept x auth group (Meta.encode x v) = some v := by
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp ((occupied_iff r unq h).mp used)
  have seen := (keep unq r.batch.source v).mp mem
  obtain ⟨a,loc⟩ := slot_at r seen
  have good := accepted r seen
  have checked := (Meta.checked_iff ..).mpr ((Meta.accept_iff ..).mp good).1.1
  refine ⟨v,mem,a,loc,?_,good⟩
  rw [loc.raw,readRaw,checked]
  rfl

theorem archive_exact (r : Report x f b auth fee group pool d us vs out)
    (unq : Unique pool) (used : h ∈ occupied out.state vs) :
    ((out.state.openAt h).map Original.raw).bind (readRaw x k b) = out.state.openAt h := by
  obtain ⟨v,_,a,loc,decode,_⟩ := readback r unq used
  refine Eq.trans ?_ decode
  rw [loc.raw,Option.map_some,Option.bind_some]
  rfl

end BeeKEMVariants.Dynamic.Space.Archives
