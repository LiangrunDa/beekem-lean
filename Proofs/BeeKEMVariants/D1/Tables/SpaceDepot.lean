module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceOccupancy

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

def account (d : Store M) (vs : List (Frame M)) :=
  let t := (after vs).book
  t.files + t.people.used + t.forks + linkRows d vs + patchRows d vs + explicitRows d vs

def contexts (vs : List (Frame M)) :=
  retainCost vs (fun v ↦ Meta.contextBits v.group v.auth)

theorem sections (x : Fin M) (vs : List (Frame M)) :
    lengthBits (packets x vs) =
      (vs.map (fun v ↦ Meta.contextBits v.group v.auth)).sum +
      weightBits x vs + (vs.map fun v ↦ v.data.length).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [lengthBits,packets,weightBits,List.map_cons,List.sum_cons,Meta.length_exact]
      at ih ⊢
    omega

structure Storage (x : Fin M) (k : Code Word) (b : ℕ) (us : List Word)
    (vs : List (Frame M)) (d : Store M) : Prop where
  once : ((retained vs).map Delivery.address).Nodup
  exactly : ∀ v, v ∈ retained vs ↔ v ∈ vs
  complete : ∀ v ∈ retained vs, ∃ a, Located x k b vs (after vs) d v (slot vs v) a
  loaded : (occupied d vs).card = (retained vs).length
  vacant : (vacancies d vs).card + (occupied d vs).card = (after vs).book.files
  waiting : (vacancies d vs).card ≤ linkRows d vs
  links : linkRows d vs = refs (retained vs)
  patches : patchRows d vs = retainCost vs (fun v ↦ (Meta.keyPackets k b v).1.length)
  explicit : explicitRows d vs = retainCost vs (fun v ↦ (Wire.names v).length)
  people : (after vs).book.people.used ≤ 2*(occupied d vs).card + linkRows d vs
  forks : (after vs).book.forks ≤ (after vs).book.people.used + (after vs).book.files
  total : account d vs ≤ 6*(occupied d vs).card + 5*linkRows d vs +
    patchRows d vs + explicitRows d vs
  keys : (after vs).book.bits ≤ weightBits x (retained vs)
  raw : rawBits d vs = lengthBits (packets x (retained vs))
  limit : rawBits d vs ≤ lengthBits us
  parts : rawBits d vs = contexts vs + weightBits x (retained vs) + packedBits d vs

theorem storage (r : Report x f b auth fee group pool d us vs out) (unq : Unique pool) :
    Storage x k b us vs out.state := by
  have saved := occupied_count r unq
  have splitEq := split r unq
  obtain ⟨cap,people,keys⟩ := bounds x unq r.batch.source
  obtain ⟨see,cost,bits,explicit⟩ := rows r unq
  obtain ⟨source,small⟩ := raw r unq
  have right : (after vs).book.forks ≤ (after vs).book.people.used + (after vs).book.files :=
    r.batch.net.covers.valid.book.forks_le
  change (after vs).book.files ≤ _ at cap
  change (after vs).book.people.used ≤ _ at people
  refine ⟨nodup (Archive.valid_empty ..) vs,keep unq r.batch.source,
    fun v mem ↦ slot_at r ((keep unq r.batch.source v).mp mem),saved,
    by omega,by omega,see,cost,explicit,by omega,right,?_,keys,source,small,?_⟩
  · unfold account
    dsimp only
    omega
  rw [source,sections,bits]
  rfl

theorem network (unq : Unique pool) (ok : Network x f b auth fee group pool d us) (j : ℕ) :
    let r := run x f b auth fee group d (us.take j)
    ∃ ws, Report x f b auth fee group pool d (us.take j) ws r ∧
      Storage x k b (us.take j) ws r.state := by
  obtain ⟨ws,r,_⟩ := ok.prefixes j
  exact ⟨ws,r,storage r unq⟩

end BeeKEMVariants.Dynamic.Space.Archives
