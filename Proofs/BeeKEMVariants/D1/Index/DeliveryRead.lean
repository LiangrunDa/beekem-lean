module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryAdvance

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

variable {M b : ℕ} {x : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs : List (Frame M)} {v w : Frame M}
    {h : Handle} {a : Directory.Record M Unit}

structure Found (M : ℕ) where
  slot : Option Handle
  content : Option (Original M)
  keys : ℕ
  frames : ℕ

def Store.seek (d : Store M) (p : Id M) : Found M :=
  let k := nameKey p
  let a := d.localDir.dirs.query k.val.1 k.val.2
  ⟨a.1,a.1.bind d.openAt,k.ticks,a.2+4⟩

theorem Covers.seek (ok : Covers x k b pool vs s d) (p : Id M) :
    let r := d.seek p
    r.slot = s.book.resolve p ∧ r.content = r.slot.bind d.openAt ∧
      r.keys ≤ 30*weight p ∧ r.frames ≤ 4*weight p+16 := by
  obtain ⟨key,cost⟩ := nameKey_eq p
  obtain ⟨found,steps⟩ := ok.valid.book.search p
  simp only [Store.seek,key,Device.query_eq ok.layout.table ok.valid.book]
  exact ⟨found,trivial,cost,Nat.add_le_add_right steps 4⟩

def Correct (x : Fin M) (k : Code Word) (b : ℕ) (vs : List (Frame M))
    (p : Id M) (o : Option (Original M)) :=
  (∀ v ∈ vs, address v = p → o = some (expected x k b v)) ∧
    (o = none ↔ ∀ v ∈ vs, address v ≠ p)

theorem Covers.correct (ok : Covers x k b pool vs s d) (unique : Unique pool)
    {p : Id M} (slot : s.book.resolve p = some h) :
    Correct x k b vs p (d.openAt h) := by
  have hit (v : Frame M) (mem : v ∈ vs) (eq : address v = p) :
      d.openAt h = some (expected x k b v) := by
    have read := ok.read unique (ok.all v mem) (eq.symm ▸ slot :
      s.book.resolve (address v) = some h)
    rwa [ite_eq_left mem] at read
  refine ⟨hit,fun missing v mem eq ↦ ?_,?_⟩
  · have bad := (hit v mem eq).symm.trans missing
    contradiction
  intro absent
  have none := (ok.miss p).mpr absent
  rw [Archive.read,slot,Option.bind_some] at none
  rw [Store.openAt,ok.layout.cell _ (ok.valid.book.hit slot),none]
  rfl

theorem Covers.search (ok : Covers x k b pool vs s d) (unique : Unique pool) (p : Id M) :
    Correct x k b vs p (d.seek p).content := by
  obtain ⟨eq,answer,_⟩ := ok.seek p
  rw [answer,eq]
  cases slot : s.book.resolve p with
  | some h => exact ok.correct unique slot
  | none =>
    have gap : s.read p = none := by rw [Archive.read,slot]; rfl
    have absent := (ok.miss p).mp gap
    exact ⟨fun v mem e ↦ False.elim (absent v mem e), iff_of_true rfl absent⟩

def Store.gather (d : Store M) : List Handle → Codec.Meter (List (Option (Original M)))
  | [] => ⟨[],1⟩
  | h :: hs =>
    let entry := d.openAt h
    let more := d.gather hs
    ⟨entry :: more.val,more.ticks + 10⟩

theorem Covers.gather (ok : Covers x k b pool vs s d) (unique : Unique pool)
    {ps : List (Id M)} {hs : List Handle} (linked : Archive.Wired s.book ps hs) :
    List.Forall₂ (Correct x k b vs) ps (d.gather hs).val ∧
      (d.gather hs).ticks = 10*ps.length+1 := by
  induction linked with
  | nil => exact ⟨.nil,rfl⟩
  | cons hit _ ih =>
    exact ⟨.cons (ok.correct unique hit) ih.1,by
      rw [Store.gather,List.length_cons]
      dsimp only
      rw [ih.2]
      omega⟩

structure Located (x : Fin M) (k : Code Word) (b : ℕ) (vs : List (Frame M))
    (s : IndexState M) (d : Store M) (v : Frame M) (h : Handle)
    (a : Directory.Record M Unit) : Prop where
  named : s.book.resolve (address v) = some h
  live : s.book.live h
  localCell : d.localDir.cell h = some a
  packet : a.packet = Meta.cachePacket v
  raw : d.openAt h = some (expected x k b v)
  wired : Archive.Wired s.book (Meta.cachePacket v).refs a.links
  links : List.Forall₂ (Correct x k b vs) (Meta.cachePacket v).refs (d.gather a.links).val
  scan : (d.gather a.links).ticks = 10*(Meta.cachePacket v).refs.length+1

theorem Covers.locate (ok : Covers x k b pool vs s d) (unique : Unique pool)
    (mem : v ∈ vs) : ∃ h a, Located x k b vs s d v h a := by
  obtain ⟨h,a,slot,loaded,packet,raw⟩ := ok.contents unique mem
  have live := ok.valid.live loaded
  have cell := (ok.layout.cell _ live).trans loaded
  have wired := ok.valid.links loaded
  rw [packet] at wired
  obtain ⟨links,scan⟩ := ok.gather unique wired
  exact ⟨h,a,slot,live,cell,packet,by rw [Store.openAt,cell]; exact raw,wired,links,scan⟩

end BeeKEMVariants.Dynamic.Delivery
