module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceDirectory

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

def handles (book : Book) : Finset Handle :=
  (Finset.range book.people.used).biUnion fun i ↦
    (Finset.range (book.folder i).used).image (Handle.mk i)

theorem handles_iff (book : Book) (h : Handle) : h ∈ handles book ↔ book.live h := by
  cases h
  simp [handles,Finset.mem_biUnion,Book.live]

theorem handle_count (book : Book) : (handles book).card = book.files := by
  rw [handles,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_image_of_injective _ (fun _ _ eq ↦ (Handle.mk.inj eq).2),
      Finset.card_range]
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro p hi hj
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨t,_,eq⟩ := Finset.mem_image.mp hj
  exact ne (Handle.mk.inj eq.symm).1

def after (vs : List (Frame M)) := extend (blank M) vs

def slot (vs : List (Frame M)) (v : Frame M) :=
  ((after vs).book.resolve (address v)).getD ⟨0,0⟩

def occupied (d : Store M) (vs : List (Frame M)) :=
  (handles (after vs).book).filter fun h ↦ (d.localDir.cell h).isSome

def vacancies (d : Store M) (vs : List (Frame M)) :=
  (handles (after vs).book).filter fun h ↦ !(d.localDir.cell h).isSome

theorem slot_at (r : Report x f b auth fee group pool d us vs out) (mem : v ∈ vs) :
    ∃ a, Located x k b vs (after vs) out.state v (slot vs v) a := by
  obtain ⟨h,a,found⟩ := r.loaded v mem
  have eq : slot vs v = h := by rw [slot,after,found.named]; rfl
  exact ⟨a,eq.symm ▸ found⟩

theorem occupied_iff (r : Report x f b auth fee group pool d us vs out)
    (unq : Unique pool) (h : Handle) :
    h ∈ occupied out.state vs ↔ h ∈ (retained vs).map (slot vs) := by
  constructor
  · intro mem
    obtain ⟨used,has⟩ := Finset.mem_filter.mp mem
    have live := (handles_iff _ _).mp used
    obtain ⟨a,present⟩ := Option.isSome_iff_exists.mp has
    have good := r.batch.net.covers
    have installed : (after vs).cell h = some a := (good.layout.cell _ live).symm.trans present
    obtain ⟨v,mem,packet,_⟩ := good.origin installed
    rw [List.nil_append] at mem
    have addr := good.valid.id installed
    rw [packet] at addr
    exact List.mem_map.mpr ⟨v,(keep unq r.batch.source v).mpr mem,by
      rw [slot,after,Delivery.address,addr]; rfl⟩
  intro paid
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp paid
  obtain ⟨a,found⟩ := slot_at r ((keep unq r.batch.source v).mp mem)
  exact Finset.mem_filter.mpr ⟨(handles_iff _ _).mpr found.live,by rw [found.localCell]; rfl⟩

theorem occupied_count (r : Report x f b auth fee group pool d us vs out)
    (unq : Unique pool) : (occupied out.state vs).card = (retained vs).length := by
  have eq : occupied out.state vs = ((retained vs).map (slot vs)).toFinset := by
    ext a
    exact (occupied_iff r unq a).trans List.mem_toFinset.symm
  rw [eq,List.toFinset_card_of_nodup,List.length_map]
  have nd : ((retained vs).map address).Nodup := nodup (Archive.valid_empty ..) vs
  apply (nd.of_map _).map_on
  intro v hv w hw same
  obtain ⟨a,av⟩ := slot_at r ((keep unq r.batch.source v).mp hv)
  obtain ⟨b,bw⟩ := slot_at r ((keep unq r.batch.source w).mp hw)
  refine unq (r.batch.source v ((keep unq r.batch.source v).mp hv))
    (r.batch.source w ((keep unq r.batch.source w).mp hw)) ?_
  exact r.batch.net.covers.valid.book.resolve_unique
    (av.named.trans (congrArg some same)) bw.named

theorem split (r : Report x f b auth fee group pool d us vs out)
    (unq : Unique pool) :
    (retained vs).length + (vacancies out.state vs).card = (after vs).book.files := by
  rw [← occupied_count r unq,← handle_count,occupied,vacancies]
  simpa using Finset.card_filter_add_card_filter_not (s := handles (after vs).book)
    (fun j ↦ (out.state.localDir.cell j).isSome = true)

end BeeKEMVariants.Dynamic.Space.Archives
