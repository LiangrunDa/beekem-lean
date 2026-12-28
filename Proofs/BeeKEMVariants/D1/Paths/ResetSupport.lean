module

public import Proofs.BeeKEMVariants.D1.Paths.ResetPool

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {U V : Type} {M Q i n m : ℕ} {q : Fin Q} {g : Variants.C1.History (Fin M)}
  {s : View} {x : Fin M} {w : Version Q M} {f : Frame Q M}

section
open D1Pool

theorem support_count {p : State U V} (ok : Valid p n) (ks : Finset U)
    (support : ∀ x, x ∈ ks ↔ ∃ v, read p x = some v) : n = ks.card := by
  let idOf := fun x ↦ (locate p x).getD 0
  have located (x : U) (mem : x ∈ ks) : locate p x = some (idOf x) := by
    obtain ⟨v,hit⟩ := (support x).mp mem
    unfold idOf
    cases eq : locate p x with
    | none =>
      rw [(ok.locate_none x).mp eq] at hit
      contradiction
    | some i => rfl
  have dist : Set.InjOn idOf ↑ks := by
    intro x hx y hy eq
    exact ok.unique (located x hx) (by rw [eq]; exact located y hy)
  obtain ⟨l,_,chain,nd,bound,all,sz⟩ := ok.holes
  have disj : Disjoint (ks.image idOf) l.toFinset := by
    apply Finset.disjoint_left.mpr
    intro i hi hm
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact ok.not_hole (located x hx) chain (List.mem_toFinset.mp hm)
  have union : ks.image idOf ∪ l.toFinset = Finset.range p.h.top := by
    ext i
    rw [Finset.mem_union,Finset.mem_range,List.mem_toFinset]
    constructor
    · rintro (hit | inl)
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hit
        exact (ok.live _ _ (located x hx)).1
      exact bound i inl
    intro lt
    rcases all i lt with m | ⟨x,hx⟩
    · exact .inr m
    obtain ⟨_,v,node⟩ := ok.live _ _ hx
    have mem := (support x).mpr ⟨v,by rw [D1Pool.read,hx,Option.bind_some,node]; rfl⟩
    exact .inl (Finset.mem_image.mpr ⟨x,mem,Option.some.inj ((located x mem).symm.trans hx)⟩)
  have count := congrArg Finset.card union
  rw [Finset.card_union_of_disjoint disj,Finset.card_image_iff.mpr dist,
    List.toFinset_card_of_nodup nd,Finset.card_range] at count
  omega

end

theorem Coherent.tables {t : Tables M} (ok : Coherent x q g s w f)
    (birth : D1Pool.Valid t.byBirth n) (owner : D1Pool.Valid t.byOwner m)
    (pos : D1Pool.read t.byBirth = f.pos) (addr : D1Pool.read t.byOwner = f.addr) :
    t.matchesFrame f := by
  have born : n = (roster g s).card := by
    apply support_count birth
    intro j
    rw [pos]
    constructor
    · intro member
      obtain ⟨i,hi,hit⟩ := ok.fit.locate member
      exact ⟨i,(ok.index _ _).mpr ⟨hi,hit⟩⟩
    rintro ⟨i,hit⟩
    obtain ⟨hi,he⟩ := (ok.index j i).mp hit
    exact ok.fit.mem_of_leaf hi he
  have user : m = (members g s).card := by
    apply support_count owner
    intro y
    rw [addr,ok.table,address_exists,mem_members]
  rw [card_members] at user
  rw [ok.fit.count] at born user
  refine ⟨?_,pos,addr⟩
  rw [ok.size]
  exact ⟨born ▸ birth,user ▸ owner⟩

end BeeKEMVariants.Dynamic.D1Reset
