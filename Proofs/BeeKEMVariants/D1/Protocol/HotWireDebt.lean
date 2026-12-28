module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWire

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

def record (earlier : Finset (Name (Fin M))) (body : List (Ref (Fin M))) :=
  let fresh := (body.filterMap Sum.getLeft?).toFinset
  if (body.filterMap Sum.getRight?).isEmpty then fresh else fresh ∪ earlier

def entries : List (Note (Fin M) Unit) → Finset (Name (Fin M))
  | [] => ∅
  | p :: ps => record (entries ps) p.body

theorem links_eq (f : ℕ → Name (Fin M)) (rs : List Head.Link) :
    ((links f rs).filterMap Sum.getLeft?).toFinset = (Head.Fan.raw rs).image f ∧
    (links f rs).filterMap Sum.getRight? = rs.filterMap Head.Fan.aux := by
  induction rs with
  | nil => simp [links,Head.Fan.raw]
  | cons h t ih =>
    cases h with
    | real k =>
      refine ⟨?_,ih.2⟩
      change (f k :: (links f t).filterMap Sum.getLeft?).toFinset =
        (k :: t.filterMap Head.Fan.real).toFinset.image f
      rw [List.toFinset_cons,List.toFinset_cons,Finset.image_insert,ih.1]
      rfl
    | note k => exact ⟨ih.1,congrArg (List.cons k) ih.2⟩

theorem entries_eq (f : ℕ → Name (Fin M)) (ps : Head.Archive (Fin M) Unit) :
    entries (ps.map (note f)) = (Head.Fan.segment ps).image f := by
  induction ps with
  | nil => simp [entries,Head.Fan.segment]
  | cons p ps ih =>
    obtain ⟨real,aux⟩ := links_eq f p.body
    simp only [List.map_cons,entries,record,note,real,aux,Head.Fan.segment,ih]
    split
    · rfl
    rw [Finset.image_union]

theorem segment_inside {ps : Head.Archive (Fin M) Unit} {s : View}
    {sign : Head.Sign (Fin M) Unit} {y : Fin M} (ok : Head.Signed sign y s ps) :
    Head.Fan.segment ps ⊆ s := by
  induction ok with
  | nil => exact Finset.empty_subset _
  | @cons ps body _ _ safe ih =>
    have sub : Head.Fan.raw body ⊆ s := by
      intro j hj
      obtain ⟨r,mem,eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hj)
      cases r with
      | real k =>
        obtain rfl : k = j := Option.some.inj eq
        exact safe _ mem
      | note _ => contradiction
    rw [Head.Fan.segment]
    split
    · exact sub
    exact Finset.union_subset sub ih

def notes (n : ℕ) (b : Fin Q) (e : Event (Fin M)) :=
  (station tr b e).files.map (note (address (tr.base n).state))

theorem notes_in (le : b.val ≤ n) (bound : n ≤ Q) (e : Event (Fin M)) :
    ∀ p ∈ notes tr n b e, D1Wire.Meta.pool tr n (.aux p) := by
  intro p hp
  obtain ⟨k,mem,rfl⟩ := List.mem_map.mp hp
  exact .aux (D1Wire.Meta.retain tr le bound e.author mem)

def remaining (n : ℕ) (b : Fin Q) (e : Event (Fin M)) (x : Fin M) :=
  entries (notes tr n b e) \ D1Paid.received (tr.base n).state x

theorem remaining_eq (le : b.val ≤ n) (bound : n ≤ Q) (e : Event (Fin M)) (x : Fin M) :
    (remaining tr n b e x).card = owed tr n b e x := by
  let st := (tr.base n).state
  let u := Head.Fan.segment (station tr b e).files
  have ok := (tr.sound n bound).valid
  have sub : u ⊆ st.hist.seen := (segment_inside
    (D1Wire.Meta.paper_scope tr b.isLt.le e.author)).trans
    (((tr.base b.val).state.hist.sub e.author).trans (Home.progress tr le bound).hist.seen)
  have eq : remaining tr n b e x = (u \ st.hist.inbox x).image (address st) := by
    rw [remaining,notes,entries_eq]
    change u.image (address st) \ D1Paid.received st x = _
    ext a
    constructor
    · intro ha
      obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp mem
      exact Finset.mem_image.mpr ⟨k,Finset.mem_sdiff.mpr ⟨hk,fun p ↦
        miss (Finset.mem_image_of_mem _ p)⟩,rfl⟩
    intro ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp hk
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ mem,?_⟩
    intro bad
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp bad
    exact miss ((address_injective ok (st.hist.sub x hj) (sub mem) h) ▸ hj)
  rw [eq]
  apply Finset.card_image_of_injOn
  intro j hj k hk
  exact address_injective ok (sub (Finset.mem_sdiff.mp hj).1) (sub (Finset.mem_sdiff.mp hk).1)

theorem named_scan (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q) (x : Fin M) :
    scan (D1Paid.done (D1Paid.received (tr.base n).state x))
      (decide ((remaining tr n b e x).card = 0)) (refs tr b e) = true ↔
      (tr.base n).state.hist.dag.past (tr.idx b).state.hist.rank ⊆
        (tr.base n).state.hist.inbox x := by
  rw [remaining_eq tr prior.le bound]
  exact scan_eq tr pub prior bound x

end Proofs.BeeKEM.Variants.C1.HotWire
