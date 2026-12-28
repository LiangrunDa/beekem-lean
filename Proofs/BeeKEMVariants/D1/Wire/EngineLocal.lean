module

public import Proofs.BeeKEMVariants.D1.Wire.EngineInstall

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open Birth Heap Roster D1Traverse.Address

variable {Q M i j : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} {bank : Bank Q} {e : ℕ → Fin Q}

def pick (bank : Bank Q) (now : Fin Q) (r : Ref Q) : Hint :=
  if r.1 = now then none else bank r

def locate (f : Fin Q → Bool) (e : ℕ → Fin Q) : Symbol Q M → Ref Q
  | .inl j => (e j,0)
  | .inr a =>
    let p := finProdFinEquiv.symm a
    (proofSlot f e p.1,p.2.val)

theorem locate_parent {f : Fin Q → Bool} (found : lookup f j = some q)
    (e : ℕ → Fin Q) (M i : ℕ) : locate f e (names M q i) = (e j,M-i) := by
  simp [locate,names,parent,slot,proofSlot,(lookup_iff.mp found).2]

theorem repr_lookup (f : α → Word) (g : γ → Word) (xs : Patch α γ) (o : ℕ) :
    (represent f g xs).lookup o = (xs.lookup o).map (render f g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((x.1,render f g x.2) :: represent f g xs).lookup o = _
    rcases x with ⟨i,u⟩
    simp only [List.lookup_cons,ih]
    split <;> rfl

variable (f : α → Word) (g : γ → Word) (tr : Trace Q M α β γ A)

def inbox (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  (tr.idx q).state.hist.inbox a.author

def Slots (q : Fin Q) (a : Variants.C1.Event (Fin M)) (e : ℕ → Fin Q) :=
  Distinct e (insert (tr.idx q).state.hist.rank (inbox tr q a))

def Loaded (q : Fin Q) (a : Variants.C1.Event (Fin M)) (e : ℕ → Fin Q) (bank : Bank Q) :=
  Resident bank e M (oldPackets f g tr q a.author) (inbox tr q a)

def needed (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  outside (Recover.scrub (tr.frame q)) (tr.idx q).state.hist.rank (inbox tr q a)
    (oldPackets f g tr q a.author)

def address (q : Fin Q) (e : ℕ → Fin Q) (i : ℕ) :=
  locate tr.flags e (D1Path.label ((tr.frame q).nodes i))

theorem Slots.other (ok : Slots tr q a e) (mem : j ∈ inbox tr q a) :
    e j ≠ e (tr.idx q).state.hist.rank := by
  have ne := ((tr.idx q).state.hist.before ((tr.idx q).state.hist.sub a.author mem)).ne
  exact fun h ↦ ne (ok j (Finset.mem_insert_of_mem mem) _ (Finset.mem_insert_self ..) h)

theorem slots_possible (pub : tr.Posted q a) (π : Equiv.Perm (Fin Q)) :
    Slots tr q a (exampleSlots q π) := by
  have h := possible tr (q.val+1) q.isLt q π
  rw [tr.ending,Trace.after,(Stage.Index.send q pub).1] at h
  have sub : insert (tr.idx q).state.hist.rank (inbox tr q a) ⊆
      ((tr.idx q).state.hist.publish a).seen := by
    exact Finset.insert_subset_insert _ ((tr.idx q).state.hist.sub a.author)
  exact fun i hi j hj ↦ h i (sub hi) j (sub hj)

theorem fresh_read (pub : tr.Posted q a) (hi : i ∈ (tr.frame q).dirty) :
    pick bank (e (tr.idx q).state.hist.rank) (address tr q e i) = needed f g tr q a i := by
  rw [address,D1Traverse.newly tr pub hi,
    show Sum.inr (parent M q i) = names M q i from rfl,locate_parent (tr.birth pub)]
  simp only [needed,outside,Recover.scrub,hi,pick,ite_true]

theorem clean_read (pub : tr.Posted q a) (slots : Slots tr q a e)
    (loaded : Loaded f g tr q a e bank) (hi : i ∈ parents (tr.frame q).n)
    (clean : i ∉ (tr.frame q).dirty) :
    pick bank (e (tr.idx q).state.hist.rank) (address tr q e i) = needed f g tr q a i := by
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
  obtain ⟨k,hk,eq,inside,same⟩ := Recover.clean_frame tr pub hi clean
  have prev := D1Traverse.linked tr q.val q.isLt.le
  dsimp only [D1Traverse.Linked] at prev
  rw [← tr.old] at prev
  obtain ⟨j,hj,b,_,birth,name,file⟩ := prev k hk i inside
  have past : j ∈ inbox tr q a := by rw [inbox,eq]; exact hj
  have got : (oldPackets f g tr q a.author j).lookup (M-i) =
      some (render f g (tr.packetAt (parent M b i))) := by
    rw [oldPackets_eq f g tr past,repr_lookup,file]
    rfl
  have pk := loaded j past (M-i) (by omega) _ got
  have h := destination_eq f g tr pub (own := f (data tr q).personal)
    (fresh := fun j ↦ f ((data tr q).key j)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (show 0 < i from lo) (by omega)
  dsimp only [destination,Recover.scrub] at h
  rw [ite_eq_left up,ite_eq_right clean,currentKey,Version.addresses,Function.comp_apply,
    D1Path.label_eq,same,name] at h
  rw [address,same,name,show Sum.inr (parent M b i) = names M b i from rfl,
    locate_parent birth,pick,ite_eq_right (Slots.other tr slots past),pk]
  dsimp only [needed,outside,Recover.scrub,inbox]
  simp only [clean,ite_false,up,ite_true,h]
  simp only [render,Trace.packetAt,Controller.emit,Controller.packet,
    parent_role b (tr.room pub) hi]
  rfl

theorem member_hit (mem : j ∈ inbox tr q a)
    (row : ((tr.idx q).state.hist.event j).row.isSome) :
    ∃ p, (oldPackets f g tr q a.author j).lookup 0 = some p ∧ p.recipient.isSome := by
  have seen := (tr.idx q).state.hist.sub a.author mem
  rw [tr.old] at seen row
  obtain ⟨b,_,_,got⟩ := D1Reset.OnTrace.prior_key tr q q.isLt.le seen row
  rw [oldPackets_eq f g tr mem,repr_lookup]
  rw [D1Reset.OnTrace.previous] at got
  cases pk : (Recover.messages tr q.val j).lookup 0 with
  | none => rw [pk] at got; contradiction
  | some p =>
    rw [pk,Option.bind_some] at got
    exact ⟨_,rfl,by simp [render,got]⟩

theorem leaf_read (pub : tr.Posted q a) (slots : Slots tr q a e)
    (loaded : Loaded f g tr q a e bank) (hi : i ∈ leaves (tr.frame q).n) :
    pick bank (e (tr.idx q).state.hist.rank) (address tr q e i) = needed f g tr q a i := by
  have nle := (leaf_iff.mp hi).1
  have clean : i ∉ (tr.frame q).dirty := fun h ↦
    (Finset.mem_Ico.mp ((frame_cost tr pub).1 h)).2.not_ge nle
  have fit := tr.fit pub
  obtain ⟨u,hu⟩ := fit.atomic i hi
  obtain ⟨j,hj,rfl⟩ := (fit.exacts u).mp ⟨i,hi,(fit.leaf_dep hi).mpr hu⟩
  obtain ⟨y,hit⟩ := mem_roster.mp hj
  obtain ⟨mem,row,_⟩ := address_row hit
  rw [post,DAG.atEvent,History.publish_past] at mem
  simp only [address,needed,outside,Recover.scrub,Function.comp_apply,hu,clean,ite_false,
    Nat.not_lt.mpr nle]
  change pick bank _ (e j,0) =
    if j = _ then none else some ((((oldPackets f g tr q a.author j).lookup 0).bind
      Packet.recipient).getD [])
  rcases Finset.mem_insert.mp mem with same | prior
  · subst j
    simp [pick]
  have seen := (tr.idx q).state.hist.sub a.author prior
  rw [((tr.idx q).state.hist.publish_extends a).event j seen] at row
  obtain ⟨p,hp,he⟩ := member_hit f g tr (q := q) (a := a) prior (by simp [row])
  have ne := ((tr.idx q).state.hist.before seen).ne
  simp only [pick,Slots.other tr slots prior,ite_false,ne,loaded j prior 0 (Nat.zero_le M) p hp,
    hp,Option.bind_some]
  cases eq : p.recipient with
  | none => rw [eq] at he; contradiction
  | some => rfl

theorem pick_eq (pub : tr.Posted q a) (slots : Slots tr q a e)
    (loaded : Loaded f g tr q a e bank) (lo : 0 < i) (hi : i < 2*(tr.frame q).n) :
    pick bank (e (tr.idx q).state.hist.rank) (address tr q e i) = needed f g tr q a i := by
  by_cases parent : i < (tr.frame q).n
  · by_cases hit : i ∈ (tr.frame q).dirty
    · exact fresh_read f g tr pub hit
    exact clean_read f g tr pub slots loaded (Finset.mem_Ico.mpr ⟨lo,parent⟩) hit
  exact leaf_read f g tr pub slots loaded (leaf_iff.mpr ⟨le_of_not_gt parent,hi⟩)

end BeeKEMVariants.Dynamic.D1Wire.Engine
