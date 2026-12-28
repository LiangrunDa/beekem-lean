module

public import Proofs.BeeKEMVariants.D1.Wire.WireActual

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Replay Controller Stage Roster

variable {Q M i j : ℕ} {q : Fin Q} {α β γ A : Type}
    {a : Variants.C1.Event (Fin M)} (f : α → Word) (g : γ → Word)

private theorem represented_lookup (xs : Patch α γ) (o : ℕ) :
    (represent f g xs).lookup o = (xs.lookup o).map (render f g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((x.1,render f g x.2) :: represent f g xs).lookup o = _
    rcases x with ⟨i,u⟩
    simp only [List.lookup_cons,ih]
    split <;> rfl

private theorem represented_latest (s : View) (msgs : ℕ → Patch α γ) (o : ℕ) :
    Recover.latestPacket (fun i ↦ represent f g (msgs i)) s o =
      (Recover.latestPacket msgs s o).map (render f g) := by
  unfold Recover.latestPacket
  induction s.sort (· ≥ ·) with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findSome?_cons,List.findSome?_cons,represented_lookup]
    cases (msgs x).lookup o
    · exact ih
    rfl

def destination (v : Stage.Version 1 M) (rank : ℕ) (past : View)
    (old : ℕ → Patch Word Word) (own : Word) (fresh : ℕ → Word) (i : ℕ) : Word :=
  if i < v.n then
    if i ∈ v.dirty then fresh i else
      ((Recover.latestPacket old past (M-i)).bind Packet.recipient).getD []
  else
    match v.nodes i with
    | .leaf (.inl j) =>
      if j = rank then own else (((old j).lookup 0).bind Packet.recipient).getD []
    | _ => []

variable (run : Trace Q M α β γ A)

def oldPackets (q : Fin Q) (x : Fin M) (j : ℕ) :=
  let d := (run.step q.val).value.app.data
  represent f g (Recover.atMessages (d.snapshot x ([] : Held Unit)) j)

theorem oldPackets_eq {x : Fin M} (mem : j ∈ (run.idx q).state.hist.inbox x) :
    oldPackets f g run q x j = represent f g (Recover.messages run q.val j) := by
  rw [run.old] at mem
  dsimp only [oldPackets]
  rw [Recover.messages_eq _ mem]
  rfl

theorem public_layout (pub : run.Posted q a) :
    let h := (run.idx q).state.hist
    Recover.layout (h.publish a) h.rank = Recover.scrub (run.frame q) := by
  dsimp only [Trace.frame,Stage.Index.work]
  rw [show _ = some a from pub]
  apply Recover.layout_publish
  rw [run.old]
  exact Recover.layout_trace run q.val q.isLt.le

private theorem old_parent (pub : run.Posted q a) (inside : i ∈ parents (run.frame q).n)
    (clean : i ∉ (run.frame q).dirty) :
    let h := (run.idx q).state.hist
    let b := ref ((run.frame q).addresses run.flags q i)
    ((Recover.latestPacket (oldPackets f g run q a.author) (h.inbox a.author)
      (M-i)).bind Packet.recipient).getD [] = f (run.lane b).1.pair.1 := by
  obtain ⟨j,hj,eq,hi,same⟩ := Recover.clean_frame run pub inside clean
  have prev := Recover.from_history run q q.val q.isLt.le
  dsimp only [Recover.FromHistory] at prev
  rw [← run.old] at prev
  obtain ⟨_,_,_,_,_,_,prior⟩ := prev j hj
  have hist := prior i hi
  have ar := run.stored q q j hj
  obtain ⟨u,h⟩ := ar.wired i hi
  have seen := ar.saved i hi
  rw [h,Recorded] at seen
  have k : role (ref (((run.idx q).book j).addresses run.flags q i)) = .parent := by
    rw [h,ref]
    exact seen.1
  have names : ref ((run.frame q).addresses run.flags q i) =
      ref (((run.idx q).book j).addresses run.flags q i) := by
    simp only [Stage.Version.addresses,Function.comp_apply,same]
  dsimp only
  rw [Recover.latestPacket_congr (fun _ mem ↦ oldPackets_eq f g run mem),eq,
    represented_latest,hist,names]
  simp [render,Trace.packetAt,emit,packet,k]

private theorem old_member {x y : Fin M}
    (mem : j ∈ (run.idx q).state.hist.inbox x)
    (row : ((run.idx q).state.hist.event j).row = some y) :
    (((oldPackets f g run q x j).lookup 0).bind Packet.recipient).getD [] =
      f (run.lane (project M run.flags q (tag Q M j))).1.pair.1 := by
  have prev := Recover.from_history run q q.val q.isLt.le
  dsimp only [Recover.FromHistory] at prev
  rw [← run.old] at prev
  obtain ⟨b,_,pub,rank,_,patch,_⟩ := prev j ((run.idx q).state.hist.sub x mem)
  have hit := run.birth pub
  rw [rank] at hit
  have live := Stage.Index.live_iff.mpr ⟨_,pub,by simp [row]⟩
  have top := Recover.patch_lookup run b 0
  simp only [Fin.val_zero,Stage.Index.active,true_or,ite_true,live] at top
  rw [oldPackets_eq f g run mem,represented_lookup,patch,top,project_tag M q hit]
  rw [show slot b (0 : Fin (M+1)) = member M b from rfl,member_field]
  rfl

def currentKey (q : Fin Q) (i : ℕ) :=
  f (run.lane (ref ((run.frame q).addresses run.flags q i))).1.pair.1

theorem destination_eq (pub : run.Posted q a) {own : Word} {fresh : ℕ → Word}
    (member_ok : a.row.isSome → own = f (data run q).personal)
    (parent_ok : ∀ i ∈ (run.frame q).dirty, fresh i = f ((data run q).key i))
    (pos : 0 < i) (lt : i < 2*(run.frame q).n) :
    let h := (run.idx q).state.hist
    destination (Recover.scrub (run.frame q)) h.rank (h.inbox a.author)
      (oldPackets f g run q a.author) own fresh i = currentKey f run q i := by
  dsimp only [destination,Recover.scrub,Function.comp_apply]
  by_cases inside : i < (run.frame q).n
  · have hi : i ∈ parents (run.frame q).n := Finset.mem_Ico.mpr ⟨pos,inside⟩
    rw [ite_eq_left inside]
    by_cases dirty : i ∈ (run.frame q).dirty
    · rw [ite_eq_left dirty,parent_ok _ dirty,currentKey,Recover.fresh_frame run pub hi dirty]
      rfl
    rw [ite_eq_right dirty]
    exact old_parent f g run pub hi dirty
  rw [ite_eq_right inside]
  have hl := leaf_iff.mpr ⟨le_of_not_gt inside,lt⟩
  have fit := run.fit pub
  obtain ⟨u,hu⟩ := fit.atomic i hl
  obtain ⟨j,hj,rfl⟩ := (fit.exacts u).mp ⟨i,hl,(fit.leaf_dep hl).mpr hu⟩
  obtain ⟨y,hit⟩ := mem_roster.mp hj
  obtain ⟨mem,row,_⟩ := address_row hit
  rw [post,DAG.atEvent,History.publish_past] at mem
  rw [currentKey]
  simp only [Stage.Version.addresses,Function.comp_apply,hu,rename,ref]
  change (if j = (run.idx q).state.hist.rank then own else
    (((oldPackets f g run q a.author j).lookup 0).bind Packet.recipient).getD []) = _
  rcases Finset.mem_insert.mp mem with eq | prior
  · subst j
    rw [History.publish_event] at row
    rw [ite_eq_left rfl,member_ok (by simp [row]),project_tag M q (run.birth pub)]
    rfl
  have seen := (run.idx q).state.hist.sub a.author prior
  rw [((run.idx q).state.hist.publish_extends a).event j seen] at row
  rw [ite_eq_right ((run.idx q).state.hist.before seen).ne]
  exact old_member f g run prior row

end BeeKEMVariants.Dynamic.D1Wire
