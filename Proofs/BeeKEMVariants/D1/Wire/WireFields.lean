module

public import Proofs.BeeKEMVariants.D1.History.RecoverPatch

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Replay Controller Stage

variable {Q M i : ℕ} {q : Fin Q} {P S W A : Type}
    {a : Variants.C1.Event (Fin M)}

def memberPacket (pk : P) : Packet P W := ⟨some pk,fun _ ↦ none⟩

def parentPacket (pk : P) (left right : P × W) : Packet P W :=
  ⟨some pk,fun s ↦ some (if s then right else left)⟩

def sessionPacket (top : P × W) : Packet P W :=
  ⟨none,fun s ↦ if s then none else some top⟩

structure Content (P W : Type) where
  personal : P
  key : ℕ → P
  box : ℕ → Bool → P × W
  top : P × W

def Content.row (c : Content P W) (M i : ℕ) :=
  (M-i,parentPacket (c.key i) (c.box i false) (c.box i true))

def Content.patch (c : Content P W) (M : ℕ) (d : Finset ℕ) (live : Bool) : Patch P W :=
  (if live then [(M,sessionPacket c.top)] else []) ++
  (d.sort (· ≤ ·)).map (c.row M) ++
  (if live then [(0,memberPacket c.personal)] else [])

variable (z : Trace Q M P S W A)

def data (q : Fin Q) : Content P W where
  personal := (z.lane (member M q)).1.pair.1
  key i := (z.lane (parent M q i)).1.pair.1
  box i s :=
    let v := z.lane (parent M q i)
    let b := ref ((z.frame q).addresses z.flags q (side i s))
    cipher z.π .parent s (z.lane b).1.pair.1 v.1 v.2
  top :=
    let v := z.lane (session M q)
    let b := ref ((z.frame q).addresses z.flags q 1)
    cipher z.π .session false (z.lane b).1.pair.1 v.1 v.2

theorem frame_cost (p : z.Posted q a) :
    let v := z.frame q
    v.dirty ⊆ parents v.n ∧ v.dirty.card ≤ v.n - 1 ∧
    match sourceVersion (z.idx q).book (z.idx q).state.hist a.author with
    | some u => v.dirty.card ≤ 2 * Nat.clog 2 (max u.n v.n)
    | none => v.dirty.card = v.n - 1 := by
  obtain ⟨_,_,_,permit⟩ := Stage.Index.origin p
  dsimp only [Trace.frame,Stage.Index.work]
  rw [show (z.idx q).event (z.cmd q) = some a from p]
  exact publish_cost (z.certified q).cat permit q

theorem member_field (q : Fin Q) :
    z.packetAt (member M q) = memberPacket (data z q).personal := by
  have e (s : Bool) : z.graph.edge s (member M q) z.lane = .skip := by
    change pointer z.program.role (member M q) s _ = _
    simp [pointer,z.roles]
  simp [Trace.packetAt,emit,packet,memberPacket,data,e]

theorem top_field (p : z.Posted q a) (live : (z.idx q).live (z.cmd q)) :
    z.packetAt (session M q) = sessionPacket (data z q).top := by
  obtain ⟨l,r⟩ := z.links p live q
  simp only [Trace.packetAt,emit,packet,sessionPacket,session_role q z.hm,ite_true,data]
  congr 1
  funext s
  cases s
  · rw [l]
    cases (z.frame q).addresses z.flags q 1 <;> rfl
  rw [r]
  rfl

theorem parent_fields (p : z.Posted q a) (h : i ∈ (z.frame q).dirty) :
    (M-i,z.packetAt (parent M q i)) = (data z q).row M i := by
  have hi := (frame_cost z p).1 h
  obtain ⟨x,eq,l,r⟩ := (z.archive q (z.stored q q) p).points.2 i hi
  have hx := Recover.fresh_frame z (fallback := q) p hi h
  rw [eq,ref] at hx
  subst x
  simp only [Trace.packetAt,emit,packet,Content.row,parentPacket,
    parent_role q (z.room p) hi,data]
  congr 2
  funext s
  cases s
  · rw [l]
    simp only [side,Bool.false_eq_true,ite_false]
    cases (z.frame q).addresses z.flags q (2*i) <;> rfl
  rw [r]
  simp only [side,ite_true]
  cases (z.frame q).addresses z.flags q (2*i+1) <;> rfl

private def batch (q : Fin Q) (j : ℕ) :=
  (z.run (q.val*(M+1)+j)).value.app.batch

private theorem batch_step (q : Fin Q) (j : ℕ) (lt : j < M) :
    batch z q (j+1) =
      if (z.idx q).active q (z.cmd q) j then
        (j,z.packetAt (slot q ⟨j,by omega⟩)) :: batch z q j
      else batch z q j := by
  let o : Fin (M+1) := ⟨j,by omega⟩
  have mid := z.middle q o lt
  have d := (z.track q j lt.le).1.trans (z.same q).1.symm
  have c := congrArg z.client.move ((z.track q j lt.le).2.1.trans (z.same q).2.1.symm)
  change _ = (z.app q).data at d
  change command z.client (z.run (q.val*(M+1)+j)).value.app = z.cmd q at c
  dsimp only at mid
  rw [show (slot q o).val = q.val*(M+1)+j from slot_val q o] at mid
  unfold batch
  rw [← Nat.add_assoc,mid]
  dsimp only [includePacket]
  rw [d,c]
  rfl

private def subset (d : Finset ℕ) (M j : ℕ) :=
  d.filter fun i ↦ M-j < i

private theorem subset_step (d : Finset ℕ) (j : ℕ) (lt : j < M) :
    (subset d M (j+1)).sort (· ≤ ·) =
      if M-j ∈ d then (M-j) :: (subset d M j).sort (· ≤ ·)
      else (subset d M j).sort (· ≤ ·) := by
  by_cases hit : M-j ∈ d
  · have e : subset d M (j+1) = insert (M-j) (subset d M j) := by
      ext i
      simp only [subset,Finset.mem_filter,Finset.mem_insert]
      by_cases h : i = M-j
      · subst i
        exact iff_of_true ⟨hit,by omega⟩ (.inl rfl)
      rw [or_iff_right h]
      exact and_congr_right fun _ ↦ by omega
    rw [ite_eq_left hit,e]
    exact Finset.sort_insert (· ≤ ·) (fun _ hi ↦ (Finset.mem_filter.mp hi).2.le)
      (by simp [subset])
  have e : subset d M (j+1) = subset d M j := by
    ext i
    simp only [subset,Finset.mem_filter]
    by_cases h : i = M-j
    · subst i
      simp [hit]
    exact and_congr_right fun _ ↦ by omega
  rw [ite_eq_right hit,e]

private theorem batch_rows (p : z.Posted q a) (j : ℕ) (pos : 0 < j) (le : j ≤ M) :
    batch z q j =
      ((subset (z.frame q).dirty M j).sort (· ≤ ·)).map ((data z q).row M) ++
      (if (z.idx q).live (z.cmd q) then [(0,memberPacket (data z q).personal)] else []) := by
  induction j, pos using Nat.le_induction with
  | base =>
    have e : subset (z.frame q).dirty M 1 = ∅ := by
      apply Finset.filter_false_of_mem
      intro i hi
      have h := (Finset.mem_Ico.mp ((frame_cost z p).1 hi)).2
      have room := z.room p
      omega
    have init : batch z q 0 = [] := Recover.empty_batch z q.val q.isLt.le
    rw [batch_step z q 0 z.hm,e,init]
    simp [Stage.Index.active]
    rw [show slot q (0 : Fin (M+1)) = member M q from rfl,member_field]
  | succ j pos ih =>
    rw [batch_step z q j le,subset_step _ _ le,ih (by omega)]
    simp only [Stage.Index.active,show j ≠ 0 by omega,show j ≠ M by omega,or_self,
      ite_false,decide_eq_true_eq,show (z.idx q).work q (z.cmd q) = z.frame q from rfl]
    split
    · rename_i hit
      have h := parent_fields z p hit
      simp only [parent,show M-(M-j)=j by omega] at h
      rw [h,List.map_cons,List.cons_append]
    rfl

theorem patch_eq (p : z.Posted q a) :
    z.patch q = (data z q).patch M (z.frame q).dirty ((z.idx q).live (z.cmd q)) := by
  have sub : subset (z.frame q).dirty M M = (z.frame q).dirty := by
    apply Finset.filter_true_of_mem
    intro i hi
    have h := (Finset.mem_Ico.mp ((frame_cost z p).1 hi)).1
    omega
  have b := batch_rows z p M z.hm le_rfl
  rw [sub] at b
  have last : (z.app q).batch = batch z q M := by
    simp only [Trace.app,Trace.atEnd,session,slot_val,Fin.val_last,batch]
  change (if (z.idx q).active q (z.cmd q) M then
    (M,z.packetAt (session M q)) :: (z.app q).batch else (z.app q).batch) = _
  rw [last,b,Content.patch]
  by_cases live : (z.idx q).live (z.cmd q)
  · simp [Stage.Index.active,live,top_field z p live]
  simp [Stage.Index.active,live]

theorem patch_length (p : z.Posted q a) :
    (z.patch q).length =
      (z.frame q).dirty.card + 2 * ((z.idx q).live (z.cmd q)).toNat := by
  rw [patch_eq z p,Content.patch]
  cases (z.idx q).live (z.cmd q) <;> simp

theorem no_patch (q : Fin Q) (no : (z.idx q).event (z.cmd q) = none) :
    z.patch q = [] := by
  have off (j : ℕ) : (z.idx q).active q (z.cmd q) j = false := by
    simp [Stage.Index.active,Stage.Index.live,Stage.Index.work,no,blank]
  have empty (j : ℕ) (le : j ≤ M) : batch z q j = [] := by
    induction j with
    | zero => exact Recover.empty_batch z q.val q.isLt.le
    | succ j ih =>
      rw [batch_step z q j le,off,ite_eq_right (by decide),ih (by omega)]
  have last : (z.app q).batch = batch z q M := by
    simp only [Trace.app,Trace.atEnd,session,slot_val,Fin.val_last,batch]
  change (if (z.idx q).active q (z.cmd q) M then
    (M,z.packetAt (session M q)) :: (z.app q).batch else (z.app q).batch) = _
  rw [off,ite_eq_right (by decide),last,empty M le_rfl]

end BeeKEMVariants.Dynamic.D1Wire
