module

public import Proofs.BeeKEMVariants.D1.History.Recover
public import Proofs.BeeKEMVariants.D1.Stage.Audit

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Recover

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Replay Stage

variable {Q M i j n : ℕ} {q : Fin Q} {v : Stage.Version Q M}
    {α β γ A : Type} (z : Trace Q M α β γ A)

private def during (q : Fin Q) (j : ℕ) :=
  (z.run (q.val*(M+1) + j)).value.app

theorem empty_batch (n : ℕ) (le : n ≤ Q) : (z.step n).value.app.batch = [] := by
  cases n with
  | zero => rw [z.start]; rfl
  | succ n =>
    let q : Fin Q := ⟨n,le⟩
    rw [show n+1 = q.val+1 from rfl, z.last]
    unfold settled conclude
    rfl

private theorem during_end (q : Fin Q) : during z q M = z.app q := by
  simp only [during,Trace.app,Trace.atEnd,session,slot_val,Fin.val_last]

private theorem during_step (q : Fin Q) (j : ℕ) (lt : j < M) :
    (during z q (j+1)).batch =
      if (z.idx q).active q (z.cmd q) j then
        (j, z.packetAt (slot q ⟨j,lt.trans_le (Nat.le_succ _)⟩)) :: (during z q j).batch
      else (during z q j).batch := by
  let o : Fin (M+1) := ⟨j,lt.trans_le (Nat.le_succ _)⟩
  have mid := z.middle q o lt
  have data : (during z q j).data = (z.app q).data :=
    (z.track q j lt.le).1.trans (z.same q).1.symm
  have localEq : (during z q j).localState = (z.app q).localState :=
    (z.track q j lt.le).2.1.trans (z.same q).2.1.symm
  have eq : (slot q o).val = q.val*(M+1)+j := slot_val q o
  dsimp only at mid
  rw [eq] at mid
  unfold during at *
  rw [← Nat.add_assoc, mid]
  have eqCmd : command z.client (z.run (q.val*(M+1)+j)).value.app = z.cmd q :=
    congrArg z.client.move localEq
  dsimp only [includePacket]
  rw [data, eqCmd]
  rfl

private theorem during_lookup (q : Fin Q) (o : Fin (M+1)) (j : ℕ) (le : j ≤ M) :
    (during z q j).batch.lookup o.val =
    if o.val < j ∧ (z.idx q).active q (z.cmd q) o.val
      then some (z.packetAt (slot q o)) else none := by
  induction j with
  | zero =>
    have e : (during z q 0).batch = [] := empty_batch z q.val q.isLt.le
    simp [e]
  | succ j ih =>
    rw [during_step z q j le]
    by_cases hit : o.val = j
    · subst j
      by_cases live : (z.idx q).active q (z.cmd q) o.val
      · simp [live]
      have missing := ih (by omega)
      simp only [lt_self_iff_false, false_and, ite_false] at missing
      rw [ite_eq_right live,missing, ite_eq_right (fun c ↦ live c.2)]
    have diff : (o.val == j) = false := beq_eq_false_iff_ne.mpr hit
    have lt : o.val < j+1 ↔ o.val < j := by omega
    split <;> simp only [List.lookup_cons, diff, ih (by omega), lt]

theorem patch_lookup (q : Fin Q) (o : Fin (M+1)) :
    (z.patch q).lookup o.val =
      if (z.idx q).active q (z.cmd q) o.val then some (z.packetAt (slot q o)) else none := by
  have h := during_lookup z q o M le_rfl
  rw [during_end] at h
  change (if (z.idx q).active q (z.cmd q) M then
      (M,z.packetAt (session M q)) :: (z.app q).batch else (z.app q).batch).lookup o.val = _
  by_cases e : o.val = M
  · obtain rfl : o = Fin.last M := Fin.ext e
    simp only [Fin.val_last,lt_self_iff_false,false_and,ite_false] at h ⊢
    split
    · simp [session]
    exact h
  have diff : (o.val == M) = false := beq_eq_false_iff_ne.mpr e
  have lt : o.val < M := by omega
  split <;> simp only [List.lookup_cons, diff, h, lt, true_and]

theorem clean_edit {c : Change} (legal : Legal v.n c)
    (inside : i ∈ parents (edit q j v c).n) (clean : i ∉ (edit q j v c).dirty) :
    i ∈ parents v.n ∧ (edit q j v c).nodes i = v.nodes i := by
  cases c with
  | keep => exact ⟨inside,rfl⟩
  | grow =>
    simp only [edit, grow] at inside clean ⊢
    obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp inside
    have before : i < v.n := by
      by_contra! ge
      obtain rfl : i = v.n := by omega
      exact clean (add_one pos).1
    refine ⟨Finset.mem_Ico.mpr ⟨pos,before⟩,?_⟩
    rw [build_old _ clean]
    simp [growBase,show i ≠ 2*v.n by omega,show i ≠ 2*v.n+1 by omega]
  | replace w =>
    simp only [Legal,edit,rotate] at legal inside clean ⊢
    refine ⟨inside,?_⟩
    rw [build_old _ clean,Function.update_of_ne
      ((Finset.mem_Ico.mp inside).2.trans_le (leaf_iff.mp legal).1).ne]
  | shrink w =>
    simp only [Legal,edit,shrink] at legal inside clean ⊢
    obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp inside
    have ne := (lt.trans_le ((Nat.sub_le _ _).trans (leaf_iff.mp legal).1)).ne
    refine ⟨Finset.mem_Ico.mpr ⟨pos,by omega⟩,?_⟩
    rw [build_old _ clean]
    simp [shrinkBase,lt.ne,ne]

variable {a : Variants.C1.Event (Fin M)} {fallback : Fin Q}

theorem clean_frame (pub : (z.idx q).event (z.cmd q) = some a)
    (inside : i ∈ parents (z.frame q).n) (clean : i ∉ (z.frame q).dirty) :
    let c := z.idx q
    let g := c.state.hist
    ∃ j ∈ g.seen, g.inbox a.author = g.dag.atEvent j ∧ i ∈ parents (c.book j).n ∧
      (z.frame q).nodes i = (c.book j).nodes i := by
  obtain ⟨_,_,_,permit⟩ := Stage.Index.origin pub
  dsimp only
  simp only [Trace.frame,Stage.Index.work,pub,Stage.publish] at inside clean ⊢
  split at inside
  · rename_i w prev
    obtain ⟨j,hj,eq,rfl⟩ := sourced prev
    simp only [prev] at clean ⊢
    exact ⟨j,hj,eq,clean_edit (edit_ok q permit ((z.certified q).cat.get prev)).2 inside clean⟩
  rename_i no
  rw [no] at clean
  exact False.elim (clean inside)

private theorem built {D : Finset ℕ} {t : Layout (Symbol Q M)}
    (inside : i ∈ parents n) (fresh : i ∈ D) :
    ref (rename (project M z.flags fallback) (build n t D (names M q) i)) =
      parent M q i := by
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp inside
  rw [build,dite_eq_left ⟨lo,hi,fresh⟩]
  rfl

theorem fresh_frame (pub : (z.idx q).event (z.cmd q) = some a)
    (inside : i ∈ parents (z.frame q).n) (fresh : i ∈ (z.frame q).dirty) :
    ref ((z.frame q).addresses z.flags fallback i) = parent M q i := by
  simp only [Trace.frame, Stage.Index.work,pub,Stage.publish,Version.addresses,
    Function.comp_apply] at inside fresh ⊢
  cases h : sourceVersion (z.idx q).book (z.idx q).state.hist a.author with
  | none =>
    rw [h] at inside fresh
    exact built z inside fresh
  | some w =>
    rw [h] at inside fresh
    dsimp only at inside fresh ⊢
    cases e : action (z.idx q).state.hist w a <;> rw [e] at inside fresh
    · exact False.elim (Finset.notMem_empty _ fresh)
    all_goals exact built z inside fresh

theorem patch_parent (pub : z.Posted q a) (hi : i ∈ parents (z.frame q).n) :
    (z.patch q).lookup (M-i) =
      if i ∈ (z.frame q).dirty then some (z.packetAt (parent M q i)) else none := by
  have nm := z.room pub
  obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
  have h := patch_lookup z q ⟨M-i,by omega⟩
  simp only [Stage.Index.active,show M-i ≠ 0 by omega, show M-i ≠ M by omega,
    or_self,ite_false,show M-(M-i)=i by omega,decide_eq_true_eq] at h
  exact h

theorem patch_top (live : (z.idx q).live (z.cmd q)) :
    (z.patch q).lookup M = some (z.packetAt (session M q)) := by
  simpa [Stage.Index.active, live, session] using patch_lookup z q (Fin.last M)

def messages (n : ℕ) := (z.step n).value.app.data.messages

theorem messages_step (q : Fin Q) : messages z (q.val+1) =
    if ((z.idx q).event (z.cmd q)).isSome then
      Function.update (messages z q.val) (z.idx q).state.hist.rank (z.patch q)
    else messages z q.val := by
  have same : (z.app q).data.messages = messages z q.val :=
    congrArg Stage.Public.messages (z.same q).1
  rw [← same]
  conv_lhs => rw [messages,z.last]
  rfl

theorem messages_keep {u : View} (q : Fin Q) (sub : u ⊆ (z.idx q).state.hist.seen)
    {i : ℕ} (mem : i ∈ u) :
    messages z (q.val+1) i = messages z q.val i := by
  rw [messages_step]
  split
  · rw [Function.update_of_ne ((z.idx q).state.hist.before (sub mem)).ne]
  rfl

theorem latestPacket_congr {m m' : ℕ → Stage.Patch α γ} {u : View}
    (same : ∀ i ∈ u, m i = m' i) : latestPacket m u = latestPacket m' u := by
  have go (l : List ℕ) (inside : ∀ i ∈ l, i ∈ u) (o : ℕ) :
      l.findSome? (fun j ↦ (m j).lookup o) =
        l.findSome? (fun j ↦ (m' j).lookup o) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.findSome?_cons, List.findSome?_cons, same i (inside i (by simp)),
        ih (fun j hj ↦ inside j (List.mem_cons_of_mem _ hj))]
  funext o
  exact go _ (fun _ hi ↦ (Finset.mem_sort _).mp hi) o

theorem latestPacket_step (patches : ℕ → Stage.Patch α γ) (d : DAG) (i o : ℕ) :
    latestPacket patches (d.atEvent i) o =
      match (patches i).lookup o with
      | some w => some w
      | none => latestPacket patches (d.past i) o := by
  unfold latestPacket
  rw [DAG.atEvent, Finset.sort_insert (· ≥ ·) (fun _ h ↦ (d.ranked h).le)
    (fun h ↦ (d.ranked h).false), List.findSome?_cons]
  cases (patches i).lookup o <;> rfl

def FromHistory (fallback : Fin Q) (n i : ℕ) :=
  let c := z.base n
  let g := c.state.hist
  ∃ q : Fin Q, q.val < n ∧ z.Posted q (g.event i) ∧ (z.idx q).state.hist.rank = i ∧
    c.book i = z.frame q ∧ messages z n i = z.patch q ∧
    ∀ j ∈ parents (c.book i).n, latestPacket (messages z n) (g.dag.atEvent i) (M-j) =
      some (z.packetAt (ref ((c.book i).addresses z.flags fallback j)))

private theorem carry
    (mem : i ∈ (z.idx q).state.hist.seen)
    (old : FromHistory z fallback q.val i) :
    FromHistory z fallback (q.val+1) i := by
  have book : (z.base (q.val+1)).book i = (z.idx q).book i := by
    rw [z.ending,Trace.after]
    cases pub : (z.idx q).event (z.cmd q) with
    | none => rw [(Stage.Index.pass q pub).2.1]
    | some a =>
      rw [(Stage.Index.send q pub).2,Function.update_of_ne ((z.idx q).state.hist.before mem).ne]
  have ext := (z.log_inc q).hist
  have sub := (z.idx q).state.hist.dag.event_subset (z.idx q).state.hist.closed mem
  have eq := latestPacket_congr (fun _ h ↦ messages_keep z q sub h)
  dsimp only [FromHistory] at old ⊢
  rw [← z.old] at old
  rw [ext.atEvent mem,ext.event _ mem,book,eq,messages_keep z q (Finset.Subset.refl _) mem]
  obtain ⟨b,lt,ok⟩ := old
  exact ⟨b,Nat.lt_succ_of_lt lt,ok⟩

private theorem post (p : z.Posted q a)
    (old : ∀ i ∈ (z.idx q).state.hist.seen, FromHistory z fallback q.val i) :
    FromHistory z fallback (q.val+1) (z.idx q).state.hist.rank := by
  have pub : (z.idx q).event (z.cmd q) = some a := p
  have newPacket : messages z (q.val+1) (z.idx q).state.hist.rank = z.patch q := by
    simp [messages_step, pub]
  have hist : (z.base (q.val+1)).state.hist = (z.idx q).state.hist.publish a := by
    rw [z.ending, Trace.after, (Stage.Index.send q pub).1]
  have book : (z.base (q.val+1)).book (z.idx q).state.hist.rank = z.frame q := by
    rw [z.ending, Trace.after,(Stage.Index.send q pub).2, Function.update_self]
    rfl
  dsimp only [FromHistory]
  rw [book,hist,History.publish_event]
  refine ⟨q,Nat.lt_succ_self _,p,rfl,rfl,newPacket,?_⟩
  intro j hj
  rw [latestPacket_step,newPacket,patch_parent z p hj,History.publish_past]
  by_cases fresh : j ∈ (z.frame q).dirty
  · rw [ite_eq_left fresh,fresh_frame z pub hj fresh]
  rw [ite_eq_right fresh]
  obtain ⟨e,he,same,inside,eq⟩ := clean_frame z pub hj fresh
  have prior := old e he
  dsimp only [FromHistory] at prior
  rw [← z.old] at prior
  obtain ⟨_,_,_,_,_,_,parent⟩ := prior
  have sub := (z.idx q).state.hist.sub a.author
  rw [latestPacket_congr (fun _ h ↦ messages_keep z q sub h),same]
  simp only [Version.addresses, Function.comp_apply,eq] at parent ⊢
  exact parent j inside

theorem from_history (fallback : Fin Q) (n : ℕ) (le : n ≤ Q) :
    ∀ i ∈ (z.base n).state.hist.seen, FromHistory z fallback n i := by
  induction n with
  | zero =>
    rw [Trace.base,z.start]
    intro i mem
    exact False.elim (Finset.notMem_empty i mem)
  | succ n ih =>
    let q : Fin Q := ⟨n,le⟩
    have prior : ∀ i ∈ (z.idx q).state.hist.seen, FromHistory z fallback q.val i := by
      rw [z.old]
      exact ih q.isLt.le
    intro i mem
    rw [show n+1 = q.val+1 from rfl,z.ending,Trace.after] at mem
    cases pub : (z.idx q).event (z.cmd q) with
    | none =>
      rw [(Stage.Index.pass q pub).1] at mem
      exact carry z mem (prior _ mem)
    | some a =>
      rw [(Stage.Index.send q pub).1] at mem
      rcases Finset.mem_insert.mp mem with rfl | prev
      · exact post z pub prior
      exact carry z prev (prior _ prev)

def pickAt (n i : ℕ) := latestPacket (messages z n) ((z.base n).state.hist.dag.atEvent i)

theorem packets (fallback : Fin Q) (le : n ≤ Q) (mem : i ∈ (z.base n).state.hist.seen)
    (row : ((z.base n).state.hist.event i).row.isSome) (found : lookup z.flags i = some q) :
    let v := (z.base n).book i
    Archive z.graph z.lane (session M q) v.n (v.addresses z.flags fallback) ∧
    z.graph.edge false (session M q) z.lane = ptr (v.addresses z.flags fallback 1) ∧
    z.graph.edge true (session M q) z.lane = .skip ∧
    (∀ j ∈ parents v.n, pickAt z n i (M-j) =
      some (z.packetAt (ref (v.addresses z.flags fallback j)))) ∧
    pickAt z n i M = some (z.packetAt (session M q)) := by
  obtain ⟨b,_,pub,rank,book,patch,parents⟩ := from_history z fallback n le i mem
  have born := z.birth pub
  rw [rank] at born
  obtain rfl : b = q := Option.some.inj (born.symm.trans found)
  have live := Stage.Index.live_iff.mpr ⟨_,pub,row⟩
  obtain ⟨left,right⟩ := z.links pub live fallback
  dsimp only
  refine ⟨?_,?_,right,parents,?_⟩
  · rw [book]
    exact z.archive fallback (z.stored fallback b) pub
  · rwa [book]
  rw [pickAt,latestPacket_step,patch,patch_top z live]

section Honest

open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {w : ℕ}
  (tr : Trace Q M (P w).PK (P w).SK (Bits (bits w)) A)
  {X : Embedding.Draws S w (Q*(M+1))}

theorem ready (ordinary : tr.π = Embedding.primitive S w) (honest : tr.lane = lane S w X)
    (fallback : Fin Q) (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (row : ((tr.base n).state.hist.event i).row.isSome) (found : lookup tr.flags i = some q) :
    Ready S w X tr.graph tr.flags fallback q ((tr.base n).book i) (pickAt tr n i) := by
  obtain ⟨ar,l,r,pr,top⟩ := packets tr fallback le mem row found
  constructor
  · rw [← honest]
    exact ⟨_,ar⟩
  · rwa [← honest]
  · rwa [← honest]
  · rw [← honest,← ordinary]
    exact pr
  rw [← honest,← ordinary]
  exact top

end Honest

end BeeKEMVariants.Dynamic.Recover
end
