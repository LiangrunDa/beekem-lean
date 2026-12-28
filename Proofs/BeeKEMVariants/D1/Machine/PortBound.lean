module

public import Proofs.BeeKEMVariants.D1.Stage.Run
public import Proofs.BeeKEMVariants.D1.Machine.Port

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Port
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret (Bits)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Stage (Trace Entry Held Patch Reply Snapshot Client)
open Variants.C1 (Event)
open TreeStack (size_pair size_unary)
open D1Exec (encode sideCode boxCode packetCode laneCode off)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {M Q z t : ℕ}
    {S : Setup P bits} {W : Wire P}

def atomCap (t : ℕ) := 40*(t+1)
def listCap (t : ℕ) := t*(2*atomCap t+1)
def entryCap (t : ℕ) := 4*(t+1+atomCap t+listCap t)
def historyCap (t : ℕ) := t*(2*entryCap t+1)
def replyCap (t : ℕ) := 20*(t+1+listCap t+entryCap t+historyCap t)

theorem replyCap_time {X : Type} {e : X ↪ Word} {n : X → ℕ}
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x ↦ replyCap (n x)) e encUnary := by
  have s := unary_add' hn (.const 1)
  have a := unary_mul' (.const 40) s
  have l := unary_mul' hn (unary_add' (unary_mul' (.const 2) a) (.const 1))
  have v := unary_mul' (.const 4) (unary_add' (unary_add' s a) l)
  have h := unary_mul' hn (unary_add' (unary_mul' (.const 2) v) (.const 1))
  exact unary_mul' (.const 20) (unary_add' (unary_add' (unary_add' s l) v) h)

private theorem list_bound {X : Type} (f : X ↪ Word) (xs : List X) {d : ℕ}
    (h : ∀ x ∈ xs, (f x).length ≤ d) :
    (encList f xs).length ≤ xs.length * (2*d+1) := by
  induction xs with
  | nil => simp only [encList_nil, List.length_nil, Nat.zero_mul, le_refl]
  | cons x xs ih =>
    have first := h x (List.mem_cons_self ..)
    have later := ih (fun a ha ↦ h a (List.mem_cons_of_mem x ha))
    rw [encList_cons,List.length_append,length_delimit,List.length_cons,Nat.succ_mul xs.length]
    omega

private theorem map_bound {X : Type} (xs : List X) (f : X → Word) {d : ℕ}
    (len : xs.length ≤ t) (h : ∀ x ∈ xs, (f x).length ≤ d) :
    (encList encBits (xs.map f)).length ≤ t*(2*d+1) := by
  refine (list_bound encBits (xs.map f) (d := d) ?_).trans
    (Nat.mul_le_mul_right _ (by rwa [List.length_map]))
  intro y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
  exact h a ha

private theorem side_bound (S : Setup P bits) (W : Wire P)
    (π : Controller.Primitive (P z).PK (P z).SK (Bits (bits z)))
    (k : Controller.Role) (r : Bool) (pk : (P z).PK) (d : Embedding.MaterialAt P bits z)
    (s : Replay.Rule) :
    (D1Exec.on (boxCode W z (Controller.cipher π k r pk d s))).length ≤
      (sideCode S W z d r).length + bits z + 3 := by
  cases ov : d.overrideBox r <;>
    simp only [Controller.cipher,sideCode,ov,D1Exec.optional,D1Exec.on,off,boxCode,size_pair,
      List.length_cons,List.length_nil,List.length_ofFn] <;> omega

private theorem edge_bound {B : ℕ} (S : Setup P bits) (W : Wire P)
    (π : Controller.Primitive (P z).PK (P z).SK (Bits (bits z)))
    (k : Controller.Role) (r : Bool) (edge : Bool → Replay.Child B)
    (pub : Fin B → (P z).PK) (d : Embedding.MaterialAt P bits z) (s : Replay.Rule) :
    (D1Exec.optional (boxCode W z) ((Controller.packet π k edge pub d s).boxes r)).length ≤
      (sideCode S W z d r).length + bits z + 3 := by
  simp only [Controller.packet]
  cases edge r with
  | skip => simp only [D1Exec.optional,off,size_pair,List.length_nil]; omega
  | leaf i | fork i => exact side_bound S W π k r (pub i) d s

theorem packet_length {B : ℕ} (S : Setup P bits) (W : Wire P)
    (π : Controller.Primitive (P z).PK (P z).SK (Bits (bits z)))
    (k : Controller.Role) (edge : Bool → Replay.Child B)
    (pub : Fin B → (P z).PK) (d : Embedding.MaterialAt P bits z) (s : Replay.Rule) :
    (packetCode W z (Controller.packet π k edge pub d s)).length ≤
      (encode S W z d).length + 3*bits z + 20 := by
  have l := edge_bound S W π k false edge pub d s
  have r := edge_bound S W π k true edge pub d s
  have p : (D1Exec.optional (W.pk z) (Controller.packet π k edge pub d s).recipient).length ≤
      (W.pk z d.pair.1).length + 3 := by
    simp only [Controller.packet]
    split <;> simp only [D1Exec.optional,D1Exec.on,off,size_pair,List.length_cons,List.length_nil] <;>
      omega
  simp only [packetCode,encode,size_pair]
  omega

variable {A : Type}

abbrev World (P : ℕ → Suite) (bits : ℕ → ℕ) (z Q M : ℕ) (A : Type) :=
  Trace Q M (P z).PK (P z).SK (Bits (bits z)) A

structure Budget (S : Setup P bits) (W : Wire P) (z t : ℕ) (tr : World P bits z Q M A) :
    Prop where
  users : M+1 ≤ t
  rounds : Q+1 ≤ t
  width : bits z ≤ t
  data : (laneCode S W z tr.lane).length ≤ t

variable {tr : World P bits z Q M A}

def PatchFits (W : Wire P) (z t k : ℕ) {n : ℕ} (xs : Patch (P z).PK (Bits n)) :=
  xs.length ≤ k ∧ ∀ p ∈ xs, (item p.1 (packetCode W z p.2)).length ≤ atomCap t

private theorem Budget.packet (ok : Budget S W z t tr) (b : Birth.Addr Q M)
    (o : ℕ) (ho : o ≤ M) :
    (item o (packetCode W z (tr.packetAt b))).length ≤ atomCap t := by
  have sheet := ok.data
  rw [laneCode, size_pair, D1Exec.workCode] at sheet
  have elt := MessageSize.field (fun i ↦ encode S W z (tr.lane i).1) b
  have bound : (packetCode W z (tr.packetAt b)).length ≤
      (encode S W z (tr.lane b).1).length + 3*bits z + 20 :=
    packet_length S W tr.π _ (fun r ↦ tr.graph.edge r b tr.lane)
      (fun a ↦ (tr.lane a).1.pair.1) (tr.lane b).1 (tr.lane b).2
  rw [item, size_pair, unaryWord_length, atomCap]
  have := ok.width
  have := ok.users
  omega

private theorem Budget.insert (ok : Budget S W z t tr)
    (q : Fin Q) (o : ℕ) (ho : o ≤ M) (b : Birth.Addr Q M)
    (x : Stage.App Q M (P z).PK (Bits (bits z)) A)
    (old : PatchFits W z t o x.batch) :
    PatchFits W z t (o+1) (Stage.includePacket tr.client x q o (tr.packetAt b)) := by
  unfold Stage.includePacket
  split
  · refine ⟨Nat.succ_le_succ old.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact ok.packet b o ho
    · exact old.2 _ h
  exact ⟨old.1.trans (Nat.le_succ _),old.2⟩

private theorem empty_batch (tr : World P bits z Q M A) (j : ℕ) (hj : j ≤ Q) :
    (tr.step j).value.app.batch = [] := by
  cases j with
  | zero => rw [tr.start]; rfl
  | succ j =>
    let q : Fin Q := ⟨j,hj⟩
    rw [show j+1 = q.val+1 from rfl,tr.last]
    rfl

private theorem Budget.batch (ok : Budget S W z t tr) (q : Fin Q) (j : ℕ) (hj : j ≤ M) :
    PatchFits W z t j (tr.run (q.val*(M+1)+j)).value.app.batch := by
  induction j with
  | zero =>
    change PatchFits W z t 0 (tr.step q.val).value.app.batch
    rw [empty_batch tr _ q.isLt.le]
    exact ⟨Nat.le_refl _,by simp⟩
  | succ j ih =>
    let a : Fin (M+1) := ⟨j,by omega⟩
    have middle := tr.middle q a (by exact hj)
    dsimp only at middle
    rw [show (Birth.slot q a).val = q.val*(M+1)+j from Birth.slot_val q a] at middle
    rw [← Nat.add_assoc,middle]
    exact ok.insert q j (by omega) (Birth.slot q a) _ (ih (by omega))

private theorem Budget.patch (ok : Budget S W z t tr) (q : Fin Q) :
    PatchFits W z t (M+1) (tr.patch q) := by
  apply ok.insert q M le_rfl (Birth.session M q)
  simp only [Stage.Trace.app,Stage.Trace.atEnd,Birth.session,Birth.slot_val,Fin.val_last]
  exact ok.batch q M le_rfl

private theorem Budget.stored (ok : Budget S W z t tr) (n : ℕ) (hn : n ≤ Q) (i : ℕ) :
    PatchFits W z t (M+1) ((tr.step n).value.app.data.messages i) := by
  induction n with
  | zero =>
    rw [tr.start]
    exact ⟨Nat.zero_le _,by simp [Stage.startApp,Stage.Public.init]⟩
  | succ n ih =>
    let q : Fin Q := ⟨n,hn⟩
    have old : PatchFits W z t (M+1) ((tr.app q).data.messages i) := by
      rw [Stage.Trace.app,(tr.same q).1]
      exact ih (by omega)
    rw [show n+1 = q.val+1 from rfl,tr.last]
    dsimp only [Stage.settled,Stage.conclude,Stage.Public.next]
    split
    · by_cases h : i = (tr.app q).data.idx.state.hist.rank
      · rw [h,Function.update_self]
        exact ok.patch q
      rw [Function.update_of_ne h]
      exact old
    exact old

private theorem Budget.rank (ok : Budget S W z t tr) (q : Fin Q) :
    (tr.idx q).state.hist.rank ≤ t := by
  rw [(tr.certified q).rank,Birth.issued]
  refine (Nat.succ_le_succ ((List.length_filter_le _ _).trans (List.length_take_le _ _))).trans ?_
  exact Nat.le_trans q.isLt (Nat.le_of_succ_le ok.rounds)

private theorem Budget.card (ok : Budget S W z t tr) (q : Fin Q) :
    (tr.idx q).state.hist.seen.card + 1 ≤ t := by
  rw [← (tr.certified q).valid.reachable.rank_eq]
  exact ok.rank q

private theorem Budget.count (ok : Budget S W z t tr) (q : Fin Q) (x : Fin M) :
    (tr.idx q).state.count x ≤ t := by
  unfold Variants.C1.Ledger.State.count
  cases (tr.idx q).state.owner with
  | none => exact Nat.zero_le _
  | some u => exact ((tr.idx q).state.hist.count_le u x).trans (ok.card q)

private theorem Budget.view (ok : Budget S W z t tr) (q : Fin Q) {v : View}
    (sub : v ⊆ (tr.idx q).state.hist.seen) : (viewCode v).length ≤ listCap t := by
  unfold viewCode listCap
  refine (list_bound encUnary _ (d := atomCap t) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro i hi
    have h := ((tr.idx q).state.hist.before (sub ((Finset.mem_sort _).mp hi))).le.trans
      (ok.rank q)
    rw [size_unary,atomCap]
    omega
  rw [Finset.length_sort]
  exact (Finset.card_le_card sub).trans (Nat.le_of_succ_le (ok.card q))

private theorem patch_length {n : ℕ} (xs : Patch (P z).PK (Bits n))
    (h : PatchFits W z t (M+1) xs) (hm : M+1 ≤ t) :
    (patchCode W z xs).length ≤ listCap t :=
  map_bound xs _ (h.1.trans hm) h.2

private theorem entry_length (v : Entry M (P z).PK (Bits (bits z)))
    (hm : M+1 ≤ t) (hi : v.id ≤ t) (hv : (viewCode v.past).length ≤ listCap t)
    (hp : PatchFits W z t (M+1) v.patch) :
    (entryCode W z v).length ≤ entryCap t := by
  have e : (eventCode v.event).length ≤ atomCap t := by
    cases v.event <;> simp only [eventCode,eventWord,size_pair,unaryWord_length,atomCap] <;>
      omega
  have w := patch_length v.patch hp hm
  simp only [entryCode,entryWord,item,size_pair,unaryWord_length,entryCap]
  omega

private theorem Budget.history (ok : Budget S W z t tr) (q : Fin Q) (x : Fin M) :
    (historyCode W z ((((tr.idx q).state.hist.inbox x).sort (· ≤ ·)).map
      (tr.app q).data.fetch)).length ≤ historyCap t := by
  let g := (tr.idx q).state.hist
  apply map_bound
  · rw [List.length_map,Finset.length_sort]
    exact (Finset.card_le_card (g.sub x)).trans (Nat.le_of_succ_le (ok.card q))
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have mem := g.sub x ((Finset.mem_sort _).mp hi)
  apply entry_length _ ok.users ((g.before mem).le.trans (ok.rank q))
  · exact ok.view q (g.closed i mem)
  change PatchFits W z t (M+1) ((tr.app q).data.messages i)
  rw [Stage.Trace.app,(tr.same q).1]
  exact ok.stored _ q.isLt.le i

private theorem Budget.held (ok : Budget S W z t tr) (q : Fin Q) :
    (heldCode S z (Stage.contents tr.k (tr.idx q) q (tr.cmd q) (tr.keys q))).length ≤
      listCap t := by
  apply map_bound
  · rw [Stage.contents,List.length_map]
    unfold Stage.exposeList
    split
    · rename_i x _
      rw [Variants.C1.D1Recovery.ids,Retention.keep,List.length_take,Finset.length_sort]
      have sub : Variants.C1.rows (tr.idx q).state.hist.event
          ((tr.idx q).state.hist.inbox x) x ⊆ (tr.idx q).state.hist.seen :=
        Finset.Subset.trans (Finset.filter_subset _ _) ((tr.idx q).state.hist.sub x)
      exact (min_le_right _ _).trans ((Finset.card_le_card sub).trans
        (Nat.le_of_succ_le (ok.card q)))
    exact Nat.zero_le _
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have mem : i ∈ (tr.idx q).state.hist.seen := by
    unfold Stage.exposeList at hi
    split at hi
    · exact (tr.idx q).state.hist.sub _ (Variants.C1.D1Recovery.id_row hi).1
    contradiction
  have h := ((tr.idx q).state.hist.before mem).le.trans (ok.rank q)
  have := ok.width
  dsimp only
  cases tr.keys q (Stage.memberOf (tr.idx q) q i) <;>
    simp only [item,D1Exec.optional,D1Exec.on,off,PPT.message,List.length_ofFn,
      size_pair,unaryWord_length,List.length_cons,List.length_nil,atomCap] <;> omega

private theorem read_length (v : Option (Bits (bits z))) (h : bits z ≤ t) :
    (read (D1Exec.optional List.ofFn v)).length ≤ replyCap t := by
  cases v <;>
    simp only [read,item,D1Exec.optional,off,D1Exec.on,size_pair,unaryWord_length,
      List.length_cons,List.length_nil,List.length_ofFn,replyCap] <;> omega

private theorem snapshot_length (v : Snapshot M (P z).PK (P z).SK (Bits (bits z)))
    (seen : (viewCode v.seen).length ≤ listCap t) (count : v.count ≤ t)
    (hist : (historyCode W z v.history).length ≤ historyCap t)
    (held : (heldCode S z v.held).length ≤ listCap t) :
    (snapshot (snapshotCode S W z v)).length ≤ replyCap t := by
  simp only [snapshot,snapshotCode,snapshotWord,item,size_pair,unaryWord_length,replyCap]
  omega

def responseAt (tr : World P bits z Q M A) (q : Fin Q) (y : Option (Bits (bits z))) :=
  Stage.response (tr.app q).data (tr.cmd q) (tr.patch q)
    (Stage.contents tr.k (tr.idx q) q (tr.cmd q) (tr.keys q)) y

theorem Budget.response (ok : Budget S W z t tr) (q : Fin Q)
    (y : Option (Bits (bits z))) :
    (replyCode S W z (responseAt tr q y)).length ≤ replyCap t := by
  dsimp only [responseAt,Stage.response]
  cases h : (tr.app q).data.idx.plan (tr.cmd q) with
  | deny =>
    have no : denied.length ≤ replyCap t := by
      simp only [denied,item,size_pair,unaryWord_length,List.length_nil,replyCap]
      omega
    rcases tr.cmd q with b | r
    · exact no
    cases r <;> first | exact no | exact read_length none ok.width
  | create x =>
    have hm := ok.users
    simp only [replyCode,created,item,size_pair,unaryWord_length,replyCap]
    omega
  | publish a =>
    let v : Entry M (P z).PK (Bits (bits z)) :=
      ⟨(tr.idx q).state.hist.rank,a,(tr.idx q).state.hist.inbox a.author,tr.patch q⟩
    have hv := entry_length v ok.users (ok.rank q)
      (ok.view q ((tr.idx q).state.hist.sub _)) (ok.patch q)
    have hc := ok.count q a.author
    change (published ((tr.idx q).state.count a.author + 1) (entryCode W z v)).length ≤ _
    simp only [published,item,size_pair,unaryWord_length,replyCap]
    omega
  | receive x i =>
    have mem : i ∈ (tr.idx q).state.hist.seen := by
      cases hu : tr.cmd q with
      | inl b => rw [hu] at h; contradiction
      | inr r =>
        rw [hu] at h
        exact (Variants.C1.Ledger.receive_origin
          (show Variants.C1.Ledger.plan (tr.idx q).state r = .receive x i from h)).2.2.1
    have bound := ((tr.idx q).state.hist.before mem).le.trans (ok.rank q)
    simp only [replyCode,delivered,item,size_pair,unaryWord_length,replyCap]
    omega
  | expose x =>
    apply snapshot_length
    · exact ok.view q ((tr.idx q).state.hist.sub x)
    · exact ok.count q x
    · exact ok.history q x
    · exact ok.held q
  | ask => exact read_length y ok.width

section Actual

variable {n : ℕ} {a : Machine.Program} {tape : Word}
    {tr : World P bits z Q (n+1) Machine.Cell}

private theorem Budget.steps (ok : Budget S W z t tr)
    (player : tr.client = client S W a z n tape) (initial : z+tape.length ≤ t)
    (j : ℕ) (hj : j ≤ Q) :
    Machine.Fits a (replyCap t) (tr.step j).value.app.localState := by
  induction j with
  | zero =>
    rw [tr.start]
    change Machine.Fits a _ tr.client.init
    rw [player]
    apply init_fits S W a (fun _ ↦ n) z tape
    rw [boot_length,replyCap]
    omega
  | succ j ih =>
    let q : Fin Q := ⟨j,hj⟩
    have prev : Machine.Fits a (replyCap t) (tr.app q).localState := by
      rw [Stage.Trace.app,(tr.same q).2.1]
      exact ih (by omega)
    let y := (Stage.selectWord (tr.idx q) q (tr.cmd q) (tr.deposited q)).1
    let r := responseAt tr q y
    have short : (replyCode S W z r).length ≤ replyCap t := ok.response q y
    have after : Machine.Fits a (replyCap t) (tr.client.react (tr.app q).localState r) := by
      rw [player]
      exact react_fits S W a (fun _ ↦ n) z tape prev r short
    rw [show j+1 = q.val+1 from rfl,tr.last]
    dsimp only [Stage.settled,Stage.conclude]
    dsimp only [r,responseAt,y,Stage.Trace.idx,Stage.Trace.cmd] at after
    cases hu : Stage.command tr.client (tr.app q) with
    | inl => exact prev
    | inr => rw [hu] at after; exact after

theorem Budget.prefix_length (ok : Budget S W z t tr)
    (player : tr.client = client S W a z n tape) (initial : z+tape.length ≤ t)
    (i : ℕ) (hi : i ≤ Q*(n+1+1)) :
    (Machine.memory z (tr.run i).value.app.localState).length ≤ Machine.space a (replyCap t) := by
  apply memory_length
  · rw [replyCap]
    omega
  rcases hi.eq_or_lt with same | lt
  · rw [same]
    exact ok.steps player initial Q le_rfl
  obtain ⟨⟨q,o⟩,he⟩ :=
    finProdFinEquiv.surjective (⟨i,lt⟩ : Fin (Q*(n+1+1)))
  have atSlot : i = q.val*(n+1+1) + o.val :=
    (congrArg Fin.val he).symm.trans (Birth.slot_val q o)
  rw [atSlot,(tr.track q o.val (Nat.le_of_lt_succ o.isLt)).2.1]
  exact ok.steps player initial q.val q.isLt.le

end Actual

def baseSize (Q M n z r lane : ℕ) := (Q+1) + (M+1) + n + z + r + lane

def room (a : Machine.Program) (Q M n z r lane : ℕ) :=
  Machine.space a (replyCap (baseSize Q M n z r lane))

section Interface

theorem budget_of_length (r : ℕ) {lane : ℕ}
    (h : (laneCode S W z tr.lane).length ≤ lane) :
    Budget S W z (baseSize Q M (bits z) z r lane) tr := by
  constructor <;> unfold baseSize <;> omega

theorem response_length (S : Setup P bits) (W : Wire P) (tr : World P bits z Q M A)
    (r : ℕ) (q : Fin Q) (y : Option (Bits (bits z))) :
    (replyCode S W z (responseAt tr q y)).length ≤
      replyCap (baseSize Q M (bits z) z r (laneCode S W z tr.lane).length) :=
  (budget_of_length r le_rfl).response q y

variable {n : ℕ} {a : Machine.Program} {tape : Word}
    {tr : World P bits z Q (n+1) Machine.Cell}

theorem player_room {lane : ℕ} (player : tr.client = client S W a z n tape)
    (h : (laneCode S W z tr.lane).length ≤ lane) (i : ℕ) (hi : i ≤ Q * (n+1+1)) :
    (Machine.memory z (tr.run i).value.app.localState).length ≤
      room a Q (n+1) (bits z) z tape.length lane :=
  (budget_of_length tape.length h).prefix_length player (by unfold baseSize; omega) i hi

theorem actual_room (player : tr.client = client S W a z n tape)
    (i : ℕ) (hi : i ≤ Q * (n+1+1)) :
    (Machine.memory z (tr.run i).value.app.localState).length ≤
      room a Q (n+1) (bits z) z tape.length (laneCode S W z tr.lane).length :=
  player_room player le_rfl i hi

theorem covered_room {T : ℕ} {rows : Fin T → Embedding.Work P bits z (Q*(n+1+1))}
    (player : tr.client = client S W a z n tape)
    (h : D1Exec.Covered rows tr.lane) (i : ℕ) (hi : i ≤ Q * (n+1+1)) :
    (Machine.memory z (tr.run i).value.app.localState).length ≤
      room a Q (n+1) (bits z) z tape.length
        (D1Exec.memory (Q*(n+1+1)) (D1Exec.bank S W z rows).length) :=
  player_room player h.length i hi

variable {X : Type} {e : X ↪ Word} {q m nbits zw r lane : X → ℕ}

theorem baseSize_time (hq : ComputableInPolyTime q e encUnary)
    (hm : ComputableInPolyTime m e encUnary) (hb : ComputableInPolyTime nbits e encUnary)
    (hz : ComputableInPolyTime zw e encUnary) (hr : ComputableInPolyTime r e encUnary)
    (hl : ComputableInPolyTime lane e encUnary) :
    ComputableInPolyTime
      (fun x ↦ baseSize (q x) (m x) (nbits x) (zw x) (r x) (lane x)) e encUnary := by
  have h := unary_add' (unary_add' hq (.const 1)) (unary_add' hm (.const 1))
  exact unary_add' (unary_add' (unary_add' (unary_add' h hb) hz) hr) hl

theorem room_time (a : Machine.Program) (hq : ComputableInPolyTime q e encUnary)
    (hm : ComputableInPolyTime m e encUnary) (hb : ComputableInPolyTime nbits e encUnary)
    (hz : ComputableInPolyTime zw e encUnary) (hr : ComputableInPolyTime r e encUnary)
    (hl : ComputableInPolyTime lane e encUnary) :
    ComputableInPolyTime
      (fun x ↦ room a (q x) (m x) (nbits x) (zw x) (r x) (lane x)) e encUnary :=
  (space_time a).comp (replyCap_time (baseSize_time hq hm hb hz hr hl))

end Interface

theorem Budget.message_length (ok : Budget S W z t tr) (i : ℕ) (hi : i ≤ Q*(M+1))
    (j : ℕ) :
    (patchCode W z ((tr.run i).value.app.data.messages j)).length ≤ listCap t := by
  apply patch_length _ _ ok.users
  rcases hi.eq_or_lt with same | lt
  · rw [same]
    exact ok.stored Q le_rfl j
  obtain ⟨⟨q,o⟩,he⟩ :=
    finProdFinEquiv.surjective (⟨i,lt⟩ : Fin (Q*(M+1)))
  have atSlot : i = q.val*(M+1) + o.val :=
    (congrArg Fin.val he).symm.trans (Birth.slot_val q o)
  rw [atSlot,(tr.track q o.val (Nat.le_of_lt_succ o.isLt)).1]
  exact ok.stored q.val q.isLt.le j

theorem Budget.batch_length (ok : Budget S W z t tr) (i : ℕ) (hi : i ≤ Q*(M+1)) :
    (patchCode W z (tr.run i).value.app.batch).length ≤ listCap t := by
  apply patch_length _ _ ok.users
  rcases hi.eq_or_lt with same | lt
  · rw [same]
    change PatchFits W z t (M+1) (tr.step Q).value.app.batch
    rw [empty_batch _ _ le_rfl]
    exact ⟨Nat.zero_le _,by simp⟩
  obtain ⟨⟨q,o⟩,he⟩ :=
    finProdFinEquiv.surjective (⟨i,lt⟩ : Fin (Q*(M+1)))
  have atSlot : i = q.val*(M+1) + o.val :=
    (congrArg Fin.val he).symm.trans (Birth.slot_val q o)
  rw [atSlot]
  have h := ok.batch q o.val (Nat.le_of_lt_succ o.isLt)
  exact ⟨h.1.trans o.isLt.le,h.2⟩

end BeeKEMVariants.Dynamic.D1Port
