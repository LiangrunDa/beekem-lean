module

public import Proofs.BeeKEMVariants.D1.Stage.Receipt
public import Proofs.BeeKEMVariants.D1.Machine.Exec
public import Proofs.BeeKEM.PPT.Frontier.MachineTime

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Port
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret (Bits)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Stage (Entry Held Patch Reply Snapshot Client)
open Variants.C1 (Event)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {M Q z : ℕ}

def eventWord (tag author subject : ℕ) :=
  pair (unaryWord tag) (pair (unaryWord author) (unaryWord subject))

def eventCode : Event (Fin M) → Word
  | .grant u x => eventWord 0 u.val x.val
  | .join x => eventWord 1 x.val x.val
  | .update x => eventWord 2 x.val x.val
  | .remove u x => eventWord 3 u.val x.val

def item (i : ℕ) (v : Word) := pair (unaryWord i) v

def pushItem (i : ℕ) (v xs : Word) := encList encBits [item i v] ++ xs

def entryWord (i : ℕ) (event past patch : Word) :=
  item i (pair event (pair past patch))

def snapshotWord (seen : Word) (count : ℕ) (history held : Word) :=
  pair seen (item count (pair history held))

def ready := item 0 []
def denied := item 1 []
def created (u : ℕ) := item 2 (unaryWord u)
def published (count : ℕ) (entry : Word) := item 3 (item count entry)
def delivered (i : ℕ) := item 4 (unaryWord i)
def snapshot (v : Word) := item 5 v
def read (v : Word) := item 6 v

section Code

variable (S : Setup P bits) (W : Wire P) (z : ℕ)

def patchCode {n : ℕ} (xs : Patch (P z).PK (Bits n)) :=
  encList encBits (xs.map fun a ↦ item a.1 (D1Exec.packetCode W z a.2))

def heldCode (xs : Held (P z).SK) :=
  encList encBits (xs.map fun a ↦ item a.1 (D1Exec.optional (PPT.message S z) a.2))

def entryCode {n : ℕ} (a : Entry M (P z).PK (Bits n)) :=
  entryWord a.id (eventCode a.event) (viewCode a.past) (patchCode W z a.patch)

def historyCode {n : ℕ} (xs : List (Entry M (P z).PK (Bits n))) :=
  encList encBits (xs.map (entryCode W z))

def snapshotCode {n : ℕ} (v : Snapshot M (P z).PK (P z).SK (Bits n)) :=
  snapshotWord (viewCode v.seen) v.count (historyCode W z v.history) (heldCode S z v.held)

def replyCode : Reply M (P z).PK (P z).SK (Bits (bits z)) → Word
  | .ready => ready
  | .denied => denied
  | .created u => created u.val
  | .published n e => published n (entryCode W z e)
  | .delivered j => delivered j
  | .snapshot v => snapshot (snapshotCode S W z v)
  | .read y => read (D1Exec.optional List.ofFn y)

theorem patch_cons {n : ℕ} (i : ℕ) (v : Controller.Packet (P z).PK (Bits n))
    (xs : Patch (P z).PK (Bits n)) :
    pushItem i (D1Exec.packetCode W z v) (patchCode W z xs) = patchCode W z ((i,v)::xs) := by
  simp only [pushItem, patchCode, List.map_cons, encList_cons, encList_nil, List.append_nil]

theorem held_cons (i : ℕ) (v : Option (P z).SK) (xs : Held (P z).SK) :
    pushItem i (D1Exec.optional (PPT.message S z) v) (heldCode S z xs) =
      heldCode S z ((i,v)::xs) := by
  simp only [pushItem, heldCode, List.map_cons, encList_cons, encList_nil, List.append_nil]

theorem history_snoc {n : ℕ} (v : Entry M (P z).PK (Bits n))
    (xs : List (Entry M (P z).PK (Bits n))) :
    snocLog (historyCode W z xs) (entryCode W z v) = historyCode W z (xs ++ [v]) := by
  simp only [historyCode,snocLog,List.map_append,List.map_cons,List.map_nil,encList_append]

end Code

section Time
variable {X : Type} {e : X ↪ Word} {i j k : X → ℕ} {u v w r : X → Word}

theorem eventWord_time (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x ↦ eventWord (i x) (j x) (k x)) e encBits :=
  pair_time (unaryWord_time hi) (pair_time (unaryWord_time hj) (unaryWord_time hk))

theorem item_time (hi : ComputableInPolyTime i e encUnary)
    (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x ↦ item (i x) (v x)) e encBits :=
  pair_time (unaryWord_time hi) hv

theorem pushItem_time (hi : ComputableInPolyTime i e encUnary)
    (hv : ComputableInPolyTime v e encBits) (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ pushItem (i x) (v x) (w x)) e encBits :=
  bitsAppend (TreeStack.one_time (item_time hi hv)) hw

theorem entryWord_time (hi : ComputableInPolyTime i e encUnary)
    (hu : ComputableInPolyTime u e encBits) (hv : ComputableInPolyTime v e encBits)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ entryWord (i x) (u x) (v x) (w x)) e encBits :=
  item_time hi (pair_time hu (pair_time hv hw))

theorem snapshotWord_time (hu : ComputableInPolyTime u e encBits)
    (hi : ComputableInPolyTime i e encUnary) (hv : ComputableInPolyTime v e encBits)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ snapshotWord (u x) (i x) (v x) (w x)) e encBits :=
  pair_time hu (item_time hi (pair_time hv hw))

theorem ready_time : ComputableInPolyTime (fun _ : X ↦ ready) e encBits := .const _
theorem denied_time : ComputableInPolyTime (fun _ : X ↦ denied) e encBits := .const _

theorem created_time (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ created (i x)) e encBits :=
  item_time (.const 2) (unaryWord_time hi)

theorem published_time (hi : ComputableInPolyTime i e encUnary)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ published (i x) (u x)) e encBits :=
  item_time (.const 3) (item_time hi hu)

theorem delivered_time (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ delivered (i x)) e encBits :=
  item_time (.const 4) (unaryWord_time hi)

theorem snapshot_time (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ snapshot (u x)) e encBits :=
  item_time (.const 5) hu

theorem read_time (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ read (u x)) e encBits :=
  item_time (.const 6) hu

end Time

section Player
variable (S : Setup P bits) (W : Wire P) (a : Machine.Program)

def bootWord (z : ℕ) (tape : Word) := clientInput z tape [] ready

def client (z m : ℕ) (tape : Word) :
    Client (m+1) (P z).PK (P z).SK (Bits (bits z)) Machine.Cell where
  init := Machine.beginAt a (bootWord z tape)
  move := Machine.decideAt a m
  react s y := Machine.next a s (replyCode S W z y)

variable (m : ℕ → ℕ) (z : ℕ) (tape : Word)

theorem acts (d : ℕ) :
    let reply := replyCode (M := m z+1) S W z
    let start := fun y ↦ clientInput z tape [] (reply y)
    Acts (Machine.drive a m) (Machine.policy a (m z) start reply) requestCode start reply
      (Machine.memory z) d (Machine.space a) :=
  Machine.acts a m z tape [] _ d

theorem boot_eq :
    (Machine.drive a m).boot (bootWord z tape) =
      Machine.memory z (client S W a z (m z) tape).init :=
  Machine.boot a m tape [] ready

theorem move_eq (s : Machine.Cell) :
    (Machine.drive a m).move (Machine.memory z s) =
      command requestCode ((client S W a z (m z) tape).move s) :=
  Machine.move a m s

theorem react_eq (s : Machine.Cell) (y : Reply (m z+1) (P z).PK (P z).SK (Bits (bits z))) :
    (Machine.drive a m).resume (Machine.memory z s,replyCode S W z y) =
      Machine.memory z ((client S W a z (m z) tape).react s y) :=
  Machine.resume a m s _

theorem boot_length : (bootWord z tape).length = 2*z + 2*tape.length + 4 := by
  simp only [bootWord,clientInput,ready,item,unaryWord,TreeStack.size_pair,TreeStack.size_unary,
    List.length_nil]
  omega

theorem init_fits {n : ℕ} (h : (bootWord z tape).length ≤ n) :
    Machine.Fits a n (client S W a z (m z) tape).init :=
  Machine.fits_store a _ h

theorem react_fits {n : ℕ} {s : Machine.Cell} (h : Machine.Fits a n s)
    (y : Reply (m z+1) (P z).PK (P z).SK (Bits (bits z)))
    (short : (replyCode S W z y).length ≤ n) :
    Machine.Fits a n ((client S W a z (m z) tape).react s y) := by
  rcases s with _ | ⟨j,v⟩
  · trivial
  exact Machine.fits_store a _ (max_le h.1 short)

theorem memory_length {n : ℕ} {s : Machine.Cell} (hz : z ≤ n) (h : Machine.Fits a n s) :
    (Machine.memory z s).length ≤ Machine.space a n := by
  rcases s with _ | ⟨j,v⟩
  · simp only [Machine.memory,modeState,maybeCode,absent,TreeStack.size_pair,TreeStack.size_unary,
      List.length_nil,Machine.space]
    omega
  have eq : Machine.store a j v = some (j,v) := ite_eq_left h.2
  rw [← eq]
  exact Machine.store_size a _ hz h.1

theorem space_time : ComputableInPolyTime (Machine.space a) encUnary encUnary := by
  have input := ComputableInPolyTime.id' (encIn := encUnary)
  exact unary_add' (unary_add' (unary_mul' (.const 4) input) (.const 6))
    (Machine.capacity_time a)

variable {X : Type} {e : X ↪ Word} {Z : X → ℕ} {u v : X → Word}

theorem bootWord_time (hz : ComputableInPolyTime Z e encUnary)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ bootWord (Z x) (u x)) e encBits :=
  pair_time (TreeStack.unary_time hz) (pair_time hu (pair_time (.const []) ready_time))

theorem boot_time (hm : ComputableInPolyTime m encUnary encUnary)
    (hz : ComputableInPolyTime Z e encUnary) (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ (Machine.drive a m).boot (bootWord (Z x) (u x))) e encBits :=
  (Machine.drive_time a hm).boot.comp (bootWord_time hz hu)

theorem move_time (hm : ComputableInPolyTime m encUnary encUnary)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ (Machine.drive a m).move (u x)) e
      (encProd encBool (encProd encBool encBits)) :=
  (Machine.drive_time a hm).move.comp hu

theorem react_time (hm : ComputableInPolyTime m encUnary encUnary)
    (hu : ComputableInPolyTime u e encBits) (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x ↦ (Machine.drive a m).resume (u x,v x)) e encBits :=
  (Machine.drive_time a hm).resume.comp (hu.prod hv)

end Player

section Lists

variable {n : ℕ} (S : Setup P bits) (W : Wire P)

def includeWord (active : Bool) (i : ℕ) (pkt batch : Word) :=
  if active then pushItem i pkt batch else batch

theorem includeWord_eq {A : Type} (c : Client M (P z).PK (P z).SK (Bits n) A)
    (x : Stage.App Q M (P z).PK (Bits n) A) (q : Fin Q) (o : ℕ)
    (v : Controller.Packet (P z).PK (Bits n)) :
    includeWord (x.data.idx.active q (Stage.command c x) o) o (D1Exec.packetCode W z v)
        (patchCode W z x.batch) = patchCode W z (Stage.includePacket c x q o v) := by
  unfold includeWord Stage.includePacket
  split
  · exact patch_cons W z o v x.batch
  · rfl

def fetchWord (events past patches : Word) (i : ℕ) :=
  entryWord i (get events i) (get past i) (get patches i)

def fetchHistory (events past patches seen : Word) :=
  encList encBits ((viewRead seen).map (fetchWord events past patches))

theorem fetchHistory_eq (d : Stage.Public Q M (P z).PK (Bits n)) (u : Fin M)
    (events past patches : Word)
    (ok : ∀ i ∈ d.idx.state.hist.inbox u,
      get events i = eventCode (d.idx.state.hist.event i) ∧
      get past i = viewCode (d.idx.state.hist.dag.past i) ∧
      get patches i = patchCode W z (d.messages i)) :
    fetchHistory events past patches (viewCode (d.idx.state.hist.inbox u)) =
      historyCode W z (((d.idx.state.hist.inbox u).sort (· ≤ ·)).map d.fetch) := by
  rw [fetchHistory,viewRead_value,historyCode,List.map_map]
  apply congrArg (encList encBits)
  apply List.map_congr_left
  intro i hi
  obtain ⟨he,hp,hm⟩ := ok i ((Finset.mem_sort _).mp hi)
  rw [fetchWord,he,hp,hm]
  rfl

def collect (xs : List ℕ) (lookup : ℕ → Word) :=
  encList encBits (xs.map fun i ↦ item i (lookup i))

theorem collect_eq (k : ℕ) (s : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M)
    (sk : Fin (Q*(M+1)) → Option (P z).SK) (lookup : ℕ → Word)
    (ok : ∀ i ∈ Stage.exposeList k s u,
      lookup i = D1Exec.optional (PPT.message S z) (sk (Stage.memberOf s q i))) :
    collect (Stage.exposeList k s u) lookup =
      heldCode S z (Stage.contents k s q u sk) := by
  rw [collect,heldCode,Stage.contents,List.map_map]
  exact congrArg (encList encBits) (List.map_congr_left fun i hi ↦ congrArg (item i) (ok i hi))

variable {X : Type} {e : X ↪ Word} {u v w r : X → Word} {b : X → Bool} {i : X → ℕ}

theorem includeWord_time (hb : ComputableInPolyTime b e encBool)
    (hi : ComputableInPolyTime i e encUnary) (hu : ComputableInPolyTime u e encBits)
    (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x ↦ includeWord (b x) (i x) (u x) (v x)) e encBits :=
  hb.ite (pushItem_time hi hu hv) hv

theorem fetchWord_time (hu : ComputableInPolyTime u e encBits)
    (hv : ComputableInPolyTime v e encBits) (hw : ComputableInPolyTime w e encBits)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ fetchWord (u x) (v x) (w x) (i x)) e encBits :=
  entryWord_time hi (get_time hu hi) (get_time hv hi) (get_time hw hi)

theorem fetchHistory_time (hu : ComputableInPolyTime u e encBits)
    (hv : ComputableInPolyTime v e encBits) (hw : ComputableInPolyTime w e encBits)
    (hr : ComputableInPolyTime r e encBits) :
    ComputableInPolyTime (fun x ↦ fetchHistory (u x) (v x) (w x) (r x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have f := fetchWord_time (hu.comp p) (hv.comp p) (hw.comp p)
    (ComputableInPolyTime.snd e encUnary)
  exact (mapWith f id' (viewRead_time hr)).of_enc_eq fun _ ↦ rfl

theorem collect_time {xs : X → List ℕ} {lookup : X → ℕ → Word}
    (hx : ComputableInPolyTime xs e (encList encUnary))
    (hf : ComputableInPolyTime (fun y : X × ℕ ↦ lookup y.1 y.2) (encProd e encUnary) encBits) :
    ComputableInPolyTime (fun x ↦ collect (xs x) (lookup x)) e encBits := by
  have f := item_time (ComputableInPolyTime.snd e encUnary) hf
  exact (mapWith f id' hx).of_enc_eq fun _ ↦ rfl

end Lists

def advance (a : Machine.Program) (m : ℕ → ℕ) (st reply : Word) :=
  if ((Machine.drive a m).move st).1 then st else (Machine.drive a m).resume (st,reply)

theorem advance_time {X : Type} {e : X ↪ Word} {u v : X → Word}
    (a : Machine.Program) {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary)
    (hu : ComputableInPolyTime u e encBits) (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x ↦ advance a m (u x) (v x)) e encBits :=
  (move_time a m hm hu).fst'.ite hu (react_time a m hm hu hv)

theorem advance_eq (S : Setup P bits) (W : Wire P) (a : Machine.Program) (m : ℕ → ℕ)
    (z : ℕ) (tape : Word)
    (x : Stage.App Q (m z+1) (P z).PK (Bits (bits z)) Machine.Cell) (q : Fin Q)
    (batch : Patch (P z).PK (Bits (bits z))) (held : Held (P z).SK)
    (y : Option (Bits (bits z))) :
    let c := client S W a z (m z) tape
    let r := Stage.response x.data (Stage.command c x) batch held y
    advance a m (Machine.memory z x.localState) (replyCode S W z r) =
      Machine.memory z (Stage.conclude c x q batch held y).localState := by
  dsimp only [advance,Stage.conclude,Stage.command]
  rw [move_eq S W a m z tape,react_eq S W a m z tape]
  cases (client S W a z (m z) tape).move x.localState <;> rfl

section Reply

def decisionCode : Variants.C1.Ledger.Decision (Fin M) → Word
  | .deny => eventWord 0 0 0
  | .create u => eventWord 1 u.val 0
  | .publish e => item 2 (eventCode e)
  | .receive x i => eventWord 3 x.val i
  | .expose x => eventWord 4 x.val 0
  | .ask b i => eventWord (if b then 5 else 6) 0 i

def refusal (req : Word) :=
  if (left req).length = 4 ∨ (left req).length = 6 then read D1Exec.off else denied

def recipient (plan : Word) :=
  if (left plan).length = 2 then (left (right (right plan))).length
  else (left (right plan)).length

def responseWord (req plan : Word) (rank count : ℕ) (seen batch history held value : Word) :=
  let tag := (left plan).length
  if tag = 0 then refusal req
  else if tag = 1 then created (left (right plan)).length
  else if tag = 2 then published (count+1) (entryWord rank (right plan) seen batch)
  else if tag = 3 then delivered (right (right plan)).length
  else if tag = 4 then snapshot (snapshotWord seen count history held)
  else read value

theorem recipient_publish (v : Event (Fin M)) :
    recipient (decisionCode (.publish v)) = v.author.val := by
  cases v <;> simp [recipient,decisionCode,item,eventCode,eventWord,left_pair,right_pair,
    unaryWord_length,Variants.C1.Event.author]

theorem recipient_expose (x : Fin M) :
    recipient (decisionCode (.expose x)) = x.val := by
  simp [recipient,decisionCode,eventWord,left_pair,right_pair,unaryWord_length]

theorem responseWord_eq {m : ℕ} (S : Setup P bits) (W : Wire P)
    (d : Stage.Public Q (m+1) (P z).PK (Bits (bits z))) (u : Stage.Command (m+1))
    (w : Patch (P z).PK (Bits (bits z))) (v : Held (P z).SK) (y : Option (Bits (bits z)))
    (count : ℕ) (seen hist : Word)
    (hp : ∀ e, d.idx.plan u = .publish e → count = d.idx.state.count e.author ∧
      seen = viewCode (d.idx.state.hist.inbox e.author))
    (hs : ∀ x, d.idx.plan u = .expose x → count = d.idx.state.count x ∧
      seen = viewCode (d.idx.state.hist.inbox x) ∧
      hist = historyCode W z (((d.idx.state.hist.inbox x).sort (· ≤ ·)).map d.fetch)) :
    responseWord (command requestCode u).2.2 (decisionCode (d.idx.plan u))
      d.idx.state.hist.rank count seen (patchCode W z w) hist (heldCode S z v)
      (D1Exec.optional List.ofFn y) = replyCode S W z (Stage.response d u w v y) := by
  unfold Stage.response
  cases h : d.idx.plan u with
  | deny =>
    change refusal (command requestCode u).2.2 = _
    rcases u with b | r
    · rfl
    cases r <;> rfl
  | publish a =>
    obtain ⟨rfl,rfl⟩ := hp a h
    rfl
  | expose x =>
    obtain ⟨rfl,rfl,rfl⟩ := hs x h
    rfl
  | create x =>
    simp [responseWord,decisionCode,eventWord,left_pair,right_pair,unaryWord_length,replyCode]
  | receive x i =>
    simp [responseWord,decisionCode,eventWord,left_pair,right_pair,unaryWord_length,replyCode]
  | ask b i => cases b <;> rfl

variable {X : Type} {e : X ↪ Word} {req plan seen batch history held value : X → Word}
    {rank count : X → ℕ}

theorem refusal_time (hr : ComputableInPolyTime req e encBits) :
    ComputableInPolyTime (fun x ↦ refusal (req x)) e encBits := by
  have tag := length_bits.comp (left_time hr)
  exact (decide_or (tag.decide_eq' (.const 4)) (tag.decide_eq' (.const 6))).ite_decide
    (.const (read D1Exec.off)) denied_time

theorem recipient_time (hp : ComputableInPolyTime plan e encBits) :
    ComputableInPolyTime (fun x ↦ recipient (plan x)) e encUnary :=
  ((length_bits.comp (left_time hp)).decide_eq' (.const 2)).ite_decide
    (length_bits.comp (left_time (right_time (right_time hp))))
    (length_bits.comp (left_time (right_time hp)))

theorem responseWord_time (hr : ComputableInPolyTime req e encBits)
    (hp : ComputableInPolyTime plan e encBits) (hi : ComputableInPolyTime rank e encUnary)
    (hc : ComputableInPolyTime count e encUnary) (hs : ComputableInPolyTime seen e encBits)
    (hb : ComputableInPolyTime batch e encBits) (hx : ComputableInPolyTime history e encBits)
    (hh : ComputableInPolyTime held e encBits) (hv : ComputableInPolyTime value e encBits) :
    ComputableInPolyTime (fun x ↦ responseWord (req x) (plan x) (rank x) (count x) (seen x)
      (batch x) (history x) (held x) (value x)) e encBits := by
  have tag := length_bits.comp (left_time hp)
  have create := created_time (length_bits.comp (left_time (right_time hp)))
  have publish := published_time (unary_add' hc (.const 1))
    (entryWord_time hi (right_time hp) hs hb)
  have deliver := delivered_time (length_bits.comp (right_time (right_time hp)))
  have snap := snapshot_time (snapshotWord_time hs hc hx hh)
  exact (tag.decide_eq' (.const 0)).ite_decide (refusal_time hr)
    ((tag.decide_eq' (.const 1)).ite_decide create
      ((tag.decide_eq' (.const 2)).ite_decide publish
        ((tag.decide_eq' (.const 3)).ite_decide deliver
          ((tag.decide_eq' (.const 4)).ite_decide snap (read_time hv)))))

end Reply

end BeeKEMVariants.Dynamic.D1Port
