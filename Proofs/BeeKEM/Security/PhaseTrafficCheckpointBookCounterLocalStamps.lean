module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterLocalView

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Counter

namespace Local

namespace Stamps

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

open ViewData (own)
variable {l l' : View} {g : DAG}

def latest (qs : List (Query (User m))) (x : User m) (l : View) := (own qs x l).sup id

def old (qs : List (Query (User m))) (x : User m) (l : View) :=
  ((own qs x l).filter (· ≤ Scan.lastAdd qs l x)).sup id

def marked (F : Feature m q 2) (qs : List (Query (User m))) (i : Wide.Slot q)
    (x : User m) (l : View) :=
  (Finset.univ.filter (fun j : Wide.Slot q ↦
    j < i ∧ j.val+1 ∈ own qs x l ∧ ViewData.tag F qs j = 1)).sup fun j ↦ j.val+1

def present (qs : List (Query (User m))) (l : View) :=
  (Scan.updates qs).any fun r ↦ decide (r.2 ∈ l)

theorem own_iff : d ∈ own qs x l ↔ d ∈ l ∧ Query.update x d ∈ qs := by
  simp only [own,Finset.mem_filter,Scan.mem_updates]

theorem present_iff : present qs l = true ↔ ∃ e ∈ l, IsUpdate qs e := by
  simp only [present,List.any_eq_true,Prod.exists,Scan.mem_updates,decide_eq_true_eq]
  exact ⟨fun ⟨a,e,up,h⟩ ↦ ⟨e,h,a,up⟩,fun ⟨e,h,a,up⟩ ↦ ⟨a,e,up,h⟩⟩

theorem member_iff (log : Timing.EntryLog g qs) (closed : Timing.Positive g l)
    (pos : 0 < d) (rot : Query.update x d ∈ qs) :
    d ≤ latest qs x l ↔ d ∈ l := by
  rw [latest,Finset.le_sup_iff pos]
  simp only [own_iff,id_eq]
  exact ⟨fun ⟨_,⟨mem,up⟩,le⟩ ↦ log.prefix closed mem up pos rot le,
    fun mem ↦ ⟨d,⟨mem,rot⟩,le_rfl⟩⟩

theorem received_iff (log : Timing.EntryLog g qs) (snap : Timing.Positive g l)
    (event : Timing.Positive g (g.atEvent d)) :
    latest qs x (g.atEvent d) ≤ latest qs x l ↔ Timing.Received g qs x l d := by
  rw [latest,Finset.sup_le_iff]
  simp only [own_iff,id_eq,and_imp]
  exact forall_congr' fun j ↦ forall_congr' fun mem ↦
    forall_congr' fun up ↦ member_iff log snap (event.pos j mem) up

theorem old_iff (log : Timing.EntryLog g qs) (snap : Timing.Positive g l)
    (event : Timing.Positive g (g.atEvent d)) :
    old qs x l ≤ latest qs x (g.atEvent d) ↔ Timing.JoinsBefore g qs d l x := by
  rw [old,Finset.sup_le_iff]
  simp only [Finset.mem_filter,own_iff,id_eq,and_imp]
  constructor
  · intro ok j mem up off
    exact (Scan.lastAdd_lt (snap.pos j mem)).mp (lt_of_not_ge fun le ↦
      off ((member_iff log event (snap.pos j mem) up).mp (ok j mem up le)))
  intro before j mem up le
  apply (member_iff log event (snap.pos j mem) up).mpr
  exact Classical.byContradiction fun outside ↦
    le.not_gt ((Scan.lastAdd_lt (snap.pos j mem)).mpr (before j mem up outside))

theorem earlier_iff : marked F t.log i x l ≤ d ↔
    ∀ j, Before F t i x l j → j.val+1 ≤ d := by
  rw [marked,Finset.sup_le_iff]
  constructor
  · rintro h j ⟨lt,mark,mem,up⟩
    exact h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,own_iff.mpr ⟨mem,up⟩,mark⟩)
  intro h j mem
  obtain ⟨_,lt,here,on⟩ := Finset.mem_filter.mp mem
  exact h j ⟨lt,on,own_iff.mp here⟩

theorem marked_iff (log : Timing.EntryLog t.dag t.log)
    (event : Timing.Positive t.dag (t.dag.atEvent d)) :
    marked F t.log i x l ≤ latest t.log x (t.dag.atEvent d) ↔
      ∀ j, Before F t i x l j → j.val+1 ∈ t.dag.atEvent d := by
  rw [earlier_iff (t := t)]
  exact forall_congr' fun j ↦ forall_congr' fun h ↦
    member_iff log event (Nat.succ_pos _) h.2.2.2

theorem empty_iff :
    early x = true ∧ marked F t.log i x l = 0 ↔ Empty F (preMark early) t i x l := by
  rw [← Nat.le_zero,earlier_iff (t := t)]
  simp [Empty,preMark]

def accepts (F : Feature m q 2) (early : User m → Bool) (qs : List (Query (User m)))
    (i : Wide.Slot q) (x : User m) (l : View) (dst : Nat) : Bool :=
  let before := marked F qs i x l
  decide ((early x = true ∧ before = 0) ∨
    ((early x ≠ true → old qs x l ≤ dst) ∧
      (i.val+1 ∈ l ∨ (present qs l = true ∧ dst ≤ latest qs x l ∧ before ≤ dst))))

def Pair (F : Feature m q 2) (early : User m → Bool) (t : Trace m)
    (i : Wide.Slot q) (x : User m) (l : View) : Prop :=
  Empty F (preMark early) t i x l ∨
    ((preMark early x → Timing.JoinsBefore t.dag t.log (i.val+1) l x) ∧
      (i.val+1 ∈ l ∨ ((∃ e ∈ l, IsUpdate t.log e) ∧
        Timing.Received t.dag t.log x l (i.val+1) ∧
        ∀ j, Before F t i x l j → j.val+1 ∈ t.dag.atEvent (i.val+1))))

theorem accepts_iff (log : Timing.EntryLog t.dag t.log) (up : IsUpdate t.log (i.val+1))
    (leak : Query.compromise x l ∈ t.log) :
    accepts F early t.log i x l (latest t.log x (t.dag.atEvent (i.val+1))) = true ↔
      Pair F early t i x l := by
  have event := log.toActual.event (Nat.succ_pos _) up
  have snap := log.toActual.snapshot leak
  simp only [accepts,decide_eq_true_eq,empty_iff (t := t),old_iff log snap event,
    present_iff,received_iff log snap event,marked_iff log event,Pair,preMark]

theorem through (sub : qs <+: ys) (known : IsUpdate qs (i.val+1)) :
    throughRow i qs = throughRow i ys := by
  obtain ⟨rest,rfl⟩ := sub
  obtain ⟨a,rot⟩ := known
  exact (Learning.Journey.cut_before rest ⟨_,rot,rfl⟩).symm

structure Snapshot (t : Trace m) (qs : List (Query (User m))) (x : User m) (l : View) : Prop where
  sub : qs <+: t.log
  up : ∀ y j, j ∈ l → (Query.update y j ∈ qs ↔ Query.update y j ∈ t.log)
  add : ∀ a j, j ∈ l → (Query.add a x j ∈ qs ↔ Query.add a x j ∈ t.log)

theorem snapshot (log : Timing.Actual t.dag t.log) (order : t.log.Pairwise Opening.Earlier)
    (sub : qs <+: t.log) (leak : Query.compromise x l ∈ qs) : Snapshot t qs x l := by
  have prior {op : Query (User m)} (mem : Pack.issued op ∈ l) (h : op ∈ t.log) : op ∈ qs := by
    have pos := log.positive x l (sub.subset leak) _ mem
    obtain ⟨rest,eq⟩ := sub
    rw [← eq] at order h
    exact Check.earlier_in_prefix order leak h pos mem
  exact ⟨sub,fun _ _ mem ↦ ⟨fun h ↦ sub.subset h,prior mem⟩,fun _ _ mem ↦ ⟨fun h ↦ sub.subset h,prior mem⟩⟩

theorem Snapshot.own_eq (ok : Snapshot t qs x l) : own qs x l = own t.log x l := by
  ext j
  rw [own_iff,own_iff]
  exact and_congr_right fun h ↦ ok.up x j h

theorem Snapshot.old_eq (ok : Snapshot t qs x l) : old qs x l = old t.log x l := by
  have same : Scan.added qs l x = Scan.added t.log l x := by
    ext j
    rw [Scan.mem_added,Scan.mem_added]
    exact and_congr_right fun h ↦ exists_congr fun a ↦ ok.add a j h
  rw [old,old,ok.own_eq,Scan.lastAdd,Scan.lastAdd,same]

theorem Snapshot.marked_eq (ok : Snapshot t qs x l) :
    marked F qs i x l = marked F t.log i x l := by
  unfold marked
  congr 1
  ext j
  rw [Finset.mem_filter,Finset.mem_filter]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  rw [ok.own_eq]
  refine and_congr_right fun h ↦ ?_
  have mem := own_iff.mp h
  rw [ViewData.tag,ViewData.tag,through ok.sub ⟨x,(ok.up x _ mem.1).mpr mem.2⟩]

theorem Snapshot.present_eq (ok : Snapshot t qs x l) : present qs l = present t.log l := by
  rw [Bool.eq_iff_iff,present_iff,present_iff]
  exact exists_congr fun j ↦ and_congr_right fun h ↦ exists_congr fun a ↦ ok.up a _ h

theorem Snapshot.accepts_eq (ok : Snapshot t qs x l) :
    accepts F early qs i x l d = accepts F early t.log i x l d := by
  rw [Bool.eq_iff_iff]
  dsimp only [accepts]
  rw [decide_eq_true_eq,decide_eq_true_eq,ok.marked_eq,ok.present_eq,ok.old_eq,latest,latest,ok.own_eq]

def destination (qs : List (Query (User m))) (i : Wide.Slot q) (x : User m) :=
  let xs := throughRow i qs
  latest xs x ((Bands.decode xs).atEvent (i.val+1))

theorem destination_eq (real : Learning.Replayed t)
    (sub : qs <+: t.log) (asked : IsUpdate qs (i.val+1)) :
    destination qs i x = latest t.log x (t.dag.atEvent (i.val+1)) := by
  have up : IsUpdate t.log (i.val+1) := by obtain ⟨a,h⟩ := asked; exact ⟨a,sub.subset h⟩
  have ev : (Bands.decode (throughRow i t.log)).atEvent (i.val+1) = t.dag.atEvent (i.val+1) := by
    rw [DAG.atEvent,DAG.atEvent,real.decoded i _ (Nat.succ_pos _) le_rfl]
  dsimp only [destination]
  rw [through sub asked,ev,latest,latest]
  congr 1
  ext j
  rw [own_iff,own_iff]
  refine and_congr_right fun h ↦ ?_
  obtain ⟨pos,hi⟩ := real.toGround.range up h
  have u := Guard.update_iff (i := i) (a := x) real pos hi
  rwa [Guard.part,Guard.complete_update] at u

def pair (F : Feature m q 2) (early : User m → Bool) (qs : List (Query (User m)))
    (i : Wide.Slot q) (x : User m) (l : View) :=
  accepts F early qs i x l (destination qs i x)

theorem pair_iff (real : Learning.Replayed t) (log : Timing.EntryLog t.dag t.log)
    (order : t.log.Pairwise Opening.Earlier)
    (sub : qs <+: t.log) (asked : IsUpdate qs (i.val+1)) (leak : Query.compromise x l ∈ qs) :
    pair F early qs i x l = true ↔ Pair F early t i x l := by
  have saved := snapshot log.toActual order sub leak
  have up : IsUpdate t.log (i.val+1) := by obtain ⟨a,h⟩ := asked; exact ⟨a,sub.subset h⟩
  rw [pair,saved.accepts_eq,destination_eq real sub asked,accepts_iff log up (sub.subset leak)]

def origins (F : Feature m q 2) (early : User m → Bool) (qs : List (Query (User m)))
    (i : Wide.Slot q) :=
  let pre := throughRow i qs
  Guard.subset (rosterLeast (Bands.decode pre) (Guard.complete pre) i)
    (Guard.localMask (table q early) F i.succ pre)

theorem origins_iff (real : Learning.Replayed t) (sub : qs <+: t.log)
    (rot : IsUpdate qs (i.val+1)) :
    origins F early qs i = true ↔ Contains F (flag q (preMark early)) t i := by
  rw [origins,through sub rot]
  change (Guard.guarded (table q early) F i.succ t).row i = true ↔ _
  rw [Guard.row_iff _ _ _ _ real,pick]
  constructor
  · rintro ⟨init,row⟩
    refine ⟨fun x need ↦ first_iff.mp (init _ (rosterLeast_initial.mpr need)),?_⟩
    intro j path ne
    exact ((row_iff.mp (row j (rosterLeast_row.mpr path))).resolve_left ne).2
  intro haveAll
  exact ⟨fun x req ↦ first_iff.mpr (haveAll.1 x (rosterLeast_initial.mp req)),
    fun j req ↦ haveAll.row (rosterLeast_row.mp req)⟩

def onRead (F : Feature m q 2) (early : User m → Bool)
    (qs : List (Query (User m))) (i : Wide.Slot q) : Bool :=
  origins F early qs i &&
    decide (∀ j, Common.target (Common.all m) qs j = true → i ≠ j →
      ViewData.tag F qs (min i j) = 1) &&
    decide (∀ p ∈ Scan.leaks qs, pair F early qs i p.1 p.2 = true)

def onLeak (F : Feature m q 2) (early : User m → Bool)
    (qs : List (Query (User m))) (x : User m) (l : View) : Bool :=
  decide (∀ i, Common.target (Common.all m) qs i = true → pair F early qs i x l = true)

def permit (F : Feature m q 2) (early : User m → Bool)
    (pre : List (Query (User m))) (r : Query (User m)) : Bool :=
  let xs := pre ++ [r]
  match r with
  | .challenge _ _ e =>
    decide (∀ i, e = i.val+1 → Common.target (Common.all m) xs i = true →
      onRead F early xs i = true)
  | .compromise x l => onLeak F early xs x l
  | _ => true

def Steps (F : Feature m q 2) (early : User m → Bool)
    (qs : List (Query (User m))) : Prop :=
  ∀ pre r post, qs = pre ++ r :: post → permit F early pre r = true

theorem Steps.prefix (ok : Steps F early qs) (sub : ys <+: qs) : Steps F early ys := by
  intro left r right eq
  obtain ⟨rest,rfl⟩ := sub
  exact ok left r (right ++ rest) (by simp [eq])

structure Read (F : Feature m q 2) (early : User m → Bool)
    (xs : List (Query (User m))) (i : Wide.Slot q) : Prop where
  target : Targets (Common.all m) xs i
  cover : origins F early xs i = true
  earlier : ∀ j, Targets (Common.all m) xs j → i ≠ j → ViewData.tag F xs (min i j) = 1
  pair : ∀ x l, Query.compromise x l ∈ xs → Stamps.pair F early xs i x l = true

theorem Steps.read (ok : Steps F early t.log) (clock : t.log.Pairwise Ordered)
    (target : Targets (Common.all m) t.log i) :
    ∃ pre, pre <+: t.log ∧ Read F early pre i := by
  obtain ⟨⟨a,c,on,h⟩,up⟩ := target
  obtain ⟨pre,rest,eq⟩ := List.append_of_mem h
  let r := Query.challenge a c (i.val+1)
  have here : t.log = (pre ++ [r]) ++ rest := by simpa [r] using eq
  have sent := Check.prior_point (t := t)
    clock here (u := a) (c := c) (by simp [r]) up
  have seen : Targets (Common.all m) (pre ++ [r]) i := ⟨⟨a,c,on,by simp [r]⟩,sent.2.2⟩
  have pass := ok _ _ _ eq
  dsimp only [permit] at pass
  have granted := (of_decide_eq_true pass) i rfl ((Common.target_iff ..).mpr seen)
  simp only [onRead,Bool.and_eq_true,decide_eq_true_eq,Common.target_iff,Prod.forall,
    Scan.mem_leaks] at granted
  obtain ⟨⟨cover,lower⟩,leaks⟩ := granted
  exact ⟨_,⟨rest,here.symm⟩,seen,cover,lower,leaks⟩

theorem Steps.leak (ok : Steps F early qs) (leak : Query.compromise x l ∈ qs) :
    ∃ pre, pre <+: qs ∧ Query.compromise x l ∈ pre ∧
      ∀ i, Targets (Common.all m) pre i → pair F early pre i x l = true := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem leak
  have pass := ok _ _ _ eq
  simp only [permit,onLeak,decide_eq_true_eq,Common.target_iff] at pass
  exact ⟨pre ++ [.compromise x l],⟨post,by simp [eq]⟩,by simp,pass⟩

theorem Steps.previous (ok : Steps F early t.log) (clock : t.log.Pairwise Ordered) :
    Previous F t := by
  intro i j hi hj lt
  obtain ⟨left,subL,ci⟩ := ok.read (t := t) clock hi
  obtain ⟨right,subR,cj⟩ := ok.read (t := t) clock hj
  rcases List.prefix_or_prefix_of_prefix subL subR with earlier | earlier
  · have target := Recovery.Fixed.lift earlier ci.target
    have mark := cj.earlier i target lt.ne'
    rw [min_eq_right lt.le,ViewData.tag,through subR target.2] at mark
    exact mark
  have mark := ci.earlier j (Recovery.Fixed.lift earlier cj.target) lt.ne
  rw [min_eq_left lt.le,ViewData.tag,through subL ci.target.2] at mark
  exact mark

theorem Steps.notified (ok : Steps F early t.log) (real : Learning.Replayed t)
    (log : Timing.EntryLog t.dag t.log) (order : t.log.Pairwise Opening.Earlier)
    (clock : t.log.Pairwise Ordered) : Notified F early t := by
  intro i hit x l leak
  obtain ⟨read,subR,ci⟩ := ok.read (t := t) clock hit
  obtain ⟨saved,subS,mem,permit⟩ := ok.leak leak
  rcases List.prefix_or_prefix_of_prefix subS subR with older | older
  · have seen := older.subset mem
    exact (pair_iff real log order subR ci.target.2 seen).mp (ci.pair x l seen)
  have target := Recovery.Fixed.lift older ci.target
  exact (pair_iff real log order subS target.2 mem).mp (permit i target)

theorem Steps.fits (ok : Steps F early t.log) (real : Learning.Replayed t)
    (log : Timing.EntryLog t.dag t.log) (order : t.log.Pairwise Opening.Earlier)
    (clock : t.log.Pairwise Ordered) (safe : BeePred t.dag k t.log) :
    ∃ b, Between F k (table q early) b t := by
  by_cases hit : ∃ i : Wide.Slot q, Targets (Common.all m) t.log i
  · obtain ⟨i,last⟩ := Common.Interval.exists_latest hit
    have supported (j : Wide.Slot q) (asked : Targets (Common.all m) t.log j) :
        Contains F (flag q (preMark early)) t j := by
      obtain ⟨pre,sub,passed⟩ := ok.read (t := t) clock asked
      exact (origins_iff real sub passed.target.2).mp passed.cover
    refine ⟨i.succ,?_,?_,?_⟩
    · intro x need
      obtain ⟨j,h,leaf⟩ := least_initial.mp need
      exact (pick_first i x).mpr ((supported j h).1 x leaf)
    · intro j need
      obtain ⟨a,asked,path⟩ := least_row.mp need
      have le := path.depends.le.trans (last.last a asked)
      apply (pick_row i j).mpr
      rcases le.eq_or_lt with same | small
      · exact .inl same
      refine .inr ⟨small,?_⟩
      by_cases eq : j = a
      · subst a
        exact ok.previous clock j i asked last.hit small
      exact (supported a asked).2 j path eq
    rw [pick]
    exact ((ok.notified real log order clock).reports.seen log.toActual last.hit).wallet
      log safe (Targets.checkpoint last.hit).1
  refine ⟨0,of_valid ?_⟩
  change ValidMask (Common.all m) k t _
  rw [blank]
  exact Common.Interval.valid_of_empty hit

open Private.Window

theorem Steps.last {K : Suite} {Ω : Type} {n : Nat}
    (D : Data (User m) Ω K n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player K n m) (a : Nat)
    (ok : Steps F early ((D.derived f).game.run A k w ω).log) :
    ∃ b, Between F a (table q early) b
      (Last.front a (Public.visible ((D.derived f).game.run A k w ω))) := by
  let t := Public.visible ((D.derived f).game.run A k w ω)
  let B := Agreement.Observe.Windows.Only.player a A
  let v := Public.visible ((D.derived f).game.run B k w ω)
  have eq : v = Last.front a t := Last.front_eq D f k ω w A a
  have sub : v.log <+: t.log := by rw [eq]; exact Agreement.Observe.Windows.latest_pre a t.log
  have safe : BeePred v.dag a v.log := eq.symm ▸ Last.front_safe a t
  rw [← eq]
  exact (ok.prefix sub).fits (t := v) (Learning.Replayed.derived D f B k w ω.1 ω.2)
    (Truth.derived D f B k w ω).log (Opening.chronology D f B k w ω)
    (Traffic.ordered D f B k w ω) safe

end Stamps

end Local

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
