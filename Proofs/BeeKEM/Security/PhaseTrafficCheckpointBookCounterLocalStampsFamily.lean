module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterLocalStamps
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckReceipt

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

section Eligibility

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

variable {l : View}

theorem steps_iff (real : Learning.Replayed t) (log : Timing.EntryLog t.dag t.log)
    (order : t.log.Pairwise Opening.Earlier) (clock : t.log.Pairwise Ordered) :
    Steps F early t.log ↔
      (∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
        Contains F (flag q (preMark early)) t i) ∧ Previous F t ∧ Notified F early t := by
  constructor
  · intro ok
    refine ⟨?_,ok.previous (t := t) clock,ok.notified real log order clock⟩
    intro i hit
    obtain ⟨pre,sub,seen⟩ := ok.read (t := t) clock hit
    exact (origins_iff real sub seen.target.2).mp seen.cover
  rintro ⟨sources,older,seen⟩ pre r post eq
  have sub : pre ++ [r] <+: t.log := ⟨post,by simp [eq]⟩
  have marked (a b : Wide.Slot q)
      (lo : Targets (Common.all m) (pre ++ [r]) a)
      (hi : Targets (Common.all m) (pre ++ [r]) b) (lt : a < b) :
      ViewData.tag F (pre ++ [r]) a = 1 := by
    rw [ViewData.tag,through sub lo.2]
    exact older a b (Recovery.Fixed.lift sub lo) (Recovery.Fixed.lift sub hi) lt
  have one (i : Wide.Slot q) (hit : Targets (Common.all m) (pre ++ [r]) i)
      (x : User m) (s : View) (leak : Query.compromise x s ∈ pre ++ [r]) :
      pair F early (pre ++ [r]) i x s = true :=
    (pair_iff real log order sub hit.2 leak).mpr (seen i (Recovery.Fixed.lift sub hit)
      x s (sub.subset leak))
  cases r with
  | challenge a c d =>
    dsimp only [permit]
    apply decide_eq_true
    intro i _ target
    have hit := (Common.target_iff ..).mp target
    simp only [onRead,Bool.and_eq_true,decide_eq_true_eq,Common.target_iff,
      Prod.forall,Scan.mem_leaks]
    refine ⟨⟨(origins_iff real sub hit.2).mpr (sources i (Recovery.Fixed.lift sub hit)),?_⟩,
      one i hit⟩
    intro j hj ne
    rcases ne.lt_or_gt with lt | gt
    · rw [min_eq_left lt.le]
      exact marked i j hit hj lt
    rw [min_eq_right gt.le]
    exact marked j i hj hit gt
  | compromise x s =>
    simp only [permit,onLeak,decide_eq_true_eq,Common.target_iff]
    exact fun i hit ↦ one i hit x s (by simp)
  | _ => rfl

theorem of_schedule (real : Learning.Replayed t) (log : Timing.EntryLog t.dag t.log)
    (order : t.log.Pairwise Opening.Earlier) (clock : t.log.Pairwise Ordered)
    (ok : Schedule F early t) : Steps F early t.log := by
  apply (steps_iff real log order clock).mpr
  exact ⟨fun _ hit ↦ ⟨fun _ need ↦ ok.sent.first real hit need,
    fun _ path _ ↦ ok.sent.marked real hit path⟩,
    fun j _ hj _ _ ↦ (ok.sent j hj).1,ok.seen⟩

theorem shared (off : early x = true) (published : present qs l = true)
    (left : marked F qs i x l ≤ destination qs i x)
    (right : destination qs i x ≤ latest qs x l) :
    pair F early qs i x l = true := by
  dsimp only [pair,accepts]
  exact decide_eq_true (.inr ⟨fun no ↦ (no off).elim,.inr ⟨published,right,left⟩⟩)

theorem unused (off : early x = true) (blank : marked F qs i x l = 0) :
    pair F early qs i x l = true := by
  dsimp only [pair,accepts]
  exact decide_eq_true (.inl ⟨off,blank⟩)

end Eligibility

section Online

open Pack.Syntax (state Response)
open Check.Receipt (Taken)

variable {m q k L n : Nat} {P : Suite} {F : Feature m q 2} {early : User m → Bool}
    {E : Fin L → User m → Bool} {xs : List (Query (User m))}
    {r : Query (User m)} {a : Request (User m)}

theorem snoc_iff : Steps F early (xs ++ [r]) ↔
    Steps F early xs ∧ permit F early xs r = true := by
  constructor
  · exact fun ok ↦ ⟨ok.prefix ⟨[r],rfl⟩, ok xs r [] rfl⟩
  rintro ⟨old,ok⟩ pre query post eq
  induction post using List.reverseRecOn with
  | nil =>
    obtain ⟨rfl,same⟩ := List.append_inj eq (by
      have h := congrArg List.length eq
      simp at h ⊢
      omega)
    obtain rfl := (List.cons.inj same).1
    exact ok
  | append_singleton rest b _ =>
    rw [← List.cons_append,← List.append_assoc] at eq
    obtain ⟨prior,_⟩ := List.append_inj eq (by
      have h := congrArg List.length eq
      simp at h ⊢
      omega)
    exact old pre query rest prior

structure Cursor (m L : Nat) where
  log : List (Query (User m))
  pool : Finset (Fin L)
  st : Pack.Syntax.State (User m)
  used : Taken (User m)

def start (m L : Nat) : Cursor m L := ⟨[], Finset.univ, none, ∅⟩

def advance (F : Feature m q 2) (E : Fin L → User m → Bool) (c : Cursor m L)
    (a : Request (User m)) : Cursor m L :=
  let answer := Check.Eval.step c.st a
  let query := a.record answer
  ⟨c.log ++ [query],c.pool.filter fun i ↦ permit F (E i) c.log query,answer.state,
    (Check.Receipt.read c.st c.used 0 a).2⟩

variable {c : Cursor m L}

def Exact (F : Feature m q 2) (E : Fin L → User m → Bool) (c : Cursor m L) : Prop :=
  ∀ i, i ∈ c.pool ↔ Steps F (E i) c.log

theorem initial : Exact F E (start m L) := by
  intro i
  simp [start,Steps]

theorem Exact.next (ok : Exact F E c) : Exact F E (advance F E c a) := by
  intro i
  simp only [advance,Finset.mem_filter,ok i,snoc_iff]

def Possible (k : Nat) (c : Cursor m L) (a : Request (User m)) (y : Response (User m) P n) : Prop :=
  ∃ (I : Public.Inputs (User m) P) (st : Public.State (User m) P)
    (j : Nat) (out : Public.Root (User m) P → Bits n) (use : ReadTree.Policy (Bits n)),
    c.st = state st ∧ c.used = st.2 ∧
      Check.Receipt.reply out use j a (I.plain k st a) = y

def Follows (F : Feature m q 2) (E : Fin L → User m → Bool) (k : Nat) (c : Cursor m L) :
    Strategy (User m) (Response (User m) P n) → Prop
  | .stop _ => True
  | .ask a go => (advance F E c a).pool.Nonempty ∧
    ∀ y, Possible k c a y → Follows F E k (advance F E c a) (go y)

theorem Follows.of_closed
    {Inv : Cursor m L → Strategy (User m) (Response (User m) P n) → Prop}
    {go : Strategy (User m) (Response (User m) P n)}
    (closed : ∀ c a next, Inv c (.ask a next) → Exact F E c → c.pool.Nonempty →
      (advance F E c a).pool.Nonempty ∧ ∀ y, Possible k c a y → Inv (advance F E c a) (next y))
    (here : Inv c go) (valid : Exact F E c) (live : c.pool.Nonempty) :
    Follows F E k c go := by
  induction go generalizing c with
  | stop => trivial
  | ask a next ih =>
    obtain ⟨one,rule⟩ := closed c a next here valid live
    exact ⟨one,fun y ok ↦ ih y (rule y ok) valid.next one⟩

variable {I : Public.Inputs (User m) P} {st : Public.State (User m) P}
    {j : Nat} {out : Public.Root (User m) P → Bits n} {use : ReadTree.Policy (Bits n)}

theorem progress (I : Public.Inputs (User m) P) (k : Nat) (pc : c.st = state st)
    (seen : c.used = st.2) :
    (advance F E c a).st = state (I.plain k st a).state ∧
    (advance F E c a).used = (I.plain k st a).state.2 ∧
    (advance F E c a).log = c.log ++ [a.record (I.plain k st a)] := by
  simp only [advance,pc,seen,Check.Eval.step_eq,Pack.Syntax.next I k,
    Pack.Syntax.record I k]
  exact ⟨trivial,(Check.Receipt.agree (fun _ ↦ fun _ : Fin 0 ↦ false)
    (fun _ _ x ↦ x) I k st 0 a).1,trivial⟩

theorem Follows.complete {go : Strategy (User m) (Response (User m) P n)}
    (ok : Follows F E k c go) (live : c.pool.Nonempty) (exactly : Exact F E c)
    (pc : c.st = state st) (seen : c.used = st.2)
    (save : Transcript (User m) → Transcript (User m))
    (kept : ∀ t, (save t).log = c.log ++ t.log) :
    ∃ i, Steps F (E i) (((I.script k st j save go).fill out).eval use).log := by
  induction go generalizing c st j save with
  | stop b =>
    obtain ⟨i,hi⟩ := live
    refine ⟨i,?_⟩
    change Steps F (E i) (save ⟨Public.graph st,[],b,false⟩).log
    simp only [kept,List.append_nil]
    exact (exactly i).mp hi
  | ask r next ih =>
    rw [Public.Inputs.script]
    dsimp only
    rw [Check.Receipt.reading]
    obtain ⟨state',used',log'⟩ := progress (a := r) (F := F) (E := E) I k pc seen
    exact ih _ (ok.2 _ ⟨I,st,j,out,use,pc,seen,rfl⟩) ok.1 exactly.next state' used' _
      (fun t ↦ by rw [kept,log',List.append_assoc]; rfl)

variable {A : Wide.Player P n m} {Ω : Type}

def Allowed (F : Feature m q 2) (E : Fin L → User m → Bool) (k : Nat)
    (A : Wide.Player P n m) : Prop :=
  ∀ init, Follows F E k (start m L) (A (.inl (.ready init)))

theorem Allowed.last (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n)) (a : Nat) (pos : 0 < L)
    (ok : Allowed F E k A) :
    ∃ i b, Between F a (table q (E i)) b
      (Private.Window.Last.front a (Public.visible ((D.derived f).game.run A k w ω))) := by
  have hit : ∃ i, Steps F (E i)
      (Public.visible ((D.derived f).game.run A k w ω)).log := by
    rw [D.derived_tree]
    exact (ok _).complete ⟨⟨0,pos⟩,Finset.mem_univ _⟩ initial rfl rfl id (fun _ ↦ rfl)
  obtain ⟨i,pass⟩ := hit
  exact ⟨i,Steps.last D f k ω w A a pass⟩

end Online

open Private.Window
open Sampling (Setup)
open Private (Original Tagged rawPlayer flexPlayer count protocol)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    {σ : Nat → Type} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q} {A : Original P bits m σ r}
    {T : Tagged P bits m q σ r}

variable {L : Nat → Nat} {pos : ∀ z, 0 < L z} {F : Flags m q} {R : Programs F}
    {E : Options.Choices m L} {C : Plans m q}

def Policy (r : Nat → Nat) (E : Options.Choices m L) (F : Flags m q)
    (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) tags,
    Allowed (F j.val z k) (Options.marks E j.val z k) k (X j.val z tags)

theorem Policy.all (ok : Policy r E F X) : (book pos E R).All hh S f r X := by
  refine Options.assemble_all ?_
  intro z k hk le j ω
  exact Allowed.last (protocol S hh m q z) (f z) k (fun _ ↦ false) ω k (pos z)
    (ok z k hk le j (Derived.tags ω.1))

def Raw (E : Options.Choices m L) (F : Flags m q) (A : Original P bits m σ r) :=
  Policy r E F (fun j z _ ↦ rawPlayer q A j z)

def Flex (E : Options.Choices m L) (F : Flags m q) (T : Tagged P bits m q σ r) :=
  Policy r E F (flexPlayer T)

theorem Raw.all (ok : Raw E F A) : (book pos E R).RawAll hh S r A := Policy.all ok
theorem Flex.all (ok : Flex E F T) : (book pos E R).FlexAll hh S r T := Policy.all ok

theorem Raw.counter (ok : Raw E (flags C) A) : (Counter.book pos E C).RawAll hh S r A :=
  Raw.all (R := programs C) ok

theorem Flex.counter (ok : Flex E (flags C) T) : (Counter.book pos E C).FlexAll hh S r T :=
  Flex.all (R := programs C) ok

end Stamps

end Local

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
