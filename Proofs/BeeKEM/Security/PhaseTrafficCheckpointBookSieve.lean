module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterLocalStampsFamily
public import Proofs.BeeKEM.Security.PhaseTrafficScanAuditPrefix
public import Proofs.BeeKEM.Security.GeneralRecoveryTail

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints.Sieve

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Agreement (StableLog)
open Agreement.Observe.Windows (latest latest_top latest_pre latest_safe)
open Private.Window (Book)

section Log

variable {m q L W k n : Nat} {F : Feature m q W} {D : Online m q L}
    {t : Trace m} {i : Wide.Slot q} {b : Fin L} {M : Mask m q}
    {xs ys : List (Query (User m))} {x : User m} {s : View}

def retired (M : Mask m q) (k : Nat) (xs : List (Query (User m))) (x : User m) (s : View) :=
  let marked := Scan.selectedIssues M xs x s
  decide (marked.Nonempty → k ≤ Scan.issuedAfter xs s x (marked.sup id))

theorem retired_iff : retired M k xs x s = true ↔
    (M.initial x = true → k ≤ Scan.later xs s x (Scan.lastAdd xs s x)) ∧
    ∀ j, M.row j = true → j.val+1 ∈ s → Query.update x (j.val+1) ∈ xs →
      k ≤ Scan.issuedAfter xs s x (j.val+1) := by
  rw [retired,decide_eq_true_eq]
  constructor
  · intro old
    have all (a : Nat) (h : a ∈ Scan.selectedIssues M xs x s) :
        k ≤ Scan.issuedAfter xs s x a :=
      (old ⟨a,h⟩).trans (Scan.issuedAfter_antitone (Scan.le_lastSelected h))
    refine ⟨fun keep ↦ ?_, fun j on mem sent ↦
      all _ (Scan.mem_selectedIssues.mpr (.inr ⟨j,on,mem,sent,rfl⟩))⟩
    rw [← Scan.after_adds]
    exact all _ (Scan.mem_selectedIssues.mpr (.inl ⟨keep,rfl⟩))
  rintro ⟨head,rows⟩ used
  change k ≤ Scan.issuedAfter xs s x (Scan.lastSelected M xs x s)
  rcases Scan.mem_selectedIssues.mp (Scan.lastSelected_mem used) with
    ⟨hold,eq⟩ | ⟨j,on,mem,sent,eq⟩
  · rw [eq,Scan.after_adds]
    exact head hold
  · rw [eq]
    exact rows j on mem sent

def permit (D : Online m q L) (F : Feature m q W) (b : Fin L) (k : Nat)
    (pre : List (Query (User m))) (r : Query (User m)) : Bool :=
  let now := pre ++ [r]
  match r with
  | .challenge _ _ d =>
    decide (∀ i : Wide.Slot q, d = i.val+1 → Common.target (Common.all m) now i = true →
      (Guard.program D F).read b i (throughRow i now) = true)
  | .compromise u l => retired (Guard.localMask D F b now) k now u l
  | _ => true

def Steps (D : Online m q L) (F : Feature m q W) (b : Fin L) (k : Nat)
    (xs : List (Query (User m))) : Prop :=
  ∀ pre r, pre ++ [r] <+: xs → permit D F b k pre r = true

theorem Steps.prefix (ok : Steps D F b k xs) (sub : ys <+: xs) : Steps D F b k ys :=
  fun pre r p ↦ ok pre r (p.trans sub)

theorem frozen {g : DAG} (time : StableLog g t.dag xs t.log)
    (leak : Query.compromise x s ∈ xs) :
    retired (Guard.localMask D F b xs) k xs x s =
      retired ((D.planWith F.cut).selected b t) k t.log x s := by
  rw [Bool.eq_iff_iff,retired_iff,retired_iff]
  have prior := time.leak _ _ leak
  rw [time.initial prior]
  refine and_congr Iff.rfl (forall_congr' fun j ↦ ?_)
  rw [time.issued prior]
  by_cases seen : j.val+1 ∈ s
  · rw [time.rotates (prior seen)]
    by_cases up : Query.update x (j.val+1) ∈ t.log
    · have old := (time.rotates (prior seen)).mpr up
      have same := ScanRows.Audit.same_row (D := D) (F := F) (i := b)
        (v := ⟨g,xs,false,false⟩) (t := t) (s := j) time.prefix ⟨x,old⟩
      change (Guard.localMask D F b xs).row j = _ at same
      rw [same]
    simp [up]
  simp [seen]

theorem read_iff (real : Learning.Replayed t) (sub : xs <+: t.log)
    (up : IsUpdate xs (i.val+1)) :
    (Guard.program D F).read b i (throughRow i xs) = true ↔
    Neighborhood.Sub (rosterLeast t.dag t.log i) ((D.planWith F.cut).selected b t) := by
  rw [Rows.Counter.Local.Stamps.through sub up]
  exact Guard.row_iff D F b t real i

theorem steps_iff (real : Learning.Replayed t) (clock : t.log.Pairwise Ordered)
    (stable : ∀ pre, pre <+: t.log → StableLog (Agreement.replay pre) t.dag pre t.log) :
    Steps D F b k t.log ↔ Between F k D b t := by
  constructor
  · intro ok
    have origins (i : Wide.Slot q) (hit : Targets (Common.all m) t.log i) :
        Neighborhood.Sub (rosterLeast t.dag t.log i) ((D.planWith F.cut).selected b t) := by
      obtain ⟨⟨u,c,on,h⟩,up⟩ := hit
      obtain ⟨pre,rest,eq⟩ := List.append_of_mem h
      let r := Query.challenge u c (i.val+1)
      have part : t.log = (pre ++ [r]) ++ rest := by simpa [r] using eq
      have sub : pre ++ [r] <+: t.log := ⟨rest,part.symm⟩
      have sent := Check.prior_point (t := t) clock part (u := u) (c := c) (by simp [r]) up
      have target : Targets (Common.all m) (pre ++ [r]) i := ⟨⟨u,c,on,by simp [r]⟩,sent.2.2⟩
      have guard := ok pre r sub
      simp only [r,permit,decide_eq_true_eq] at guard
      exact (read_iff real sub target.2).mp (guard i rfl ((Common.target_iff ..).mpr target))
    constructor
    · intro x need
      obtain ⟨i,h,root⟩ := Common.least_initial.mp need
      exact (origins i h).1 _ (rosterLeast_initial.mpr root)
    · intro j need
      obtain ⟨i,h,path⟩ := Common.least_row.mp need
      exact (origins i h).2 _ (rosterLeast_row.mpr path)
    intro x s leak
    obtain ⟨pre,rest,eq⟩ := List.append_of_mem leak
    have sub : pre ++ [.compromise x s] <+: t.log := ⟨rest,by simp [eq]⟩
    apply retired_iff.mp
    rw [← frozen (x := x) (s := s) (stable _ sub) (by simp)]
    exact ok _ _ sub
  intro good pre r sub
  cases r with
  | challenge u c d =>
    dsimp only [permit]
    apply decide_eq_true
    intro i _ hit
    have atNow := (Common.target_iff ..).mp hit
    have atEnd : Targets (Common.all m) t.log i := Traffic.target_later
      (v := ⟨t.dag,_,false,false⟩) (t := t) sub atNow
    apply (read_iff real sub atNow.2).mpr
    exact ⟨fun x need ↦ good.initial x (Common.least_initial.mpr
      ⟨i,atEnd,rosterLeast_initial.mp need⟩),fun j path ↦ good.row j
      (Common.least_row.mpr ⟨i,atEnd,rosterLeast_row.mp path⟩)⟩
  | compromise x s =>
    have old : Query.compromise x s ∈ pre ++ [.compromise x s] := by simp
    dsimp only [permit]
    rw [frozen (stable _ sub) old]
    exact retired_iff.mpr (good.wallet x s (sub.subset old))
  | _ => rfl

variable {P : Suite} {Ω : Type} (G : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m)

theorem last_iff (a : Nat) :
    Steps D F b a (latest a ((G.derived f).game.run A k w ω).log) ↔
    Between F a D b (Private.Window.Last.front a
      (Public.visible ((G.derived f).game.run A k w ω))) := by
  let B := Agreement.Observe.Windows.Only.player a A
  let v := Public.visible ((G.derived f).game.run B k w ω)
  have yes : Steps D F b a v.log ↔ Between F a D b v :=
    steps_iff (Learning.Replayed.derived G f B k w ω.1 ω.2)
      (Traffic.ordered G f B k w ω) (fun _ pre ↦ Agreement.stable_log_derived G k ω w B f pre)
  have eq : v = Private.Window.Last.front a (Public.visible ((G.derived f).game.run A k w ω)) :=
    Private.Window.Last.front_eq G f k ω w A a
  rw [eq] at yes
  exact yes

theorem until_iff (a : Nat) :
    Between F a D b (Private.Window.Last.front a
      (Public.visible ((G.derived f).game.run A k w ω))) ↔
    ∀ pre r, pre ++ [r] <+: ((G.derived f).game.run A k w ω).log →
      BeePred (Agreement.replay (pre ++ [r])) a (pre ++ [r]) → permit D F b a pre r = true := by
  rw [← last_iff]
  constructor
  · exact fun ok p r sub safe ↦ ok p r (latest_top sub safe)
  intro ok p r sub
  have pr := latest_pre a ((G.derived f).game.run A k w ω).log
  exact ok p r (sub.trans pr)
    ((Agreement.Observe.stable_between G f k ω w A sub pr).safe (latest_safe _ _))

end Log

section Strategy

open Rows.Counter.Local.Stamps (Cursor start Possible)
open Pack.Syntax (Response state)

variable {m q L W k n : Nat} {F : Feature m q W} {D : Online m q L}
    {P : Suite} {c : Cursor m L} {a : Request (User m)}
    {go : Strategy (User m) (Response (User m) P n)}
    {xs : List (Query (User m))} {r : Query (User m)} {b : Fin L}

theorem snoc_iff : Steps D F b k (xs ++ [r]) ↔
    Steps D F b k xs ∧ permit D F b k xs r = true := by
  constructor
  · exact fun ok ↦ ⟨ok.prefix (List.prefix_append ..),ok _ _ (List.prefix_refl _)⟩
  rintro ⟨old,yes⟩ p a sub
  by_cases short : (p ++ [a]).length ≤ xs.length
  · exact old _ _ (List.prefix_of_prefix_length_le sub (List.prefix_append ..) short)
  have eq := sub.eq_of_length_le (by simp at short ⊢; omega)
  obtain ⟨rfl,eq'⟩ := List.append_inj eq (by
    have h := congrArg List.length eq
    simpa using h)
  obtain rfl := (List.cons.inj eq').1
  exact yes

def advance (D : Online m q L) (F : Feature m q W) (k : Nat) (c : Cursor m L)
    (a : Request (User m)) : Cursor m L :=
  let answer := Check.Eval.step c.st a
  let query := a.record answer
  ⟨c.log ++ [query],c.pool.filter fun i ↦ permit D F i k c.log query,answer.state,
    (Check.Receipt.read c.st c.used 0 a).2⟩

def Exact (D : Online m q L) (F : Feature m q W) (k : Nat) (c : Cursor m L) : Prop :=
  ∀ i, i ∈ c.pool ↔ Steps D F i k c.log

theorem initial : Exact D F k (start m L) := by
  intro i
  simp [Rows.Counter.Local.Stamps.start,Steps]

theorem Exact.next (ok : Exact D F k c) : Exact D F k (advance D F k c a) := by
  intro i
  simp only [advance,Finset.mem_filter,ok i,snoc_iff]

def Follows (D : Online m q L) (F : Feature m q W) (k : Nat) (c : Cursor m L) :
    Strategy (User m) (Response (User m) P n) → Prop
  | .stop _ => True
  | .ask a go =>
    let next := advance D F k c a
    BeePred (Agreement.replay next.log) k next.log →
      next.pool.Nonempty ∧ ∀ y, Possible k c a y → Follows D F k next (go y)

theorem Follows.of_closed
    {Inv : Cursor m L → Strategy (User m) (Response (User m) P n) → Prop}
    (closed : ∀ c a next, Inv c (.ask a next) → Exact D F k c → c.pool.Nonempty →
      let u := advance D F k c a
      BeePred (Agreement.replay u.log) k u.log →
        u.pool.Nonempty ∧ ∀ y, Possible k c a y → Inv u (next y))
    (here : Inv c go) (valid : Exact D F k c) (live : c.pool.Nonempty) :
    Follows D F k c go := by
  induction go generalizing c with
  | stop => trivial
  | ask a next ih =>
    intro safe
    obtain ⟨one,rule⟩ := closed c a next here valid live safe
    exact ⟨one,fun y ok ↦ ih y (rule y ok) valid.next one⟩

variable {I : Public.Inputs (User m) P} {st : Public.State (User m) P}
    {j : Nat} {out : Public.Root (User m) P → Bits n} {use : ReadTree.Policy (Bits n)}

theorem prefix_eval (save : Transcript (User m) → Transcript (User m))
    (kept : ∀ t, (save t).log = xs ++ t.log) :
    xs <+: (((I.script k st j save go).fill out).eval use).log := by
  obtain ⟨_,_,_,_,_,eq⟩ := Check.Receipt.execute out use I k go st j save
  rw [eq,kept]
  exact List.prefix_append ..

theorem Follows.complete (ok : Follows D F k c go) (live : c.pool.Nonempty)
    (exactly : Exact D F k c) (pc : c.st = state st) (seen : c.used = st.2)
    (save : Transcript (User m) → Transcript (User m))
    (kept : ∀ t, (save t).log = c.log ++ t.log)
    (sub : c.log <+: xs) (valid : ∀ pre, pre <+: xs → BeePred (Agreement.replay pre) k pre)
    (result : xs <+: (((I.script k st j save go).fill out).eval use).log) :
    ∃ i, Steps D F i k xs := by
  induction go generalizing c st j save with
  | stop b =>
    obtain ⟨i,hi⟩ := live
    change xs <+: (save ⟨Public.graph st,[],b,false⟩).log at result
    simp only [kept,List.append_nil] at result
    exact ⟨i,((exactly i).mp hi).prefix result⟩
  | ask r next ih =>
    by_cases eq : c.log = xs
    · obtain ⟨i,hi⟩ := live
      rw [← eq]
      exact ⟨i,(exactly i).mp hi⟩
    rw [Public.Inputs.script] at result
    dsimp only at result
    rw [Check.Receipt.reading] at result
    let v := advance D F k c r
    let frame := I.plain k st r
    let answer := Check.Receipt.reply out use j r frame
    let rest := fun t : Transcript (User m) ↦ save (t.record r frame)
    have state' : v.st = state frame.state := by
      simp only [v,advance,pc,Check.Eval.step_eq,Pack.Syntax.next I k,frame]
    have used' : v.used = frame.state.2 := by
      simp only [v,advance,pc,seen]
      exact (Check.Receipt.agree out use I k st 0 r).1
    have keep : ∀ t, (rest t).log = v.log ++ t.log := by
      intro t
      simp only [rest,kept,v,advance,pc,Check.Eval.step_eq,Pack.Syntax.record I k,
        List.append_assoc]
      rfl
    have front : v.log <+: xs := by
      let tail := ((I.script k frame.state (j+r.cost) rest (next answer)).fill out).eval use
      have pre : v.log <+: tail.log := by

        exact prefix_eval rest keep
      exact List.prefix_of_prefix_length_le pre result (by
        have lt : c.log.length < xs.length :=
          lt_of_not_ge fun h ↦ eq (sub.eq_of_length_le h)
        simpa only [v,advance,List.length_append,List.length_singleton] using Nat.succ_le_of_lt lt)
    obtain ⟨nonempty,rule⟩ := ok (valid _ front)
    exact ih answer (rule answer ⟨I,st,j,out,use,pc,seen,rfl⟩) nonempty exactly.next
      state' used' rest keep front result

variable {A : Wide.Player P n m} {Ω : Type}

def Allowed (D : Online m q L) (F : Feature m q W) (k : Nat)
    (A : Wide.Player P n m) : Prop :=
  ∀ init, Follows D F k (start m L) (A (.inl (.ready init)))

theorem Allowed.last (G : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n)) (pos : 0 < L)
    (ok : Allowed D F k A) :
    ∃ b, Between F k D b
      (Private.Window.Last.front k (Public.visible ((G.derived f).game.run A k w ω))) := by
  let xs := latest k ((G.derived f).game.run A k w ω).log
  have sub : xs <+: ((G.derived f).game.run A k w ω).log := latest_pre _ _
  have valid : ∀ pre, pre <+: xs → BeePred (Agreement.replay pre) k pre :=
    fun _ h ↦ (Agreement.Observe.stable_between G f k ω w A h sub).safe (latest_safe _ _)
  have result : xs <+: (Public.visible ((G.derived f).game.run A k w ω)).log := sub
  rw [G.derived_tree] at result
  obtain ⟨b,all⟩ := (ok _).complete ⟨⟨0,pos⟩,Finset.mem_univ _⟩ initial rfl rfl id
    (fun _ ↦ rfl) List.nil_prefix valid result
  exact ⟨b,(last_iff G f k ω w A k).mp all⟩

end Strategy

section Family

open Private.Window
open Sampling (Setup)
open Private (Original Tagged rawPlayer flexPlayer count protocol)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    {σ : Nat → Type} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q} {A : Original P bits m σ r}
    {T : Tagged P bits m q σ r}

variable {L W : Nat → Nat} {H : Book m q L W}

theorem all_iff :
    H.All hh S f r X ↔
    ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
      ∃ b, ∀ pre a, pre ++ [a] <+: (Learning.Joint.run k (protocol S hh m q z)
        (f z) (X j.val z) ω false).log →
        BeePred (Agreement.replay (pre ++ [a])) k (pre ++ [a]) →
          permit (H.rows j.val z k) (H.field j.val z k) b k pre a = true := by
  unfold Book.All Book.Fits
  refine forall_congr' fun z ↦ forall_congr' fun k ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun ω ↦
      exists_congr fun b ↦ ?_
  exact until_iff (protocol S hh m q z) (f z) k ω (fun _ ↦ false)
    (X j.val z (Derived.tags ω.1)) k

def Policy (r : Nat → Nat) (H : Book m q L W)
    (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) tags,
    Allowed (H.rows j.val z k) (H.field j.val z k) k (X j.val z tags)

theorem Policy.all (ok : Policy r H X) : H.All hh S f r X :=
  fun z k hk le j ω ↦ Allowed.last (protocol S hh m q z) (f z) k
    (fun _ ↦ false) ω (H.positive z) (ok z k hk le j (Derived.tags ω.1))

def Raw (H : Book m q L W) (A : Original P bits m σ r) :=
  Policy r H (fun j z _ ↦ rawPlayer q A j z)

def Flex (H : Book m q L W) (T : Tagged P bits m q σ r) :=
  Policy r H (flexPlayer T)

theorem Raw.all (ok : Raw H A) : H.RawAll hh S r A := Policy.all ok
theorem Flex.all (ok : Flex H T) : H.FlexAll hh S r T := Policy.all ok

end Family

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints.Sieve
