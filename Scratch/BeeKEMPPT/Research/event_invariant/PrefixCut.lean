import Proofs.BeeKEM.Security.PhasePrivateWindowLastFront
import Proofs.BeeKEM.PPT.Frontier.ClientLast
import Proofs.BeeKEM.PPT.Frontier.MachineTime

set_option autoImplicit false

namespace BeeKEM.PrefixCut

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.PPT.Frontier.Fields
open Live Live.Wide Live.Wide.Select
open Live.Agreement Live.Agreement.Observe Live.Agreement.Observe.Windows
open Live.Phase.Private Live.Phase.Private.Window
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge
open List

section Conflicts

variable {U : Type} {g d : DAG} {ys qs : List (Query U)} {k : ℕ}

/-- On a real log, every old pair of a challenge and a compromise keeps all three tests. -/
theorem old_pair (h : StableLog g d ys qs) (safe : BeePred g k ys)
    {a x : U} {n c : ℕ} {s : View}
    (ask : Query.challenge a n c ∈ ys) (leak : Query.compromise x s ∈ ys)
    (o : ℕ) (top : o ∈ ctou d qs s) :
    FSU d k qs c x o ∨ PCS d qs c x o ∨ CFS d k qs c x o := by
  rw [← h.latest_set leak] at top
  have old := h.leak _ _ leak (ctou_seen top).1
  rw [← h.fsu old, ← h.pcs ask, ← h.cfs ask old]
  exact safe a n c ask x s leak o top

def conflict (d : DAG) (k : ℕ) (qs : List (Query U)) (c : ℕ) (x : U) (s : View) :=
  ∃ o ∈ ctou d qs s, ¬ (FSU d k qs c x o ∨ PCS d qs c x o ∨ CFS d k qs c x o)

/-- The incoming log entry is one side of the first failing comparison. -/
def incoming (d : DAG) (k : ℕ) (ys : List (Query U)) (r : Query U) :=
  ∃ (a : U) (n c : ℕ) (x : U) (s : View),
    ((r = .challenge a n c ∧ Query.compromise x s ∈ ys) ∨
     (r = .compromise x s ∧ Query.challenge a n c ∈ ys)) ∧
    conflict d k (ys ++ [r]) c x s

theorem first_failure {r : Query U} (h : StableLog g d ys (ys ++ [r]))
    (safe : BeePred g k ys) :
    ¬ BeePred d k (ys ++ [r]) ↔ incoming d k ys r := by
  constructor
  · intro bad
    by_contra no
    apply bad
    intro a n c ask x s leak o top
    by_contra none
    have clash : conflict d k (ys ++ [r]) c x s := ⟨o,top,none⟩
    simp only [List.mem_append, List.mem_singleton] at ask leak
    rcases ask with pre | eq <;> rcases leak with old | same
    · exact none (old_pair h safe pre old o top)
    · exact no ⟨a,n,c,x,s,.inr ⟨same.symm,pre⟩,clash⟩
    · exact no ⟨a,n,c,x,s,.inl ⟨eq.symm,old⟩,clash⟩
    · cases eq.trans same.symm
  · rintro ⟨a,n,c,x,s,src,o,top,none⟩ ok
    rcases src with ⟨rfl, prior⟩ | ⟨rfl, prior⟩
    · exact none (ok a n c (by simp) x s (List.mem_append_left _ prior) o top)
    · exact none (ok a n c (List.mem_append_left _ prior) x s (by simp) o top)

/-- A first failure must introduce an operation number or a (person, maximal update)
    pair absent from all earlier opposite comparisons. Different challenge counters for
    one operation number do not create a second condition. -/
theorem new_witness {r : Query U} (h : StableLog g d ys (ys ++ [r]))
    (safe : BeePred g k ys) (bad : ¬ BeePred d k (ys ++ [r])) :
    ∃ (a : U) (n c : ℕ) (x : U) (s : View) (o : ℕ),
      o ∈ ctou d (ys ++ [r]) s ∧
      ¬ (FSU d k (ys ++ [r]) c x o ∨ PCS d (ys ++ [r]) c x o ∨
         CFS d k (ys ++ [r]) c x o) ∧
      ((r = .challenge a n c ∧ Query.compromise x s ∈ ys ∧
        ∀ b j, Query.challenge b j c ∉ ys) ∨
       (r = .compromise x s ∧ Query.challenge a n c ∈ ys ∧
        ∀ v, Query.compromise x v ∈ ys → o ∉ ctou g ys v)) := by
  obtain ⟨a,n,c,x,s,src,o,top,failed⟩ := (first_failure h safe).mp bad
  refine ⟨a,n,c,x,s,o,top,failed,?_⟩
  rcases src with ⟨req,leak⟩ | ⟨req,ask⟩
  · exact .inl ⟨req,leak,fun _ _ prior ↦ failed (old_pair h safe prior leak o top)⟩
  · exact .inr ⟨req,ask,fun _ leak prior ↦
      failed (old_pair h safe ask leak o (by rwa [← h.latest_set leak]))⟩

theorem zero_concurrent {i : ℕ} (h : StableLog g d ys qs) (old : i ∈ generated ys) :
    Concurrent d 0 i :=
  ⟨(h.positive _ old).ne,
    fun hz ↦ (Nat.lt_irrefl 0) (h.positive _ (h.closed i old hz)),
    fun hz ↦ Nat.not_lt_zero _ (d.ranked hz)⟩

/-- Index zero has no predecessors and is not a generated operation. A logged
    challenge at this index still imposes the CFS chain condition on every comparison. -/
theorem challenge_zero {x : U} {o : ℕ} (h : StableLog g d ys qs) (old : o ∈ generated ys) :
    (FSU d k qs 0 x o ∨ PCS d qs 0 x o ∨ CFS d k qs 0 x o) ↔
      ∃ (pos : 0 < k) (f : Fin k → ℕ), UpdateChain d qs x f ∧
        f ⟨k-1,by omega⟩ ∈ d.atEvent o := by
  have sep := zero_concurrent h old
  constructor
  · rintro (fsu | pcs | ⟨pos,f,chain,last,_⟩)
    · exact (sep.2.1 fsu.before).elim
    · exact (sep.2.2 pcs.before).elim
    · exact ⟨pos,f,chain,last⟩
  rintro ⟨pos,f,chain,last⟩
  have first := h.old_chain pos (h.at_event old last) (.inr chain) ⟨0,pos⟩
  exact .inr (.inr ⟨pos,f,chain,last,zero_concurrent h first,sep⟩)

end Conflicts

section Frames

variable {U Ω X : Type} {P : Suite} {n : ℕ} [DecidableEq U]
    (G : Agreement.Machine U Ω P n) (k : ℕ) (ω : Coins Ω (Bits n)) (w : ℕ → Bool)
    (F : Live.Monitor.Policy U (Agreement.Response U P n) X) (b : Bool)

/-- The retained request, the complete answer and the before-state are identical. -/
theorem frames_guard (j : ℕ) (s : Agreement.Backend U Ω P) (v : X)
    (a : Strategy U (Agreement.Response U P n)) :
    frames G k ω w j s (F.guard b v a) <+: frames G k ω w j s a := by
  induction a generalizing j s v with
  | stop => exact List.prefix_refl _
  | ask r next ih =>
    rw [Live.Monitor.Policy.guard]
    split
    · rw [frames,frames]
      exact List.cons_prefix_cons.mpr ⟨rfl,ih _ _ _ _⟩
    · exact List.nil_prefix

theorem journal_guard (A : Game.Player U (Agreement.Response U P n)) :
    journal G k ω w (F.apply b A) <+: journal G k ω w A :=
  frames_guard G k ω w F b 0 _ _ _

theorem journal_equal (A : Game.Player U (Agreement.Response U P n))
    (same : (G.run (F.apply b A) k w ω).log = (G.run A k w ω).log) :
    journal G k ω w (F.apply b A) = journal G k ω w A := by
  have len := congrArg List.length same
  rw [← journal_log, ← journal_log, List.length_map, List.length_map] at len
  exact (journal_guard G k ω w F b A).eq_of_length_le len.ge

end Frames

section Views

variable {U Ω X V : Type} {P : Suite} {n : ℕ} [DecidableEq U]

/-- The monitor can only stop early. In particular it never shifts a retained challenge. -/
theorem script_prefix (I : Public.Inputs U P) (out : Public.Root U P → Bits n)
    (F : Live.Monitor.Policy U (Archive.Response U P n) X) (b : Bool) (k : ℕ)
    (x : X) (s : Public.State U P) (j : ℕ) (save : Transcript U → V)
    (a : Strategy U (Archive.Response U P n)) :
    Screen.Prefix ((I.script k s j save a).fill out)
      ((I.script k s j save (F.guard b x a)).fill out) := by
  induction a generalizing x s j save with
  | stop => exact .stop _ _
  | ask r next ih =>
    rw [Live.Monitor.Policy.guard]
    split
    · rw [Public.Inputs.script, Public.Inputs.script]
      dsimp only
      apply Screen.reading
      intro y
      exact ih y _ _ _ _
    · exact .stop _ _

variable (D : Data U Ω P n) (f : Transform Ω n) (k : ℕ)
    (A : Game.Player U (Archive.Response U P n)) (x : Ω) (p : ReadTree.Policy (Bits n))

/-- For every fixed answer policy, both complete views are realized by one and the same
    ordinary challenge tape. This is a pointwise statement, without a distributional claim. -/
theorem shared_tape (F : Live.Monitor.Policy U (Archive.Response U P n) X) (b : Bool) :
    ∃ y, Screen.view D f k A x p =
        Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x,y)) ∧
      Screen.view D f k (F.apply b A) x p =
        Public.visible ((D.derived f).game.run (F.apply b A) k (fun _ ↦ false) (x,y)) := by
  let I := D.publicInputs x
  let v := fun r ↦ f x r.op (D.rootOutput x r)
  have pre : Screen.Prefix ((I.tree A k).fill v) ((I.tree (F.apply b A) k).fill v) :=
    script_prefix I v F b k (F.boot (.inl (.ready I.initial))).value (none, ∅) 0 id
      (A (.inl (.ready I.initial)))
  obtain ⟨y, left, right⟩ := pre.realize p (I.tree_fresh v k A) (I.tree_fresh v k (F.apply b A))
  refine ⟨y,?_⟩
  rw [D.derived_tree,D.derived_tree]
  exact ⟨left,right⟩

theorem view_stable {small front : List (Query U)} (pre : small <+: front)
    (sub : front <+: (Screen.view D f k A x p).log) :
    StableLog (Agreement.replay small) (Agreement.replay front) small front := by
  obtain ⟨y,eq,_⟩ := Screen.simulate (fun _ ↦ true) D f k A x p
  rw [eq] at sub
  exact stable_between D f k (x,y) (fun _ ↦ false) A pre sub

theorem view_safe (front : List (Query U)) (pre : front <+: (Screen.view D f k A x p).log)
    (d : ℕ) (safe : BeePred (Screen.view D f k A x p).dag d (Screen.view D f k A x p).log) :
    BeePred (Agreement.replay front) d front := by
  obtain ⟨y,eq,_⟩ := Screen.simulate (fun _ ↦ true) D f k A x p
  rw [eq] at pre safe
  exact (stable_log_derived D k (x,y) (fun _ ↦ false) A f pre).safe safe

theorem view_failure {ys : List (Query U)} {r : Query U} (d : ℕ)
    (sub : (ys ++ [r]) <+: (Screen.view D f k A x p).log)
    (safe : BeePred (Agreement.replay ys) d ys) :
    ¬ BeePred (Agreement.replay (ys ++ [r])) d (ys ++ [r]) ↔
      incoming (Agreement.replay (ys ++ [r])) d ys r :=
  first_failure (view_stable D f k A x p (List.prefix_append ys [r]) sub) safe

end Views

section Stopping

variable {m n q : ℕ} {P : Suite} {Ω : Type}

/-- The first argument is the original public transcript. -/
structure Stopped (k : ℕ) (t v : Transcript (User m)) : Prop where
  kept : ∀ ys, ys <+: v.log ↔ ys <+: t.log ∧ BeePred (Agreement.replay ys) k ys
  graph : v.dag = Agreement.replay v.log
  unchanged : BeePred t.dag k t.log → v = t
  accepts : Game.Accept k true v ↔ Game.Accept k true t

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (k : ℕ) (A : Wide.Player P n m)
    (x : Ω) (p : ReadTree.Policy (Bits n))

theorem view_stopped (lim : Game.QueryBound A (q+1)) :
    Stopped k (Screen.view D f k A x p)
      (Screen.view D f k (Only.player (Phase.cap (q+1) k) A) x p) := by
  let d := Phase.cap (q+1) k
  obtain ⟨y,orig,cut⟩ := shared_tape D f k A x p (Only.policy m d) false
  change Screen.view D f k (Only.player d A) x p =
    Public.visible ((D.derived f).game.run (Only.player d A) k (fun _ ↦ false) (x,y)) at cut
  change Stopped k _ (Screen.view D f k (Only.player d A) x p)
  rw [orig,cut]
  have cap := Only.capped D f k (x,y) (fun _ ↦ false) A lim
  have len := lim.length (D.derived f).game k (fun _ ↦ false) (x,y)
  refine ⟨?_,cap.2.1,?_,cap.2.2⟩
  · intro ys
    refine (Only.kept D f k (x,y) (fun _ ↦ false) A d ys).trans ?_
    exact and_congr_right fun sub ↦ (Phase.pred_cap _ k (sub.length_le.trans len)).symm
  · intro ok
    exact congrArg Public.visible ((Only.unchanged D f k (x,y) (fun _ ↦ false) A d).mpr
      ((Phase.pred_cap _ k len).mp ok))

variable {k} {t v : Transcript (User m)}

theorem Stopped.safe (h : Stopped k t v) : BeePred v.dag k v.log := by
  rw [h.graph]
  exact ((h.kept v.log).mp (List.prefix_refl _)).2

theorem Stopped.latest (h : Stopped k t v) : v.log = Windows.latest k t.log := by
  obtain ⟨pre,ok⟩ := (h.kept v.log).mp (List.prefix_refl _)
  exact (latest_top pre ok).eq_of_length_le
    ((h.kept _).mpr ⟨latest_pre _ _,latest_safe _ _⟩).length_le

theorem Stopped.score (h : Stopped k t v) (i : ℕ) {Y : Type} [Zero Y]
    (F : Transcript (User m) → Y) :
    (if Screen.judge k i v then F v else 0) = (if Screen.judge k i t then F t else 0) := by
  by_cases ok : BeePred t.dag k t.log
  · rw [h.unchanged ok]
  have zero_t : Screen.judge k i t ≠ true := fun a ↦ ok ((Screen.judge_iff _ _ _).mp a).1.1
  have zero_v : Screen.judge k i v ≠ true :=
    fun a ↦ ok (h.accepts.mp ((Screen.judge_iff _ _ _).mp a).1).1
  rw [ite_eq_right zero_t,ite_eq_right zero_v]

theorem Stopped.boundary (h : Stopped k t v) {ys : List (Query (User m))} {r : Query (User m)}
    (sub : (ys ++ [r]) <+: t.log) :
    v.log = ys ↔ BeePred (Agreement.replay ys) k ys ∧
      ¬ BeePred (Agreement.replay (ys ++ [r])) k (ys ++ [r]) := by
  constructor
  · rintro rfl
    refine ⟨((h.kept _).mp (prefix_refl _)).2,fun safe ↦ ?_⟩
    have excess := ((h.kept _).mpr ⟨sub,safe⟩).length_le
    simp at excess
  · rintro ⟨safe,fail⟩
    have retained := (h.kept _).mpr ⟨(prefix_append ys [r]).trans sub,safe⟩
    have pre := ((h.kept _).mp (prefix_refl _)).1
    apply Eq.symm
    apply retained.eq_of_length_le
    by_contra! more
    have bound : (ys ++ [r]).length ≤ v.log.length := by
      rw [List.length_append, List.length_singleton]
      exact Nat.succ_le_of_lt more
    have next : ys ++ [r] <+: v.log := prefix_of_prefix_length_le sub pre bound
    exact fail ((h.kept _).mp next).2

theorem view_boundary (lim : Game.QueryBound A (q+1))
    {ys : List (Query (User m))} {r : Query (User m)}
    (sub : (ys ++ [r]) <+: (Screen.view D f k A x p).log) :
    (Screen.view D f k (Only.player (Phase.cap (q+1) k) A) x p).log = ys ↔
      BeePred (Agreement.replay ys) k ys ∧ incoming (Agreement.replay (ys ++ [r])) k ys r :=
  ((view_stopped D f k A x p lim).boundary sub).trans
    (and_congr_right fun safe ↦ view_failure D f k A x p k sub safe)

/-- On the actual run the entire journal, including replies, is preserved whenever
    the original log passes. This statement is for each fixed bit schedule. -/
theorem kept_journal (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : ℕ) (ω : Coins Ω (Bits n)) (w : ℕ → Bool) (A : Wide.Player P n m)
    (lim : Game.QueryBound A (q+1))
    (safe : BeePred ((D.derived f).game.run A k w ω).dag k
      ((D.derived f).game.run A k w ω).log) :
    journal (D.derived f).game k ω w (Only.player (Phase.cap (q+1) k) A) =
    journal (D.derived f).game k ω w A := by
  let d := Phase.cap (q+1) k
  have same := (Only.unchanged D f k ω w A d).mpr
    ((Phase.pred_cap _ k (lim.length _ _ _ _)).mp safe)
  exact journal_equal _ _ _ _ (Only.policy m d) false A (congrArg Transcript.log same)

theorem journal_score (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : ℕ) (ω : Coins Ω (Bits n)) (w : ℕ → Bool) (A : Wide.Player P n m)
    (lim : Game.QueryBound A (q+1)) (i : ℕ) {Y : Type} [Zero Y]
    (F : List (Agreement.Frame (User m) Ω P n) → Y) :
    let G := (D.derived f).game
    let B := Only.player (Phase.cap (q+1) k) A
    (if Screen.judge k i (G.run B k w ω) then F (journal G k ω w B) else 0) =
    (if Screen.judge k i (G.run A k w ω) then F (journal G k ω w A) else 0) := by
  intro G B
  by_cases ok : BeePred (G.run A k w ω).dag k (G.run A k w ω).log
  · have same : G.run B k w ω = G.run A k w ω :=
      (Only.unchanged D f k ω w A (Phase.cap (q+1) k)).mpr
        ((Phase.pred_cap _ k (lim.length _ _ _ _)).mp ok)
    have eq : journal G k ω w B = journal G k ω w A := kept_journal D f k ω w A lim ok
    rw [eq,same]
  have zero_A : Screen.judge k i (G.run A k w ω) ≠ true :=
    fun a ↦ ok ((Screen.judge_iff _ _ _).mp a).1.1
  have zero_B : Screen.judge k i (G.run B k w ω) ≠ true :=
    fun a ↦ ok ((Only.capped D f k ω w A lim).2.2.mp ((Screen.judge_iff _ _ _).mp a).1).1
  rw [ite_eq_right zero_A,ite_eq_right zero_B]

end Stopping

section Original

variable {P : ℕ → Suite} {bits m q h r : ℕ → ℕ} {σ : ℕ → Type}
    (S : Setup P bits) (hh : ∀ z, 0 < h z) (T : Tagged P bits m q σ r)

open Oracle.RandomBits (clipped)

/-- The j-th original private tape, the actual public labels and an arbitrary answer policy. -/
def trial (z k j : ℕ) (x : Wide.Draw (P z) (m z) (q z) (h z))
    (p : ReadTree.Policy (Bits (bits z))) : Transcript (User (m z)) :=
  Screen.view (protocol S hh m q z) (Derived.transform (S.enc z) (S.decode z)) k
    (flexPlayer T j z (Derived.tags x)) x p

theorem flex_stopped (z k j : ℕ) (x : Wide.Draw (P z) (m z) (q z) (h z))
    (p : ReadTree.Policy (Bits (bits z))) :
    Stopped k (trial S hh T z k j x p)
      (trial S hh (Last.tagOnly T (clipped q z k)) z k j x p) := by
  unfold trial
  rw [Last.fixed_flex]
  exact view_stopped _ _ _ _ _ _ (Meter.Actor.tagged_limit (Phase.Private.fix T j) z _)

theorem flex_prefix (z k j : ℕ) (x : Wide.Draw (P z) (m z) (q z) (h z))
    (p : ReadTree.Policy (Bits (bits z))) :
    let t := trial S hh T z k j x p
    ∀ front, front <+: t.log → BeePred t.dag k t.log → BeePred (Agreement.replay front) k front :=
  fun _ sub ok ↦ view_safe (protocol S hh m q z) (Derived.transform (S.enc z) (S.decode z)) k
    (flexPlayer T j z (Derived.tags x)) x p _ sub k ok

def payment {M : ℕ} (k i : ℕ) (F : Transcript (User M) → ℝ) (v : Transcript (User M)) :=
  if Screen.judge k i v then F v else 0

/-- Exact signed equality before averaging, including any terminal transcript observable.
    The two sides of the subtraction may use different observables. -/
theorem flex_signed (z k j : ℕ) (x : Wide.Draw (P z) (m z) (q z) (h z))
    (i : Wide.Slot (q z)) (tape : ℕ → Bits (bits z))
    (F : Bool → Transcript (User (m z)) → ℝ) :
    let p := ReadTree.cut i.val tape
    let u := ReadTree.cut (i.val+1) tape
    let left := trial S hh (Last.tagOnly T (clipped q z k)) z k j x
    let right := trial S hh T z k j x
    payment k i.val (F true) (left p) - payment k i.val (F false) (left u) =
      payment k i.val (F true) (right p) - payment k i.val (F false) (right u) := by
  intro p u left right
  exact congrArg₂ (· - ·) ((flex_stopped S hh T z k j x p).score i.val (F true))
    ((flex_stopped S hh T z k j x u).score i.val (F false))

/-- The same conclusion for an original encoded machine. The window is only available
    to the external controller, as expressed by FlexControl. -/
theorem machine {W : Wire P} (inputs : Inputs S W m q r) (a : Fields.Machine.Program) :
    let A := Fields.Machine.tagged a (channel S W m) W q r
    FlexControl (channel S W m) W (Last.tagOnly A) ∧
    ∀ z k j x p, Stopped k (trial S hh A z k j x p)
      (trial S hh (Last.tagOnly A (clipped q z k)) z k j x p) := by
  intro A
  have ready : FlexClient (channel S W m) W A :=
    Fields.Machine.tagged_client inputs.size.members (fun _ ↦ rfl) a W q r
  exact ⟨ready.last inputs,flex_stopped S hh A⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

/-- The unnormalized signed quantity itself is unchanged for every window.
    The proof compares each private tape and each sign before any averaging. -/
theorem total_signed (z k : ℕ) :
    totalFlex hh S (Last.tagOnly T (clipped q z k)) z k = totalFlex hh S T z k := by
  unfold totalFlex Phase.Randomize.avg
  apply congrArg Lottery.Retry.mean
  funext j
  unfold Residual.flexTotal
  apply congrArg Batch.Path.diff
  funext b
  unfold Derived.rate
  apply congrArg _
  apply Set.ext
  intro x
  simp only [Data.derivedEvent, Set.mem_ofPred_eq, Last.fixed_flex]
  exact (Only.capped (protocol S hh m q z) (Derived.transform (S.enc z) (S.decode z)) k x
    (fun _ ↦ b) (flexPlayer T j.val z (Derived.tags x.1))
    (Meter.Actor.tagged_limit (Phase.Private.fix T j.val) z _)).2.2

theorem machine_signed {W : Wire P} (inputs : Inputs S W m q r) (a : Fields.Machine.Program) :
    let A := Fields.Machine.tagged a (channel S W m) W q r
    FlexControl (channel S W m) W (Last.tagOnly A) ∧
    ∀ z k, totalFlex hh S (Last.tagOnly A (clipped q z k)) z k = totalFlex hh S A z k :=
  ⟨(machine S hh inputs a).1,total_signed S hh _⟩

end Original

end BeeKEM.PrefixCut

#print axioms BeeKEM.PrefixCut.old_pair
#print axioms BeeKEM.PrefixCut.first_failure
#print axioms BeeKEM.PrefixCut.new_witness
#print axioms BeeKEM.PrefixCut.zero_concurrent
#print axioms BeeKEM.PrefixCut.challenge_zero
#print axioms BeeKEM.PrefixCut.frames_guard
#print axioms BeeKEM.PrefixCut.journal_guard
#print axioms BeeKEM.PrefixCut.journal_equal
#print axioms BeeKEM.PrefixCut.script_prefix
#print axioms BeeKEM.PrefixCut.shared_tape
#print axioms BeeKEM.PrefixCut.view_stable
#print axioms BeeKEM.PrefixCut.view_safe
#print axioms BeeKEM.PrefixCut.view_failure
#print axioms BeeKEM.PrefixCut.view_stopped
#print axioms BeeKEM.PrefixCut.Stopped.safe
#print axioms BeeKEM.PrefixCut.Stopped.latest
#print axioms BeeKEM.PrefixCut.Stopped.score
#print axioms BeeKEM.PrefixCut.Stopped.boundary
#print axioms BeeKEM.PrefixCut.view_boundary
#print axioms BeeKEM.PrefixCut.kept_journal
#print axioms BeeKEM.PrefixCut.journal_score
#print axioms BeeKEM.PrefixCut.flex_stopped
#print axioms BeeKEM.PrefixCut.flex_prefix
#print axioms BeeKEM.PrefixCut.flex_signed
#print axioms BeeKEM.PrefixCut.machine
#print axioms BeeKEM.PrefixCut.total_signed
#print axioms BeeKEM.PrefixCut.machine_signed
