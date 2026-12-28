module

public import Proofs.BeeKEM.PPT.Scalar.Locate
public import Proofs.BeeKEM.Security.ScreenScore
public import Proofs.BeeKEM.Security.ScreenFlow
public import Proofs.BeeKEM.Security.ScreenMatch
public import Proofs.BeeKEM.Security.LiveTaggedRead
public import Proofs.BeeKEM.Security.GeneralRosterReturned
public import Proofs.BeeKEM.Security.SelectLevelsRecentWallet
public import Proofs.BeeKEM.PPT.Scalar.Observation
public import Proofs.BeeKEM.PPT.Scalar.Calibration
public import Proofs.BeeKEM.Security.VaryProtocol

@[expose] public section

set_option synthInstance.maxSize 1024

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

def received (x : User m) (t : Tree (User m) (P z)) (ok : t.depth ≤ h) :=
  let r := pool S z a
  rebuild r (pubs (line S z u)) (pair S z u.1).1
    (boxes S z i a u (picks i r x t hh ok)) t.depth (batch i r x t ok)

abbrev client := A (tags S z i w (label S z a))
abbrev intended := pre S z hh A k i w (label S z a) (pool S z a)

theorem same_patch (x : User m) (t : Tree (User m) (P z)) (ok : t.depth ≤ h)
    (p : Public.Root (User m) (P z)) (good : Available i (pool S z a) p)
    (tagged : p.op = i.val + 1 → matchesPre (some (x,t)) p = true) :
    (source S z hh i w a t.depth u).patch p.author p.op p.tree =
    (lastBoard S z hh i w a t.depth u (received S z hh i a u x t ok)).patch p.author p.op p.tree := by
  by_cases atRow : Repeated.slot q p.op = i
  · have op : p.op = i.val+1 := by
      have eq := Repeated.slot_val good.2.1
      rw [atRow] at eq
      have pos := good.1
      omega
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((matchesPre_iff _ _).mp (tagged op)))
    have adm := admitted S z hh i a p.author p.tree (good.2.2.2.2 atRow) ok
    simp only [source, inputs, board, Data.publicInputs, generate, lastBoard, boardAt, atRow,
      ↓reduceIte, Option.getD_some]
    exact actual_patch S z hh i w a p.tree.depth u p.author p.tree _ _ ok good.2.2.1 rfl adm
  · symm
    refine local_patch S z hh i w a t.depth u p.author p.op p.tree atRow _ _ ?_
    rw [overlay_eq]
    exact fun _ _ ↦ rfl

def gate (I : Public.Inputs (User m) (P z)) (y : Bits (bits z)) :=
  I.guarded k i.val (Position.extend w.2 (S.pad z)) (S.pad z) y
    (fun p _ ↦ reply S z i w (pool S z a) p) (fun _ ↦ true)
    (access (pool S z a)) (client S z A i w a)

theorem same_gate (queries : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h) (x : User m) (t : Tree (User m) (P z))
    (ok : t.depth ≤ h) (selected : intended S z hh A k i w a = some (x,t))
    (y : Bits (bits z)) :
    gate S z A k i w a (source S z hh i w a t.depth u) y =
    gate S z A k i w a
      (lastBoard S z hh i w a t.depth u (received S z hh i a u x t ok)) y := by
  let msg := received S z hh i a u x t ok
  let B := client S z A i w a
  have support := reachable S z hh k i w a t.depth u B (queries _) room
  have mask := reply_mask S z i w (pool S z a)
  have exactPre : start (firstBoard S z hh i w a) B k i (Position.extend w.2 (S.pad z))
      (S.pad z) (reply S z i w (pool S z a)) = some (x,t) := selected
  unfold gate
  rw [guarded_match (first_before S z hh k i w a t.depth u) rfl mask,
    guarded_match (last_before S z hh k i w a t.depth u msg) rfl mask]
  dsimp only [B] at exactPre
  rw [exactPre]
  refine support.guarded_eq (J := lastBoard S z hh i w a t.depth u msg)
    (i := i.val) (pick := matchesPre (some (x,t))) (give := access (pool S z a)) rfl (same_patch S z hh i w a u x t ok) ?_
    (fun _ _ _ ↦ rfl) _ _ _
  intro x ps valid
  exact (local_held S z hh i w a t.depth u x ps _ _
    (fun p mem ↦ of_decide_eq_true (valid p mem))).symm

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide

variable {P : Suite} {m b : ℕ}
    (i : ℕ) (t : ℕ → Bits b) (out : Public.Root (User m) P → Bits b)

def keepsProbe (a g : Public.Program (User m) P b (Transcript (User m))) : Prop :=
  (((g.fill out).eval (ReadTree.cut (i+1) t)).guess = true) →
    ((a.fill out).probe i t).isSome = true → ((g.fill out).probe i t).isSome = true

theorem keeps_reading (r : Request (User m)) (j : ℕ) (f : Public.Frame (User m) P)
    (a g : Archive.Response (User m) P b → Public.Program (User m) P b (Transcript (User m)))
    (keep : ∀ v, keepsProbe i t out (a v) (g v)) :
    keepsProbe i t out (Public.reading r j f a) (Public.reading r j f g) := by
  cases eq : f.reply with
  | inl y => simpa only [Public.reading, eq] using keep (.inl y)
  | inr v =>
    cases v with
    | none => simpa only [Public.reading, eq] using keep (.inr none)
    | some p =>
      unfold keepsProbe
      simp only [Public.reading, eq]
      by_cases atTarget : p.op - 1 = i
      · cases r <;> simp [Public.Program.fill, ReadTree.probe, atTarget]
      · have shift := ReadTree.cut_next i t _ atTarget j (out p)
        cases r <;> simp only [Public.Program.fill, ReadTree.eval, ReadTree.probe,
          atTarget, ↓reduceIte, ← shift] <;> exact keep _

theorem keeps_script (I : Public.Inputs (User m) P) (k : ℕ) (known : P.PK → Bool)
    (s : Public.State (User m) P) (j : ℕ) (save : Transcript (User m) → Transcript (User m))
    (preserve : ∀ tr, (save tr).guess = tr.guess) (a : Strategy (User m) (Archive.Response (User m) P b)) :
    keepsProbe i t out (I.script k s j save a) (I.script k s j save (Screen.guard known a)) := by
  induction a generalizing s j save with
  | stop => exact fun _ ↦ id
  | ask r next ih =>
    rw [Screen.guard, Public.Inputs.script, Public.Inputs.script]
    dsimp only
    apply keeps_reading
    intro y
    split
    · exact ih y _ _ _ fun x ↦ preserve (x.record r _)
    · simp [keepsProbe, Public.Inputs.script, Public.Program.fill, ReadTree.eval,
        preserve, Transcript.record]

variable (I : Public.Inputs (User m) P) (k : ℕ) (known : P.PK → Bool)
    (pad y : Bits b)

theorem pass_move (ls : Screen.Lists I) (s : Public.State (User m) P)
    (r : Request (User m)) (passed : Bool) {ans : Bool × Archive.Response (User m) P b}
    (mv : Public.move i t pad y out passed r (I.plain k s r) = some ans) :
    Screen.pass known r ans.2 = I.checkHeld k (fun _ ↦ known) s.1 r := by
  cases r with
  | compromise x =>
    change some (passed, Sum.inl (Reply.snapshot (I.snapshot s.1 k x))) = some ans at mv
    cases Option.some.inj mv
    rw [Bool.eq_iff_iff]
    simpa only [Public.Inputs.checkHeld, Public.Inputs.release, List.all_cons, List.all_nil,
      Bool.and_true, List.all_eq_true] using (Screen.snapshot_pass (n := b) (k := k) known ls s.1 x)
  | _ => rfl

theorem screen_execute (ls : Screen.Lists I) (s : Public.State (User m) P)
    (passed : Bool) (a : Strategy (User m) (Archive.Response (User m) P b))
    {tr : Transcript (User m)}
    (run : I.execute k i t pad y out passed s (Screen.guard known a) = some tr)
    (yes : tr.guess = true) :
    I.guardRun k i t pad y out (fun _ ↦ true) (fun _ ↦ known) passed s a = some tr := by
  induction a generalizing s passed tr with
  | stop => exact run
  | ask r _ ih =>
    rw [Screen.guard, Public.Inputs.execute] at run
    have ok : Public.permits i (fun _ ↦ true) s.1 r = true := by
      cases s.1 <;> cases r <;> simp [Public.permits]
    dsimp only at run
    cases mv : Public.move i t pad y out passed r (I.plain k s r) with
    | none => simp [mv] at run
    | some ans =>
      have eq := pass_move i t out I k known pad y ls s r passed mv
      simp only [mv, Option.bind_some, Option.map_eq_some_iff] at run
      obtain ⟨z, tail, rfl⟩ := run
      change z.guess = true at yes
      split at tail
      · rename_i pass
        rw [Public.Inputs.guardRun, ok, ← eq, pass]
        dsimp only [Bool.true_and, ↓reduceIte]
        rw [mv, Option.bind_some, ih ans.2 _ _ tail yes]
        rfl
      · cases h : ans.1 <;> simp [Public.Inputs.execute, h] at tail
        subst z
        contradiction

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide

variable {P : Suite} {m q b : ℕ}
    (I : Public.Inputs (User m) P) (A : Wide.Player P b m)
    (k : ℕ) (i : Wide.Slot q) (t : ℕ → Bits b) (pad y : Bits b)
    (out other : Public.Root (User m) P → Bits b)

theorem select_cut (queries : Game.QueryBound A (q+1))
    (away : ∀ p, Repeated.slot q p.op ≠ i → other p = out p) :
    Wide.judge k (I.select k i.val t pad y (fun p _ ↦ other p) A) = true ↔
    let d := (I.tree A k).fill out
    let u := Function.update t i.val y
    (d.probe i.val u).isSome = true ∧
      Screen.Accept k i.val (d.eval (ReadTree.cut (i.val+1) u)) := by
  have eq : (I.tree A k).fill (Public.omitRoot i.val pad other) =
      (I.tree A k).fill (Public.omitRoot i.val pad out) := by
    refine Wide.fill_eq (I.tree_all k queries) fun p hp ↦ ?_
    unfold Public.omitRoot
    split
    · rfl
    · rename_i ne
      exact away p (fun same ↦ ne ((Repeated.slot_val hp).symm.trans (congrArg Fin.val same)))
  rw [Wide.judge_iff, I.select_eq k i.val _ pad _ other, eq, Public.Program.fill_mask,
    (I.tree_once A k out).mask_continuation, ReadTree.continuation]
  let u := Function.update t i.val y
  have same : ((I.tree A k).fill out).probe i.val t =
      ((I.tree A k).fill out).probe i.val u :=
    ReadTree.probe_prefix _ (fun j hj ↦ (Function.update_of_ne hj.ne _ _).symm)
  rw [same]
  have spec := (I.tree_once A k out).probe_spec i.val u
  change _ ↔ (((I.tree A k).fill out).probe i.val u).isSome = true ∧ Screen.Accept k i.val (((I.tree A k).fill out).eval (ReadTree.cut (i.val+1) u))
  cases hit : ((I.tree A k).fill out).probe i.val u with
  | none => simp
  | some pair =>
    obtain ⟨v, f⟩ := pair
    obtain ⟨x,c,seen⟩ := I.tree_probe k A out _ hit
    rw [hit] at spec
    have ev : ((I.tree A k).fill out).eval (ReadTree.cut (i.val+1) u) = f y :=
      spec.2.trans (congrArg f (Function.update_self _ _ _))
    have mark : Screen.Marked i.val (f y) := ⟨⟨x,c,(seen y).1⟩, ⟨x,(seen y).2⟩⟩
    simp [Screen.Accept, ev, mark]

theorem guarded_cut (queries : Game.QueryBound A (q+1))
    (away : ∀ p, Repeated.slot q p.op ≠ i → other p = out p)
    (ls : Screen.Lists I) (known : P.PK → Bool)
    (retain : ∀ pol, Screen.Accept k i.val (((I.tree A k).fill out).eval pol) →
      Screen.Accept k i.val (((I.tree (Screen.player known A) k).fill out).eval pol)) :
    Wide.judge k (I.select k i.val t pad y (fun p _ ↦ other p) A) =
    Wide.judge k (I.guarded k i.val t pad y (fun p _ ↦ other p) (fun _ ↦ true)
      (fun _ ↦ known) A) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro yes
    obtain ⟨hit, good⟩ := (select_cut I A k i t pad y out other queries away).mp yes
    have final := retain _ good
    have keep : keepsProbe i.val (Function.update t i.val y) out
        (I.tree A k) (I.tree (Screen.player known A) k) :=
      keeps_script i.val _ out I k known (none,∅) 0 id (fun _ ↦ rfl) _
    have chosen := (select_cut I (Screen.player known A) k i t pad y out other
      (Screen.queries known queries) away).mpr ⟨keep final.1.2 hit,final⟩
    obtain ⟨tr,run,ok⟩ := (Wide.judge_iff _ _).mp chosen
    exact (Wide.judge_iff _ _).mpr ⟨tr,screen_execute i.val t _ I k known pad y ls
      (none,∅) false (A (.inl (.ready I.initial))) run ok.2,ok⟩
  · intro yes
    obtain ⟨tr,run,ok⟩ := (Wide.judge_iff _ _).mp yes
    rw [Public.Inputs.guarded_iff] at run
    exact (Wide.judge_iff _ _).mpr ⟨tr,run.1,ok⟩

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}
section
open Live.Wide.Select Live.Wide.Select.Levels
variable {P : Suite} {b : ℕ}

theorem accepted_view (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits b)
    (f : Transform (Draw P m q h) b) (k : ℕ) (x : Draw P m q h)
    (B : Wide.Player P b m) (queries : Game.QueryBound B (q+1))
    (i : Wide.Slot q) (known : P.PK → Bool)
    (initial : ∀ u, known (Wide.table x (Wide.init u)) = true)
    (nonTarget : ∀ j, j ≠ i → known (Wide.table x (Wide.focus j ⟨0,hh⟩)) = true)
    (pol : ReadTree.Policy (Bits b)) :
    let D := generate m q h hh K e
    Screen.Accept k i.val (Screen.view D f k B x pol) →
      Screen.Accept k i.val (Screen.view D f k (Screen.player known B) x pol) := by
  intro D
  refine (Screen.view_iff known D f k B x (Screen.Accept k i.val)
    (fun _ ht ↦ ht.1.2) ?_ pol).mp
  intro y score
  have valid := Timing.actual_derived D k (x,y) (fun _ ↦ false) B f
  have good : Screen.Accept k i.val ((D.derived f).game.run B k (fun _ ↦ false) (x,y)) := score
  apply (Scan.walletFor_iff_listed hh K e f k x y (fun _ ↦ false) B queries known).mp
  rw [Scan.walletFor_iff]
  intro v s leak a mem
  rcases Scan.mem_walletAddresses.mp mem with ⟨_,rfl⟩ | ⟨j,⟨seen,up,small⟩,rfl⟩
  · exact initial v
  · apply nonTarget j
    intro eq
    subst j
    exact (TracePlan.enough_row valid good leak (TracePlan.target_recent good.2.2) seen up).not_gt small

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

theorem source_result (queries : ∀ t, Game.QueryBound (A t) (q+1)) (y : Bits (bits z)) :
    result S z hh A k i (plant S z i w a d u) y =
    Wide.judge k (gate S z A k i w a (source S z hh i w a d u) y) := by
  let X := plant S z i w a d u
  let I := source S z hh i w a d u
  let known := fun p ↦ decide (p ∈ List.ofFn (pubs (pool S z a)))
  let B := client S z A i w a
  have first : ∀ x, known (Wide.table (sheet S z i w a d u) (Wide.init x)) = true :=
    fun x ↦ decide_eq_true (List.mem_ofFn.mpr ⟨Wide.code m q h (Wide.init x), rfl⟩)
  have rest : ∀ j, j ≠ i → known (Wide.table (sheet S z i w a d u) (Wide.focus j ⟨0,hh⟩)) = true := by
    intro j away
    refine decide_eq_true (List.mem_ofFn.mpr ⟨Wide.code m q h (Wide.focus j ⟨0,hh⟩), ?_⟩)
    simp only [pubs, pool, Wide.table, sheet, world, sample, plant, late, early, atFocus,
      Wide.focus, away, ↓reduceIte, Function.comp_apply]
  have ls : Screen.Lists I := by
    intro x ps
    simp [I, Data.publicInputs, Function.comp_def]
  have eq : actor S z A X.1 = B := congrArg A (local_tags S z i w a d u).symm
  unfold result read gate
  rw [eq, local_reply S z hh i w a d u]
  exact guarded_cut I B k i _ _ y (output S z hh X.1) _ (queries _)
    (other_eq S z hh i X.1) ls known (accepted_view hh (S.K z) (S.e z)
      (Wide.Derived.transform (S.enc z) (S.decode z)) k (sheet S z i w a d u) B (queries _) i
      known first rest)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h) (a : Front S z m q h) (u : Back S z m q h)
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)

include queries room

theorem active_row (x : User m) (t : Tree (User m) (P z))
    (ok : t.depth ≤ h) (selected : intended S z hh A k i w a = some (x,t)) (y : Bits (bits z)) :
    score S z hh A k i (plant S z i w a t.depth u) y =
    observedRow S z i a u (program S z hh A k i w) y := by
  rw [score, source_result S z hh A k i w a t.depth u queries,
    same_gate S z hh A k i w a u queries room x t ok selected]
  unfold intended at selected
  simp only [observedRow, dispatch, program, choose, selected, ok, ↓reduceDIte, post, finish_eq,
    gate, Public.Inputs.guarded, reply_mask]
  rfl

theorem issued {p : Public.Root (User m) (P z)}
    (found : hit S z hh A k i (plant S z i w a 0 u) = some p) :
    p.tree.depth ≤ h := by
  have all := reachable S z hh k i w a 0 u
    (actor S z A (plant S z i w a 0 u).1) (queries _) room
  have cert := (Public.Program.locate_spec _ all.tree_roots found).2
  exact cert.2.2.2.1

theorem replay : Replay S z hh A k i w (program S z hh A k i w) := by
  intro a
  by_cases available : ∃ (x : User m) (t : Tree (User m) (P z)),
      t.depth ≤ h ∧ intended S z hh A k i w a = some (x,t)
  · obtain ⟨x,t,ok,selected⟩ := available
    refine ⟨t.depth,ok,fun u ↦ ⟨?_,active_row S z hh A k i w a u queries room x t ok selected⟩⟩
    intro p loc
    have eq := selected_sender S z hh k i w a t.depth u A loc
    exact congrArg Tree.depth (Prod.mk.inj (Option.some.inj (eq.symm.trans selected))).2
  · refine ⟨0,Nat.zero_le _,fun u ↦ ?_⟩
    have miss : hit S z hh A k i (plant S z i w a 0 u) = none := by
      cases loc : hit S z hh A k i (plant S z i w a 0 u) with
      | none => rfl
      | some p =>
        exact (available ⟨p.author,p.tree,issued S z hh A k i w a u queries room loc,
          selected_sender S z hh k i w a 0 u A loc⟩).elim
    refine ⟨fun _ loc ↦ by rw [miss] at loc; contradiction,fun y ↦ ?_⟩
    rw [no_score S z hh A k i queries _ miss]
    cases found : pre S z hh A k i w (label S z a) (pool S z a) with
    | none => simp only [observedRow, dispatch, program, choose, found, post, Bool.false_eq_true, ↓reduceIte]
    | some pair =>
      obtain ⟨x,t⟩ := pair
      have tooBig : ¬ t.depth ≤ h := fun ok ↦ available ⟨x,t,ok,found⟩
      simp only [observedRow, dispatch, program, choose, found, post, tooBig, ↓reduceDIte,
        Bool.false_eq_true, ↓reduceIte]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide PPT PPT.Frontier Product
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ} {σ : Type}
    (S : Setup P bits) (W : Wire P) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h) (ω : Word) (Z : Projection.Stages σ)

def Implements : Prop :=
  ∀ a : Front S z m q h,
    let r := pool S z a
    let Q := label S z a
    let state := Z.plan (z,ω,W.pk z Q,Fields.arr fun j ↦ Fields.pairCode S W z (r j))
    let plan := choose S z hh A k i w Q r
    state.2 = List.ofFn (fun j ↦ (plan.2 j).val) ∧
    ∀ (u : Back S z m q h) (y : Bits (bits z)),
      let f := pubs (line S z u)
      let p := (pair S z u.1).1
      let C := boxes S z i a u plan.2
      Z.run (z,state.1,Fields.publicCode W z f,W.pk z p,Fields.cipherCode W z C,List.ofFn y) =
        post S z hh A k i w plan.1 f p C y

variable {S W z hh A k i w ω Z}

theorem Implements.observed (ok : Implements S W z hh A k i w ω Z)
    (a : Front S z m q h) (u : Back S z m q h) (y : Bits (bits z)) :
    observedRow S z i a u
      (Projection.model S W Z z h (Wide.count m q h) ω (fun _ ↦ hh)) y =
    observedRow S z i a u (program S z hh A k i w) y := by
  obtain ⟨plan,run⟩ := ok a
  simp only [observedRow, dispatch, Projection.model, plan, Projection.positions_valid, program]
  exact congrArg (fun b ↦ if b = true then (1 : ℝ) else 0) (run u y)

theorem Implements.replay_model (ok : Implements S W z hh A k i w ω Z)
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Replay S z hh A k i w
      (Projection.model S W Z z h (Wide.count m q h) ω (fun _ ↦ hh)) := by
  intro a
  obtain ⟨j,bound,good⟩ := replay S z hh A k i w queries room a
  refine ⟨j,bound,fun u ↦ ⟨(good u).1,fun y ↦ ?_⟩⟩
  exact ((good u).2 y).trans (ok.observed a u y).symm

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide PPT PPT.Frontier Product
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {σ : Type} {τ : ℕ → Type}
    (S : Setup P bits) (W : Wire P) (T : Phase.Private.Tagged P bits m q τ r)
    (A : Indexed.Family σ)

def ImplementsFamily : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a i w,
    Implements S W z (Varying.positive q z) (localActor T z a) k i w
      (TrialTape.join S z a w) (A k i.val)

variable {S W T A}

theorem ImplementsFamily.sim (ok : ImplementsFamily S W T A) :
    ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a i w,
      Replay S z (Varying.positive q z) (localActor T z a) k i w
        (Projection.model S W (A k i.val) z (Varying.height q z)
          (Wide.count (m z) (q z) (Varying.height q z)) (TrialTape.join S z a w)
          (fun _ ↦ Varying.positive q z)) := by
  intro z k pos cap a i w
  exact (ok z k pos cap a i w).replay_model (Select.Meter.Actor.select_queries _) (Nat.lt_succ_self _)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end
