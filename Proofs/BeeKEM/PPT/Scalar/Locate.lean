module

public import Proofs.BeeKEM.PPT.Scalar.Rebuild
public import Proofs.BeeKEM.Security.LiveGuardExact
public import Proofs.BeeKEM.Security.GeneralWideClosure
public import Proofs.BeeKEM.PPT.Scalar.Owners
public import Proofs.BeeKEM.Security.GeneralRetained

@[expose] public section

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide

variable {P : Suite} {m q b : ℕ} {I J : Public.Inputs (User m) P}
    {k : ℕ} {i : Wide.Slot q} {t : ℕ → Bits b} {pad y : Bits b}
    {out : Public.Root (User m) P → Bits b}
    {pick : Public.Root (User m) P → Bool} {give : User m → P.PK → Bool}
    {s : Public.State (User m) P} {req : Request (User m)}

theorem inspected (perm : Public.permits i.val pick s.1 req = true)
    {x : User m} {tree : Tree (User m) P} (yes : inspect i s req = some (x,tree)) :
    Public.boundary s.1 = i.val + 1 ∧ pick ⟨x, i.val+1, tree⟩ = true := by
  cases hs : s.1 <;> cases req <;> simp only [inspect, hs] at yes <;> try contradiction
  split at yes
  · rename_i good
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj yes)
    rw [hs, Public.permits, ite_eq_left good.symm, good.1] at perm
    exact ⟨good.1, perm⟩
  · contradiction

theorem unchecked_next (old : Public.Approved i.val (fun _ ↦ false) s.1)
    (miss : inspect i s req = none) :
    Public.Approved i.val (fun _ ↦ false) (I.plain k s req).state.1 := by
  refine (I.plain_approved k i.val _ s req).mpr ⟨old, ?_⟩
  cases hs : s.1 <;> cases req <;> try rfl
  rename_i g u
  simp only [inspect, hs, ite_eq_right_iff] at miss
  unfold Public.permits
  split
  · rename_i good
    have impossible := miss good.symm
    contradiction
  · rfl

theorem before_move (hist : Public.Covered s.1 (fun p ↦ 0 < p.op))
    (old : Public.Approved i.val (fun _ ↦ false) (I.plain k s req).state.1)
    {b' : Bool × Controller.Reply b (Reply (User m) P)}
    (ok : Public.move i.val t pad y out false req (I.plain k s req) = some b') :
    b'.1 = false ∧ Public.move i.val t pad pad out false req (I.plain k s req) = some b' := by
  unfold Public.move at ok ⊢
  cases e : (I.plain k s req).reply with
  | inl r => rw [e] at ok; obtain rfl := Option.some.inj ok; exact ⟨rfl,rfl⟩
  | inr a =>
    cases a with
    | none => rw [e] at ok; obtain rfl := Option.some.inj ok; exact ⟨rfl,rfl⟩
    | some p =>
      have ne : p.op - 1 ≠ i.val := by
        intro eq
        exact Bool.false_ne_true
          ((Public.Inputs.plain_passed (fun _ ↦ false) hist p e eq).2.mp old)
      simp only [e, ne, false_and, ↓reduceIte] at ok ⊢
      obtain rfl := Option.some.inj ok
      exact ⟨rfl,rfl⟩

def Before (I J : Public.Inputs (User m) P) (k : ℕ) (i : Wide.Slot q)
    (give : User m → P.PK → Bool) : Prop :=
  ∀ s r, Public.boundary s.1 ≤ i.val + 1 → inspect i s r = none →
    I.checkHeld k give s.1 r = true → I.plain k s r = J.plain k s r

theorem seek_guard_under (Inv : Public.State (User m) P → Prop)
    (step : ∀ s r, Inv s → Inv (I.plain k s r).state)
    (before : ∀ s r, Inv s → Public.boundary s.1 ≤ i.val+1 → inspect i s r = none →
      I.checkHeld k give s.1 r = true → I.plain k s r = J.plain k s r)
    (inv : Inv s)
    (hist : Public.Covered s.1 (fun p ↦ 0 < p.op))
    (old : Public.Approved i.val (fun _ ↦ false) s.1)
    {a : Strategy (User m) (Controller.Reply b (Reply (User m) P))}
    {tr : Transcript (User m)}
    (ok : I.guardRun k i.val t pad y out pick give false s a = some tr) :
    Public.boundary s.1 ≤ i.val + 1 ∧
      ∃ x tree, seek J k i t pad out s a = some (x,tree) ∧ pick ⟨x,i.val+1,tree⟩ = true := by
  induction a generalizing s tr with
  | stop v => simp [Public.Inputs.guardRun] at ok
  | ask r next ih =>
    rw [Public.Inputs.guardRun] at ok
    split at ok
    · rename_i permit
      obtain ⟨perm, valid⟩ := Bool.and_eq_true_iff.mp permit
      rw [seek]
      cases hv : inspect i s r with
      | some pair =>
        obtain ⟨x,tree⟩ := pair
        have h := inspected perm hv
        exact ⟨h.1.le,x,tree,rfl,h.2⟩
      | none =>
        dsimp only at ok
        cases hm : Public.move i.val t pad y out false r (I.plain k s r) with
        | none => simp [hm] at ok
        | some v =>
          simp only [hm, Option.bind_some, Option.map_eq_some_iff] at ok
          obtain ⟨tr', rest, _⟩ := ok
          have h' := unchecked_next (I := I) (k := k) old hv
          obtain ⟨early, mov⟩ := before_move hist h' hm
          rw [early] at rest
          obtain ⟨le, result⟩ := ih v.2 (step s r inv) (I.plain_positive k s r hist) h' rest
          have here := (I.plain_mono k s r).trans le
          dsimp only
          rw [← before s r inv here hv valid, mov]
          exact ⟨here, result⟩
    · contradiction

theorem seek_guard (before : Before I J k i give)
    (hist : Public.Covered s.1 (fun p ↦ 0 < p.op))
    (old : Public.Approved i.val (fun _ ↦ false) s.1)
    {a : Strategy (User m) (Controller.Reply b (Reply (User m) P))}
    {tr : Transcript (User m)}
    (ok : I.guardRun k i.val t pad y out pick give false s a = some tr) :
    Public.boundary s.1 ≤ i.val + 1 ∧
      ∃ x tree, seek J k i t pad out s a = some (x,tree) ∧ pick ⟨x,i.val+1,tree⟩ = true := by
  exact seek_guard_under (fun _ ↦ True) (fun _ _ _ ↦ trivial)
    (fun a r _ ↦ before a r) trivial hist old ok

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Suite} {m q b N : ℕ} {I J : Public.Inputs (User m) P}
    {k : ℕ} {i : Wide.Slot q} {t : ℕ → Bits b} {pad y : Bits b}
    {out : Public.Root (User m) P → Bits b}
    {pick : Public.Root (User m) P → Bool} {give : User m → P.PK → Bool}

def access (r : Pairs P N) (_ : User m) (p : P.PK) := decide (p ∈ List.ofFn (pubs r))

theorem ready_eq (r : Pairs P N) (s : Public.State (User m) P) (req : Request (User m)) :
    ready I k r s req = I.checkHeld k (access r) s.1 req := by
  cases req <;> simp only [ready, Public.Inputs.checkHeld, Public.Inputs.release, List.all_cons,
    List.all_nil, Bool.and_true]
  rfl

theorem finish_eq (I : Public.Inputs (User m) P) (k : ℕ) (i : Wide.Slot q)
    (t : ℕ → Bits b) (pad : Bits b) (out : Public.Root (User m) P → Bits b)
    (r : Pairs P N) (y : Bits b) (passed : Bool) (s : Public.State (User m) P)
    (a : Strategy (User m) (Controller.Reply b (Reply (User m) P))) :
    finish I k i t pad out r y passed s a =
    I.guardRun k i.val t pad y out (fun _ ↦ true) (access r) passed s a := by
  induction a generalizing s passed with
  | stop => rfl
  | ask req _ ih =>
    have ok : Public.permits i.val (fun _ ↦ true) s.1 req = true := by
      cases s.1 <;> cases req <;> simp [Public.permits]
    simp only [finish, Public.Inputs.guardRun, ok, Bool.true_and, ready_eq, ih]

open scoped Classical in
def matchesPre (v : Option (Sender P m)) (p : Public.Root (User m) P) : Bool :=
  decide (v = some (p.author,p.tree))

theorem matchesPre_iff (v : Option (Sender P m)) (p : Public.Root (User m) P) :
    matchesPre v p = true ↔ v = some (p.author,p.tree) := by simp [matchesPre]

def locate (I : Public.Inputs (User m) P) (A : Wide.Player P b m) (k : ℕ)
    (i : Wide.Slot q) (t : ℕ → Bits b) (out : Public.Root (User m) P → Bits b) :=
  (I.tree A k).locate i.val (fun p _ ↦ out p) t

def start (J : Public.Inputs (User m) P) (A : Wide.Player P b m) (k : ℕ)
    (i : Wide.Slot q) (t : ℕ → Bits b) (pad : Bits b) (out : Public.Root (User m) P → Bits b) :=
  seek J k i t pad out (none,∅) (A (.inl (.ready J.initial)))

variable {A : Wide.Player P b m} {tr : Transcript (User m)}
    (before : Before I J k i give) (initial : I.initial = J.initial)
    (mask : Public.offTarget i.val pad (fun p _ ↦ out p) = out)

include before initial mask in
theorem locate_start {p : Public.Root (User m) P}
    (found : locate I A k i t out = some p)
    (done : I.select k i.val t pad y (fun p _ ↦ out p) A = some tr)
    (given : Public.Given (P := P) give (I.wallets k i.val t pad y out A)) :
    start J A k i t pad out = some (p.author,p.tree) := by
  classical
  let exactRoot := fun q : Public.Root (User m) P ↦ decide (q = p)
  have run : I.guarded k i.val t pad y (fun p _ ↦ out p) exactRoot give A = some tr := by
    rw [Public.Inputs.guarded_iff, mask]
    exact ⟨done, ⟨p,found,by simp [exactRoot]⟩, given⟩
  rw [Public.Inputs.guarded, mask] at run
  obtain ⟨_, x, tree, yes, eq⟩ :=
    seek_guard (s := (none,∅)) before (Public.covered_none _) (Public.covered_none _) run
  have ep : (⟨x,i.val+1,tree⟩ : Public.Root (User m) P) = p := of_decide_eq_true eq
  rw [start, ← initial, ← ep]
  exact yes

include before initial mask in
theorem guarded_match :
    I.guarded k i.val t pad y (fun p _ ↦ out p) (fun _ ↦ true) give A =
    I.guarded k i.val t pad y (fun p _ ↦ out p) (matchesPre (start J A k i t pad out)) give A := by
  apply Option.ext
  intro tr
  rw [Public.Inputs.guarded_iff, Public.Inputs.guarded_iff, mask]
  constructor
  · rintro ⟨done, ⟨p,loc,_⟩, given⟩
    exact ⟨done, ⟨p,loc,(matchesPre_iff _ _).mpr
      (locate_start before initial mask loc done given)⟩, given⟩
  · rintro ⟨done, ⟨p,loc,_⟩, given⟩
    exact ⟨done, ⟨p,loc,rfl⟩, given⟩

theorem reply_mask {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
    {h : ℕ} (i : Wide.Slot q) (w : Trial S z m q h) (r : Pairs (P z) (Wide.count m q h)) :
    Public.offTarget i.val (S.pad z) (fun p _ ↦ reply S z i w r p) = reply S z i w r := by
  funext p
  unfold Public.offTarget
  split
  · rename_i eq
    have e : Repeated.slot q p.op = i :=
      Fin.ext ((Repeated.slot_val (by omega : p.op ≤ q+1)).trans eq)
    simp [reply,e]
  · rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}
section
variable {P : Suite} {I J L : Public.Inputs (User m) P}
    {k : ℕ} {i : Wide.Slot q} {give : User m → P.PK → Bool}

theorem Before.of (init : I.initial = J.initial)
    (release : I.Agrees J (fun x p ↦ give x p = true))
    (messages : ∀ x op t, Repeated.slot q op < i → I.patch x op t = J.patch x op t) :
    Before I J k i give := by
  intro s r bound miss allow
  apply I.plain_eq J
  cases r with
  | compromise x =>
    rw [Public.Inputs.Needs, ← Public.Inputs.retained_eq init]
    exact release x _ ((Public.Inputs.checkHeld_iff.mp allow) x _ (List.mem_singleton_self _))
  | create u xs =>
    cases s.1 <;> cases xs <;> try trivial
    exact congrFun init _
  | add x z =>
    cases s.1
    · trivial
    · exact fun _ ↦ congrFun init z
  | update x =>
    cases hs : s.1 with
    | none => trivial
    | some g =>
      intro legal
      rw [hs] at bound
      change g.rank ≤ i.val+1 at bound
      have ne : g.rank ≠ i.val+1 := by
        intro e
        simp [inspect,hs,e,legal] at miss
      have pos : 0 < g.rank := Nat.succ_pos _
      apply messages
      rw [Fin.lt_def, Repeated.slot_val (by omega : g.rank ≤ q+1)]
      omega
  | _ => cases s.1 <;> trivial

theorem Before.join (left : Before I J k i give) (right : Before I L k i give)
    (init : I.initial = J.initial) : Before J L k i give := by
  intro s r bound miss allow
  rw [← Public.Inputs.checkHeld_eq init] at allow
  exact (left s r bound miss allow).symm.trans (right s r bound miss allow)

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (k : ℕ) (i : Wide.Slot q) (w : Trial S z m q h) (a : Front S z m q h)
    (d : ℕ) (u : Back S z m q h)

abbrev source := inputs S z hh (plant S z i w a d u).1
abbrev firstBoard := boardAt S z hh i w (pool S z a) (oldTable (pool S z a)) none
abbrev lastBoard (msg : Patch (P z)) := boardAt S z hh i w (pool S z a)
  (overlay i (pool S z a) d (pubs (line S z u)) (pair S z u.1).1) (some msg)

theorem real_before (tab : Wide.Table (P z) m q h) (replacement : Option (Patch (P z)))
    (agreesAt : ∀ j < i, agrees j tab (Wide.table (sheet S z i w a d u))) :
    Before (source S z hh i w a d u) (boardAt S z hh i w (pool S z a) tab replacement)
      k i (access (pool S z a)) := by
  refine Before.of rfl ?_ ?_
  · intro x ps valid
    exact (local_held S z hh i w a d u x ps tab replacement
      (fun p mem ↦ of_decide_eq_true (valid p mem))).symm
  · intro x op t early
    exact (local_patch S z hh i w a d u x op t early.ne tab replacement
      (agreesAt _ early)).symm

theorem first_before :
    Before (source S z hh i w a d u) (firstBoard S z hh i w a) k i (access (pool S z a)) :=
  real_before S z hh k i w a d u _ _ (fun _ h ↦ pre_agrees S z i w a d u h)

theorem last_before (msg : Patch (P z)) :
    Before (lastBoard S z hh i w a d u msg) (firstBoard S z hh i w a)
      k i (access (pool S z a)) := by
  refine Before.join ?_ (first_before S z hh k i w a d u) rfl
  refine real_before S z hh k i w a d u _ _ (fun _ _ ↦ ?_)
  rw [overlay_eq]
  exact fun _ _ ↦ rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide SingleChallenge

variable {U R Ω : Type} {P : Suite} {n : ℕ}

def force : List (Request U) → Strategy U R
  | [] => .stop false
  | r :: rs => .ask r (fun _ ↦ force rs)

theorem force_bound {rs : List (Request U)} {k : ℕ} (h : rs.length ≤ k) :
    (force (R := R) rs).Within k := by
  induction rs generalizing k with
  | nil => cases k <;> trivial
  | cons r rs ih =>
    cases k with
    | zero => simp at h
    | succ k => exact fun _ ↦ ih (Nat.le_of_succ_le_succ h)

variable [DecidableEq U] (I : Public.Inputs U P) (k : ℕ)

def feed (s : Public.State U P) (rs : List (Request U)) :=
  rs.foldl (fun a r ↦ (I.plain k a r).state) s

theorem open_from_forced {s : Public.State U P} {roots : Public.Root U P → Prop}
    {a : Strategy U (Controller.Reply n (Reply U P))} {d : ℕ} (bounded : a.Within d)
    (all : ∀ rs, rs.length ≤ d → Public.Covered (feed I k s rs).1 roots) :
    I.FollowsOpen k roots (fun _ _ ↦ True) s a := by
  induction a generalizing s d with
  | stop => trivial
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      refine ⟨?_, fun y ↦ ih y (bounded y) fun rs len ↦ all (r :: rs) (Nat.succ_le_succ len)⟩
      have current : Public.Covered (I.plain k s r).state.1 roots :=
        all [r] (Nat.succ_le_succ (Nat.zero_le _))
      cases r with
      | compromise => exact fun _ _ ↦ trivial
      | update x =>
        cases eq : s.1 with
        | none => trivial
        | some g =>
          intro valid
          simp only [Public.Inputs.plain, eq, Public.Inputs.process, valid, ↓reduceIte,
            Public.Group.issue, Public.covered_some_iff, Public.Group.tracks_publish_iff] at current
          exact current.2
      | _ => cases s.1 <;> trivial

variable (D : Data U Ω P n) (ω : SingleChallenge.Coins Ω (Bits n)) (w : ℕ → Bool)

theorem forced_finish (j : ℕ) (st : Controller.State U (State U Ω P) × ℕ)
    (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1) (rs : List (Request U)) :
    feed (D.publicInputs ω.1) k (Live.project st.1) rs =
      Live.project (D.controller.source.game.finish k ω w j st (force rs)).1 := by
  induction rs generalizing st j with
  | nil => rfl
  | cons r rs ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have progress := D.call_progress k ω st r v
    rw [show feed (D.publicInputs ω.1) k (Live.project st.1) (r :: rs) =
      feed (D.publicInputs ω.1) k ((D.publicInputs ω.1).plain k (Live.project st.1) r).state rs from rfl,
      D.call_state k ω st r v src seed]
    exact ih (j+r.cost) ans.state (progress.sourced src) (progress.seed.trans seed)

def Static (v : BeeKEM.Sample U P) (roots : Public.Root U P → Prop) :=
  ∀ j ∈ v.seen, v.net.isUpdate j = true →
    roots ⟨(v.ops j).author,j,v.net.materialize (v.net.dag.past j)⟩

theorem static_covered {s : State U Ω P} {roots : Public.Root U P → Prop}
    (all : Static (D.sample s) roots) :
    Public.Covered s.project roots := by
  rcases s with ⟨_, _ | g⟩
  · exact Public.covered_none _
  · exact Public.Covered.of_some all

theorem forced_open {d : ℕ} {A : Game.Player U (Controller.Reply n (Reply U P))}
    {roots : Public.Root U P → Prop} (queries : Game.QueryBound A d)
    (all : ∀ B, Game.QueryBound B d → Static (D.controller.final B k w ω) roots) :
    (D.publicInputs ω.1).OpenMulti k A roots (fun _ _ ↦ True) := by
  refine open_from_forced _ _ (queries _) fun rs len ↦ ?_
  let G := D.controller.source.game
  let B : Game.Player U (Controller.Reply n (Reply U P)) := fun _ ↦ force rs
  have bound : Game.QueryBound B d := fun _ ↦ force_bound len
  have input := forced_finish k D ω w 0 (G.init k ω).1 (D.empty_sourced ω.1) rfl rs
  have good := static_covered D (s := (G.finalState B k w ω).1.1) (all B bound)
  rw [show feed (D.publicInputs ω.1) k (none,∅) rs =
      Live.project (G.finalState B k w ω).1 from input]
  exact good

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide SingleChallenge
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}

def Available {P : Suite} (i : Wide.Slot q) (r : Pairs P (Wide.count m q h))
    (p : Public.Root (User m) P) : Prop :=
  0 < p.op ∧ p.op ≤ q+1 ∧ p.tree.Perfect ∧ p.tree.depth ≤ h ∧
  (Repeated.slot q p.op = i → Covered i r p.author p.tree)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (k : ℕ) (i : Wide.Slot q) (w : Trial S z m q h) (a : Front S z m q h)
    (d : ℕ) (u : Back S z m q h)

theorem static_addresses {v : BeeKEM.Sample (User m) (P z)}
    (alloc : Origin.Allocated hh (sheet S z i w a d u) v) :
    Static v (Available i (pool S z a)) := by
  intro j mem upd
  obtain ⟨pos, le⟩ := alloc.bound j mem
  have issued : ∃ x τ, v.ops j = .update x τ := by
    rw [Network.isUpdate, (v.honest j mem).2] at upd
    cases he : v.ops j with
    | update x τ => exact ⟨x,τ,rfl⟩
    | _ => rw [he] at upd; contradiction
  obtain ⟨x,τ,op⟩ := issued
  have depth := (alloc.row j mem x τ op).1
  refine ⟨pos,le,(materialize_fits _ _).perfect,depth.le,fun eq ↦ ?_⟩
  change Repeated.slot q j = i at eq
  refine covered_of_addresses S z i a (v.ops j).author _ (d := d) w u ?_
  obtain ⟨ds, hit, uniq, src⟩ := PathOwners.oldAddresses alloc mem (v.ops j).author
  refine ⟨ds,hit,uniq,fun l present ↦ ?_⟩
  rw [← eq]
  exact src l present

theorem reachable (B : Wide.Player (P z) (bits z) m) (queries : Game.QueryBound B (q+1))
    (room : Nat.clog 2 (q+2) < h) :
    (source S z hh i w a d u).OpenMulti k B (Available i (pool S z a)) (fun _ _ ↦ True) := by
  let D := board S z hh m q
  let ω := (sheet S z i w a d u, fun _ : ℕ ↦ S.pad z)
  let side := fun _ : ℕ ↦ false
  refine forced_open k D ω side queries fun B' bound ↦ ?_
  exact static_addresses S z hh i w a d u (Origin.allocated hh (S.K z) (S.e z) k ω side bound room)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}
section
variable {P : Suite} {b : ℕ} {I J : Public.Inputs (User m) P}
    {k : ℕ} {i : Wide.Slot q} {t : ℕ → Bits b} {pad : Bits b}
    {out : Public.Root (User m) P → Bits b}
    {A : Wide.Player P b m} {p : Public.Root (User m) P}

theorem locate_select (loc : locate I A k i t out = some p) (pad y : Bits b) :
    ∃ tr, I.select k i.val t pad y (fun p _ ↦ out p) A = some tr := by
  rw [Public.Inputs.select_eq, Public.Program.fill_mask,
    (I.tree_once A k out).mask_continuation]
  have val := (I.tree A k).locate_value i.val out t
  unfold locate at loc
  rw [loc, Option.map_some] at val
  unfold ReadTree.value at val
  obtain ⟨next, hit, _⟩ := Option.map_eq_some_iff.mp val
  simp [ReadTree.continuation, hit]

theorem locate_pre
    (prior : ∀ s r, Wave.Verified I s.1 → Public.boundary s.1 ≤ i.val+1 →
      inspect i s r = none → I.plain k s r = J.plain k s r)
    (init : I.initial = J.initial)
    (mask : Public.offTarget i.val pad (fun p _ ↦ out p) = out)
    (loc : locate I A k i t out = some p) :
    start J A k i t pad out = some (p.author,p.tree) := by
  classical
  let pick := fun q : Public.Root (User m) P ↦ decide (q = p)
  obtain ⟨tr,done⟩ := locate_select loc pad pad
  have run : I.guarded k i.val t pad pad (fun p _ ↦ out p) pick (fun _ _ ↦ true) A = some tr := by
    rw [Public.Inputs.guarded_iff]
    exact ⟨done, ⟨p,loc,by simp [pick]⟩, fun _ _ _ _ _ ↦ rfl⟩
  rw [Public.Inputs.guarded, mask] at run
  obtain ⟨_,x,tree,found,yes⟩ := seek_guard_under (s := (none,∅)) (J := J)
    (fun s ↦ Wave.Verified I s.1) (fun _ r h ↦ h.step k r)
    (fun s r ok room miss _ ↦ prior s r ok room miss) (fun _ e ↦ nomatch e)
    (Public.covered_none _) (Public.covered_none _) run
  have ep : (⟨x,i.val+1,tree⟩ : Public.Root (User m) P) = p := of_decide_eq_true yes
  rw [start, ← init, ← ep]
  exact found

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (k : ℕ) (i : Wide.Slot q) (w : Trial S z m q h) (a : Front S z m q h)
    (d : ℕ) (u : Back S z m q h)

theorem held_prior (s : Public.State (User m) (P z)) (r : Request (User m))
    (valid : Wave.Verified (source S z hh i w a d u) s.1)
    (bound : Public.boundary s.1 ≤ i.val+1) :
    (source S z hh i w a d u).checkHeld k (access (pool S z a)) s.1 r = true := by
  rw [← ready_eq (s := s)]
  cases r with
  | compromise x =>
    rw [ready, List.all_eq_true]
    intro p mem
    apply decide_eq_true
    have vr : Wave.Verified ((board S z hh m q).publicInputs (sheet S z i w a d u)) s.1 := valid
    apply List.mem_ofFn.mpr
    rcases vr.retained mem with eq | ⟨g,hs,j,_,pos,lt,_,eq⟩
    · exact ⟨Wide.code m q h (Wide.init x), eq.symm⟩
    · rw [hs] at bound
      change g.rank ≤ i.val + 1 at bound
      have small : Repeated.slot q j < i := by
        rw [Fin.lt_def, Repeated.slot_val (by omega : j ≤ q+1)]
        omega
      let src := Wide.focus (m := m) (Repeated.slot q j) (⟨0,hh⟩ : Fin h)
      refine ⟨Wide.code m q h src, ?_⟩
      rw [eq]
      simp only [board, generate, Wide.tape, hh, ↓reduceDIte]
      exact congrArg Prod.fst (sheet_old S z i w a d u src small).symm
  | _ => rfl

variable (A : Wide.Derived.Tagged (P z) (bits z) m q)

theorem selected_sender {p : Public.Root (User m) (P z)}
    (loc : hit S z hh A k i (plant S z i w a d u) = some p) :
    pre S z hh A k i w (label S z a) (pool S z a) = some (p.author,p.tree) := by
  let B := A (tags S z i w (label S z a))
  have found : locate (source S z hh i w a d u) B k i (Position.extend w.2 (S.pad z))
      (reply S z i w (pool S z a)) = some p := by
    dsimp only [B, label]
    rw [local_tags S z i w a d u, local_reply S z hh i w a d u]
    exact loc
  exact locate_pre (J := firstBoard S z hh i w a)
    (fun s r ok le miss ↦ first_before S z hh k i w a d u s r le miss
      (held_prior S z hh k i w a d u s r ok le)) rfl (reply_mask S z i w (pool S z a)) found

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}

section
variable {P : Suite} {b : ℕ} {I J : Public.Inputs (User m) P}
    {k : ℕ} {i : Wide.Slot q} {t : ℕ → Bits b} {pad : Bits b}
    {out : Public.Root (User m) P → Bits b}
    {s : Public.State (User m) P} {x : User m} {T : Tree (User m) P}
    {a : Strategy (User m) (Archive.Response (User m) P b)}

theorem seek_le (found : seek J k i t pad out s a = some (x,T)) :
    Public.boundary s.1 ≤ i.val+1 := by
  induction a generalizing s with
  | stop => contradiction
  | ask r _ ih =>
    rw [seek] at found
    cases test : inspect i s r with
    | some pair =>
      rw [test] at found
      obtain rfl := Option.some.inj found
      have ok : Public.permits i.val (fun _ ↦ true) s.1 r = true := by
        cases s.1 <;> cases r <;> simp [Public.permits]
      exact (inspected ok test).1.le
    | none =>
      simp only [test, Option.bind_eq_some_iff] at found
      obtain ⟨ans,_,tail⟩ := found
      exact (J.plain_mono k s r).trans (ih ans.2 tail)

theorem seek_open {roots : Public.Root (User m) P → Prop}
    (prior : ∀ s r, Wave.Verified I s.1 → Public.boundary s.1 ≤ i.val+1 →
      inspect i s r = none → I.plain k s r = J.plain k s r)
    (inv : Wave.Verified I s.1)
    (many : I.FollowsOpen k roots (fun _ _ ↦ True) s a)
    (found : seek J k i t pad out s a = some (x,T)) :
    roots ⟨x,i.val+1,T⟩ := by
  induction a generalizing s with
  | stop => contradiction
  | ask r _ ih =>
    have bound := seek_le found
    rw [seek] at found
    cases test : inspect i s r with
    | some pair =>
      rw [test] at found
      obtain rfl := Option.some.inj found
      have ok := many.1
      cases eq : s.1 <;> cases r <;> simp only [inspect,eq] at test <;> try contradiction
      split at test
      · rename_i good
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj test)
        rw [eq] at ok
        rw [← good.1]
        exact ok good.2
      · contradiction
    | none =>
      simp only [test, Option.bind_eq_some_iff] at found
      obtain ⟨ans,_,tail⟩ := found
      rw [← prior _ _ inv bound test] at tail
      exact ih ans.2 (inv.step k r) (many.2 _) tail

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h) (a : Front S z m q h)

theorem pre_valid (queries : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)
    {x : User m} {T : Tree (User m) (P z)}
    (found : pre S z hh A k i w (label S z a) (pool S z a) = some (x,T)) :
    T.depth ≤ h ∧ Covered i (pool S z a) x T := by
  let u : Back S z m q h := (fun _ ↦ false,fun _ _ ↦ false,fun _ _ ↦ false)
  let B := A (tags S z i w (label S z a))
  have all := reachable S z hh k i w a 0 u B (queries _) room
  have valid := seek_open (s := (none,∅)) (J := firstBoard S z hh i w a)
    (a := B (.inl (.ready (firstBoard S z hh i w a).initial)))
    (t := Position.extend w.2 (S.pad z)) (out := reply S z i w (pool S z a)) (pad := S.pad z)
    (i := i) (k := k) (I := source S z hh i w a 0 u)
    (roots := Available i (pool S z a)) (x := x) (T := T)
    (fun s r ok le miss ↦ first_before S z hh k i w a 0 u s r le miss
      (held_prior S z hh k i w a 0 u s r ok le)) (fun _ e ↦ nomatch e) all found
  refine ⟨valid.2.2.2.1, valid.2.2.2.2 ?_⟩
  exact Fin.ext ((Repeated.slot_val (by omega : i.val+1 ≤ q+1)).trans rfl)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end
