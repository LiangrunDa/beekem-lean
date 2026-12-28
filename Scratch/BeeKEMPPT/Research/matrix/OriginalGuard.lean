import Scratch.BeeKEMPPT.Research.matrix.OriginalSeek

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
