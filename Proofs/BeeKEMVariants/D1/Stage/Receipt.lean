module

public import Proofs.BeeKEMVariants.D1.Stage.Interface

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

open Controller Vault

variable {P S W A : Type} (k : ℕ)

def exposeList (s : Index Q M) (u : Command M) : List ℕ :=
  match s.plan u with
  | .expose x => D1Recovery.ids s.state.hist x k
  | _ => []

def exposures (s : Index Q M) (q : Fin Q) (u : Command M) :=
  ((exposeList k s u).map (memberOf s q)).toFinset

def contents (s : Index Q M) (q : Fin Q) (u : Command M) (sk : Addr Q M → Option S) :
    Held S :=
  (exposeList k s u).map fun j ↦ (j, sk (memberOf s q j))

def selectWord (s : Index Q M) (q : Fin Q) (u : Command M) (v : Store (Q*(M+1)) W) :
    Option W × Store (Q*(M+1)) W :=
  match s.plan u with
  | .ask b j => take v (sessionOf s q j) b
  | _ => (none,v)

theorem drawer_run {B : ℕ} (b : ℕ → Fin B) (xs : List ℕ) (next : Held S → A)
    (st : Store B W) (sk : Fin B → Option S) :
    (((drawer b xs next).execute st).run sk) =
      ⟨⟨next (xs.map fun j ↦ (j,sk (b j))),st⟩,(xs.map b).toFinset⟩ := by
  induction xs generalizing next with
  | nil => simp [drawer, Script.execute,Probe.run]
  | cons j xs ih =>
    simp only [drawer,Script.execute,Probe.run,ih,List.map_cons,List.toFinset_cons]

variable (c : Client M P S W A) (x : App Q M P W A) (q : Fin Q)

def settled (batch : Patch P W) (st : Store (Q*(M+1)) W) (sk : Addr Q M → Option S) :
    Outcome (Q*(M+1)) W (App Q M P W A) :=
  let u := command c x
  let s := x.data.idx
  let v := selectWord s q u st
  ⟨⟨conclude c x q batch (contents k s q u sk) v.1,v.2⟩,exposures k s q u⟩

theorem finish_run (batch : Patch P W) (st : Store (Q*(M+1)) W) (sk : Addr Q M → Option S) :
    (((finish c k x q batch).execute st).run sk) = settled k c x q batch st sk := by
  unfold finish settled
  cases h : x.data.idx.plan (command c x) <;>
    simp [contents,exposures,exposeList,selectWord,h,drawer_run,Script.execute,Probe.run]

theorem settled_idx (batch : Patch P W) (st : Store (Q*(M+1)) W) (sk : Addr Q M → Option S) :
    (settled k c x q batch st sk).value.app.data.idx = x.data.idx.next q (command c x) := rfl

theorem settled_expose (batch : Patch P W) (st : Store (Q*(M+1)) W) (sk : Addr Q M → Option S) :
    (settled k c x q batch st sk).exposed = exposures k x.data.idx q (command c x) := rfl

theorem settled_cells (batch : Patch P W) (st : Store (Q*(M+1)) W) (sk : Addr Q M → Option S) :
    (settled k c x q batch st sk).value.cells = (selectWord x.data.idx q (command c x) st).2 :=
  rfl

def Witness (f : Fin Q → Bool) (s : Ledger.State (Fin M)) (e : Addr Q M) : Prop :=
  ∃ h : Variants.C1.History (Fin M), ∃ x j r,
    h.Extends s.hist ∧ Query.compromise x (h.inbox x) ∈ s.log ∧
    j ∈ D1Recovery.ids h x k ∧ lookup f j = some r ∧ e = member M r

def Claimed (f : Fin Q → Bool) (s : Ledger.State (Fin M)) (r : Fin Q) : Prop :=
  ∃ i u c, lookup f i = some r ∧ Query.challenge u c i ∈ s.log

variable {k q} {f : Fin Q → Bool} {idx : Index Q M} {cmd : Command M}
    {e : Addr Q M} {j : ℕ} {st fin : Ledger.State (Fin M)} {b : Fin Q}

theorem Witness.later (w : Witness k f st e) (h : Ledger.Progress st fin) : Witness k f fin e := by
  obtain ⟨g,x,i,r,a,m,v,l,eq⟩ := w
  exact ⟨g,x,i,r,a.trans h.hist,h.mem m,v,l,eq⟩

theorem Claimed.later (w : Claimed f st b) (h : Ledger.Progress st fin) : Claimed f fin b := by
  obtain ⟨i,y,t,l,m⟩ := w
  exact ⟨i,y,t,l,h.mem m⟩

theorem expose_origin (ok : idx.Sound f q.val) (m : e ∈ exposures k idx q cmd) :
    Witness k f (idx.next q cmd).state e := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  unfold exposeList at hi
  split at hi
  · rename_i x h
    cases cmd with
    | inl _ => contradiction
    | inr r =>
      obtain ⟨log,_,known,_⟩ := Ledger.snapshot_origin
        (show Ledger.plan idx.state r = .expose x from h) hi
      obtain ⟨s,_,h₁,h₂⟩ := ok.old known
      refine ⟨idx.state.hist,x,i,s,Ledger.step_extends _ r,log,hi,h₁,?_⟩
      rw [memberOf,h₂]
      rfl
  contradiction

theorem claim_origin (ok : idx.Sound f q.val) (ask : idx.plan cmd = .ask true j)
    (eq : sessionOf idx q j = session M b) : Claimed f (idx.next q cmd).state b := by
  cases cmd with
  | inl _ => contradiction
  | inr r =>
    have hit : Ledger.plan idx.state r = .ask true j := ask
    obtain ⟨s,_,h₁,h₂⟩ := ok.old (Ledger.ask_seen hit)
    obtain ⟨x,t,m⟩ := Ledger.challenge_log hit
    rw [sessionOf,h₂,Option.getD_some] at eq
    exact ⟨j,x,t,h₁.trans (congrArg some (slot_inj.mp eq).1),m⟩

theorem after_take {B : ℕ} {b i : Fin B} {v : Store B W} {s : Bool}
    (used' : used (take v i s).2 b true) : used v b true ∨ (i = b ∧ s = true) := by
  unfold used take at used'
  cases h : v i with
  | fresh y =>
    rw [h] at used'
    by_cases eq : b = i
    · subst i
      simp only [Function.update_self,Cell.spent.injEq] at used'
      exact .inr ⟨rfl,used'⟩
    exact .inl (by simpa [eq,used] using used')
  | _ =>
    rw [h] at used'
    exact .inl used'

theorem after_put {B : ℕ} {b i : Fin B} {v : Store B W} {w : Option (Bool → W)}
    (yes : used (put v i w) b true) : used v b true := by
  by_cases eq : b = i
  · subst i
    cases h : v b <;> cases w <;> simp_all [used,put]
  cases h : v i <;> cases w <;> simpa [used,put,h,eq] using yes

theorem select_origin {v : Store (Q*(M+1)) W}
    (ok : idx.Sound f q.val)
    (yes : used (selectWord idx q cmd v).2 (session M b) true) :
    used v (session M b) true ∨ Claimed f (idx.next q cmd).state b := by
  unfold selectWord at yes
  split at yes
  · rename_i s j h
    rcases after_take yes with old | ⟨eq,rfl⟩
    · exact .inl old
    exact .inr (claim_origin ok h eq)
  exact .inl yes

end BeeKEMVariants.Dynamic.Stage
