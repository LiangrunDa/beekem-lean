module

public import Proofs.BeeKEMVariants.D1.Protocol.HomeSource

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Home

open Security
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

def rows (b : Fin Q) := Permit.expected (tr.idx b).state.hist (cache tr b.val)

def Read (b : Fin Q) (u : Request (Fin M)) (db : Fin M → Fin M → Permit.Row) : Prop :=
  ∀ p ∈ Permit.reads u, db p.1 p.2 = rows tr b p.1 p.2

def Touched (b : Fin Q) (x : Fin M) (p : Permit.Packet (Fin M)) (db : Fin M → Permit.Row) :
    Prop := ∀ y ∈ Permit.touches x p, db y = rows tr b x y

def Ordinary (b : Fin Q) (x : Fin M) (i : ℕ) :=
  (tr.idx b).state.hist.dag.past i ⊆ (tr.idx b).state.hist.inbox x

theorem permit_at (cmd : tr.cmd q = .inr r)
    {db : Fin M → Fin M → Permit.Row} (read : Read tr q r db) :
    (tr.idx q).plan (tr.cmd q) = .publish e ↔ Permit.permit db r = some e := by
  rw [cmd,Index.plan]
  exact (atRound tr q).plan_publish read

theorem dispatch_at (cmd : tr.cmd q = .inr r)
    (pub : (tr.idx q).plan (tr.cmd q) = .publish e)
    {db : Fin M → Fin M → Permit.Row} (read : Read tr q r db) :
    ∃ d, Permit.dispatch r (cache tr q.val e.author).tally.size db =
        some (e,issued tr q e,d) ∧
      cache tr (q.val+1) =
        Function.update (cache tr q.val) e.author (Permit.write (cache tr q.val e.author) d) := by
  rw [cmd,Index.plan] at pub
  have h := atRound tr q
  obtain ⟨d,out,ok⟩ := h.dispatch_at (db := db) read pub
  rw [← h.packet_at pub] at out
  exact ⟨d,out,valid_unique (after_valid tr cmd) ok⟩

theorem route_at {b : Fin Q} (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i)
    (full : Ordinary tr q x i) (src : Origin tr q.val i b r e)
    {done : Bool} (tracked : done = decide (i ∈ (tr.idx q).state.hist.inbox x))
    {db : Fin M → Permit.Row} (read : Touched tr q x (issued tr b e) db) :
    let result := Permit.route x (issued tr b e) done (cache tr q.val x).tally.size db
    (tr.idx q).plan (tr.cmd q) = (if result.isSome then .receive x i else .deny) ∧
      cache tr (q.val+1) = result.elim (cache tr q.val)
        fun d ↦ Function.update (cache tr q.val) x (Permit.write (cache tr q.val x) d) := by
  have ok := (atRound tr q).route_at (db := db) idx full (at_packet tr src) tracked read
  rw [cmd,Index.plan]
  exact ⟨ok.1,valid_unique (after_valid tr cmd) ok.2⟩

def Dispatch (b : Fin Q) (u : Request (Fin M)) (ev : Event (Fin M)) : Prop :=
  (Permit.reads u).length ≤ 2 ∧
  ∀ db, Read tr b u db →
    ∃ d, Permit.dispatch u (cache tr b.val ev.author).tally.size db =
        some (ev,issued tr b ev,d) ∧
      cache tr (b.val+1) =
        Function.update (cache tr b.val) ev.author (Permit.write (cache tr b.val ev.author) d)

theorem dispatched (pub : (tr.idx q).plan (tr.cmd q) = .publish e) :
    ∃ u, tr.cmd q = .inr u ∧ Dispatch tr q u e := by
  obtain ⟨u,cmd,_⟩ := actual_publish tr pub
  exact ⟨u,cmd,Permit.reads_le _,fun _ read ↦ dispatch_at tr cmd pub read⟩

theorem traced (n : ℕ) (bound : n ≤ Q) (known : i ∈ (tr.base n).state.hist.seen) :
    ∃ b u ev, Origin tr n i b u ev ∧ Dispatch tr b u ev := by
  obtain ⟨b,u,ev,src⟩ := origin tr n bound known
  exact ⟨b,u,ev,src,Permit.reads_le _,fun _ read ↦ dispatch_at tr src.cmd src.actual read⟩

def Route (b : Fin Q) (x : Fin M) (i : ℕ) (p : Permit.Packet (Fin M)) : Prop :=
  (Permit.touches x p).length = 3 ∧
  ∀ done, done = decide (i ∈ (tr.idx b).state.hist.inbox x) →
  ∀ db, Touched tr b x p db →
    let result := Permit.route x p done (cache tr b.val x).tally.size db
    (tr.idx b).plan (tr.cmd b) = (if result.isSome then .receive x i else .deny) ∧
    cache tr (b.val+1) = result.elim (cache tr b.val)
      fun d ↦ Function.update (cache tr b.val) x (Permit.write (cache tr b.val x) d)

theorem routed (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i) (full : Ordinary tr q x i) :
    ∃ b u ev, Origin tr q.val i b u ev ∧ (a,j) = (ev.author,address tr b ev) ∧
      Dispatch tr b u ev ∧ Route tr q x i (issued tr b ev) := by
  obtain ⟨b,u,ev,src,eq⟩ := at_index tr idx
  exact ⟨b,u,ev,src,eq,⟨Permit.reads_le _,fun _ read ↦ dispatch_at tr src.cmd src.actual read⟩,
    Permit.touches_length _ _,fun _ tracked _ read ↦ route_at tr cmd idx full src tracked read⟩

theorem received (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (full : Ordinary tr q x i) :
    ∃ b u ev, Origin tr q.val i b u ev ∧
      tr.cmd q = .inr (.deliver ev.author (address tr b ev) x) ∧
      Dispatch tr b u ev ∧ (Permit.touches x (issued tr b ev)).length = 3 ∧
      i ∉ (tr.idx q).state.hist.inbox x ∧
      ∀ db, Touched tr q x (issued tr b ev) db →
        ∃ d, Permit.route x (issued tr b ev) false (cache tr q.val x).tally.size db = some d ∧
          cache tr (q.val+1) =
            Function.update (cache tr q.val) x (Permit.write (cache tr q.val x) d) := by
  have ok := hit
  cases action : tr.cmd q with
  | inl _ => rw [action,Index.plan] at ok; contradiction
  | inr req =>
    rw [action,Index.plan] at ok
    obtain ⟨⟨a,j,rfl,idx⟩,_,_,out,_⟩ := Ledger.receive_origin ok
    obtain ⟨b,u,ev,src,eq,sent,hr,hrun⟩ := routed tr action idx full
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨b,u,ev,src,rfl,sent,hr,out,?_⟩
    intro db read
    have both := hrun false (decide_eq_false out).symm db read
    dsimp only at both
    cases h : Permit.route x (issued tr b ev) false (cache tr q.val x).tally.size db with
    | none => simp [h,hit] at both
    | some d =>
      rw [h] at both
      exact ⟨d,rfl,both.2⟩

end Proofs.BeeKEM.Variants.C1.Home
