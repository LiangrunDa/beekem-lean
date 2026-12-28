module

public import Proofs.BeeKEMVariants.D1.Protocol.HomeCost

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Home

open Security
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

theorem cache_fixed (n : ℕ) (bound : n ≤ Q) {homes : Fin M → Permit.Home (Fin M)}
    (f : Permit.Follows (Ledger.init tr.anchor) (fun _ ↦ Permit.blank (Fin M))
      (requests tr n) homes) : homes = cache tr n := by
  have ok := f.valid (Permit.started tr.anchor)
  rw [ledger_eq tr n bound] at ok
  exact valid_unique ok (valid tr n bound)

theorem receive_source (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) :
    ∃ b u ev, Origin tr q.val i b u ev ∧
      tr.cmd q = .inr (.deliver ev.author (address tr b ev) x) ∧
      Dispatch tr b u ev ∧ i ∉ (tr.idx q).state.hist.inbox x := by
  cases action : tr.cmd q with
  | inl _ => rw [action,Index.plan] at hit; contradiction
  | inr req =>
    rw [action,Index.plan] at hit
    obtain ⟨⟨a,j,rfl,idx⟩,_,_,out,_⟩ := Ledger.receive_origin hit
    obtain ⟨b,u,ev,src,eq⟩ := at_index tr idx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨b,u,ev,src,rfl,⟨Permit.reads_le _,fun _ read ↦
      dispatch_at tr src.cmd src.actual read⟩,out⟩

def Delayed (b : Fin Q) (x : Fin M) (i : ℕ) : Prop :=
  let g := (tr.idx b).state.hist
  (∃ xs, Permit.Delta g x i xs) ∧
  ∀ xs, Permit.Delta g x i xs → 2 ≤ xs.length ∧
    cache tr (b.val+1) = Function.update (cache tr b.val) x
      ((cache tr b.val x).accept x (g.event i)
        (Policy.active g.dag g.event (Permit.merged g x i) x) (xs.map g.event))

theorem delayed (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (extra : ¬ Ordinary tr q x i) : Delayed tr q x i := by
  obtain ⟨_,_,_,_,cmd,_,out⟩ := receive_source tr hit
  let g := (tr.idx q).state.hist
  let gap := g.dag.atEvent i \ g.inbox x
  refine ⟨⟨gap.sort (· ≤ ·),Finset.sort_nodup _ _,by simp [gap,g]⟩,?_⟩
  intro xs delta
  constructor
  · obtain ⟨j,hj,missed⟩ := Finset.not_subset.mp extra
    have big : 1 < gap.card := Finset.one_lt_card_iff.mpr
      ⟨j,i,Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hj,missed⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self ..,out⟩,(g.dag.ranked hj).ne⟩
    have eq : xs.length = gap.card := by
      rw [← List.toFinset_card_of_nodup delta.unique,delta.exact]
    rw [eq]
    exact big
  let rc : Permit.Receipt (Fin M) := ⟨g.event i,
    Policy.active g.dag g.event (Permit.merged g x i) x, xs.map g.event⟩
  have ok : Permit.Supplied g (some rc) ((tr.idx q).plan (tr.cmd q)) := by
    rw [hit]
    exact ⟨xs,delta,rfl⟩
  have h := any_supply tr cmd ok
  rw [hit] at h
  exact h

def Round (b : Fin Q) : Prop :=
  match (tr.idx b).plan (tr.cmd b) with
  | .publish ev => ∃ u, tr.cmd b = .inr u ∧ Dispatch tr b u ev
  | .receive y j => ∃ p u ev, Origin tr b.val j p u ev ∧
      tr.cmd b = .inr (.deliver ev.author (address tr p ev) y) ∧
      Dispatch tr p u ev ∧ j ∉ (tr.idx b).state.hist.inbox y ∧
      ((Ordinary tr b y j ∧ Route tr b y j (issued tr p ev)) ∨
       (¬ Ordinary tr b y j ∧ Delayed tr b y j))
  | d => cache tr (b.val+1) = Permit.advance (cache tr b.val) none d

theorem round (b : Fin Q) : Round tr b := by
  unfold Round
  cases h : (tr.idx b).plan (tr.cmd b) with
  | publish ev => exact dispatched tr h
  | receive y j =>
    obtain ⟨p,u,ev,src,cmd,send,out⟩ := receive_source tr h
    refine ⟨p,u,ev,src,cmd,send,out,?_⟩
    by_cases full : Ordinary tr b y j
    · have idx := src.index
      rw [← tr.old] at idx
      exact .inl ⟨full,Permit.touches_length _ _,
        fun _ tracked _ read ↦ route_at tr cmd idx full src tracked read⟩
    exact .inr ⟨full,delayed tr h full⟩
  | _ => simp only [cache_step,advance,h,feed]

structure Prefix (n : ℕ) : Prop where
  ledger : Ledger.run (Ledger.init tr.anchor) (requests tr n) = (tr.base n).state
  follows : Permit.Follows (Ledger.init tr.anchor) (fun _ ↦ Permit.blank (Fin M))
    (requests tr n) (cache tr n)
  valid : Permit.Valid (tr.base n).state (cache tr n)
  origin : ∀ i ∈ (tr.base n).state.hist.seen,
    ∃ b u ev, Origin tr n i b u ev ∧ Dispatch tr b u ev
  steps : ∀ b : Fin Q, b.val < n → Round tr b
  publish : ∀ b : Fin Q, b.val < n → ∀ u, tr.cmd b = .inr u →
    ∀ db, Read tr b u db → ∀ ev, (tr.idx b).plan (tr.cmd b) = .publish ev ↔
      Permit.permit db u = some ev
  deliver : ∀ b : Fin Q, b.val < n → ∀ y k x, tr.cmd b = .inr (.deliver y k x) →
    ∀ j, (tr.idx b).state.index y k = some j → Ordinary tr b x j →
    ∃ p u ev, Origin tr b.val j p u ev ∧ (y,k) = (ev.author,address tr p ev) ∧
      Dispatch tr p u ev ∧ Route tr b x j (issued tr p ev)
  halted : ∀ b : Fin Q, b.val < n → ∀ bit, tr.cmd b = .inl bit →
    requests tr n = requests tr b.val ∧ cache tr n = cache tr b.val ∧
      (tr.base n).state = (tr.base b.val).state

theorem prefix_at (n : ℕ) (bound : n ≤ Q) : Prefix tr n :=
  ⟨ledger_eq tr n bound,follows tr n bound,valid tr n bound,fun _ h ↦ traced tr n bound h,
    fun b _ ↦ round tr b,fun _ _ _ cmd _ read _ ↦ permit_at tr cmd read,
    fun _ _ _ _ _ cmd _ idx full ↦ routed tr cmd idx full,
    fun _ lt _ stop ↦ (stopped tr stop lt.le bound).2⟩

end Proofs.BeeKEM.Variants.C1.Home
