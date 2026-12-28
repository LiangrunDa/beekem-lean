module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherBase

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

variable [DecidableEq U]

def pivot (a : U) (xs : List U) :=
  request a (ctr a xs a) ++ sendTo a (ctr a xs a) xs

def pivotLog (a : U) (xs : List U) :=
  Growing.receipt a (ctr a xs a) (lastIndex xs) ++ deliveries a (ctr a xs a) xs

def start (a : U) (xs : List U) := Wave.setup a xs ++ wave a xs ++ pivot a xs

def startLog (a : U) (xs : List U) := invites a xs ++ waveLog a xs ++ pivotLog a xs

def used (a : U) (xs : List U) := insert (a,ctr a xs a) (Broadcast.spent (ctr a xs) xs)

structure Completed (v : View) (a : U) (xs : List U) (d : Public.Group U P) : Prop where
  active : Rejoin.Active d.seen (a :: xs) d
  sync : ∀ x ∈ a :: xs, d.inbox x = d.seen
  rank : d.rank = lastIndex xs+1
  last : lastIndex xs ∈ d.seen
  sent : ∀ u i, (u,i) ∈ xs.zipIdx (startIndex xs) →
    i ∈ d.net.dag.past (lastIndex xs) ∧ i ∉ v ∧ d.net.dag.past i = v
  visible : ∀ x ∈ a :: xs, (d.net.materialize (d.net.dag.past (lastIndex xs))).Member x

variable (I : Public.Inputs U P) (k : Nat)

theorem finish (good : (a :: xs).Nodup) (ok : Synced v a xs d) :
    ∃ z, Run I k (some d,Broadcast.spent (ctr a xs) xs)
        (pivot a xs) (some z,used a xs) (pivotLog a xs) ∧ Completed v a xs z := by
  obtain ⟨out,distinct⟩ := List.nodup_cons.mp good
  have free : (a,ctr a xs a) ∉ Broadcast.spent (ctr a xs) xs := by
    intro hit
    obtain ⟨u,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
    exact out ((Prod.mk.inj eq).1 ▸ mem)
  have send := query I k _ (ok.active.member List.mem_cons_self) ok.count free
  let p := Round.post I d a
  let z := Growing.posted d a (Round.message I d a) xs
  have received : d.rank ∈ p.seen := Finset.mem_insert_self _ _
  have prior : p.net.dag.past d.rank = d.seen :=
    (parents_new ..).trans (ok.sync a List.mem_cons_self)
  have base : Rejoin.Active d.seen (a :: xs) d :=
    ⟨Finset.Subset.refl _,fun _ he stale ↦ (stale he).elim,
      fun x hx ↦ ok.active.active hx ok.active.base (Finset.Subset.refl _),
      fun x hx ↦ (ok.sync x hx).symm.subset⟩
  have after : Rejoin.Active d.seen (a :: xs) p := base.post I List.mem_cons_self
  have ready : ∀ u ∈ xs, p.ready u d.rank = true := by
    intro u hu
    have ne : u ≠ a := fun eq ↦ out (eq ▸ hu)
    have box : p.inbox u = d.inbox u := ite_eq_right ne
    apply after.ready (List.mem_cons_of_mem _ hu) received prior
    rw [box]
    exact fun hit ↦ (lt_nextId (d.sub u hit)).false
  have index : p.index a (ctr a xs a) = some d.rank := by
    rw [← ok.count]
    exact d.index_new _ _
  have relayed := spread.run I k (used a xs) received index distinct ready
  have cells : z.seen = insert d.rank d.seen := posted.seen ..
  have live : Rejoin.Active d.seen (a :: xs) z := after.spread received xs
  have together : ∀ x ∈ a :: xs, z.inbox x = z.seen := by
    intro x hx
    apply Finset.Subset.antisymm (z.sub _)
    rw [cells]
    refine Finset.insert_subset ?_ (live.received x hx)
    rw [show z.inbox x = _ from posted.inbox d a _ xs x]
    by_cases guest : x ∈ xs
    · rw [ite_eq_left guest]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    rw [ite_eq_right guest]
    obtain rfl := (List.mem_cons.mp hx).resolve_right guest
    simp [Public.Group.publish,Public.Group.advance]
  refine ⟨z,?_,⟨Finset.Subset.refl _,fun _ he stale ↦ (stale he).elim,
    fun x hx ↦ live.active hx live.base (Finset.Subset.refl _),
    fun x hx ↦ (together x hx).symm.subset⟩,together,
    (posted.rank ..).trans (congrArg Nat.succ ok.rank),?_,?_,?_⟩
  · rw [ok.rank] at send
    exact send.append relayed
  · rw [← ok.rank,cells]
    exact Finset.mem_insert_self _ _
  · intro u i hi
    obtain ⟨inbox,fresh,old⟩ := ok.sent u i hi
    have stable := (posted.unchanged d a (Round.message I d a) xs inbox).1
    have finalPast : z.net.dag.past d.rank = d.seen := by
      rw [show z.net = p.net from posted.net ..]
      exact prior
    rw [← ok.rank,finalPast]
    exact ⟨inbox,fresh,stable.trans old⟩
  intro x hx
  have tree : z.net.materialize (z.net.dag.past d.rank) = d.tree a := posted.source ..
  rw [← ok.rank,tree,Public.Group.tree,ok.sync a List.mem_cons_self]
  exact base.memberAt x hx

theorem run (good : (a :: xs).Nodup) :
    ∃ v z, Run I k (none,∅) (start a xs) (some z,used a xs) (startLog a xs) ∧
      Completed v a xs z := by
  obtain ⟨p,init,h,num⟩ := Gather.build I k good
  obtain ⟨d,sent,together⟩ := sync I k h num
  obtain ⟨z,told,done⟩ := finish I k good together
  exact ⟨_,z,(init.append sent).append told,done⟩

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
