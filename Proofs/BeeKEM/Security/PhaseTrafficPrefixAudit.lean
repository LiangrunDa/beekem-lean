module

public import Proofs.BeeKEM.Security.LivePrefixWallet
public import Proofs.BeeKEM.Security.PhaseTrafficLongAudit
public import Proofs.BeeKEM.Security.LiveAgreementProtect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic

open Wide Wide.Select Wide.Select.Common
open Learning (Replayed)
open Agreement (StableLog)
open Frontier (users)
open List
open IdealSecret SingleChallenge

variable {m q k j : Nat} {t v : Transcript (User m)} {i : Wide.Slot q}
    {use : Common.Access m}

theorem target_later (sub : v.log <+: t.log) (hit : Targets use v.log i) :
    Targets use t.log i := by
  obtain ⟨⟨u,n,ok,mem⟩,x,up⟩ := hit
  exact ⟨⟨u,n,ok,sub.subset mem⟩,x,sub.subset up⟩

theorem prefix_least (first : Replayed v) (last : Replayed t) (sub : v.log <+: t.log)
    (hit : IsUpdate v.log (i.val+1)) :
    rosterLeast v.dag v.log i = rosterLeast t.dag t.log i := by
  obtain ⟨tail,part⟩ := sub
  obtain ⟨u,up⟩ := hit
  have eq : Pack.throughRow i t.log = Pack.throughRow i v.log := by
    rw [← part]
    exact Learning.Journey.cut_before tail ⟨_,up,rfl⟩
  rw [Guard.least_eq first,Guard.least_eq last]
  simp only [Guard.graph,Guard.part,eq]

theorem prefix_clear (first : Replayed v) (last : Replayed t)
    (sub : StableLog v.dag t.dag v.log t.log) (le : j ≤ k)
    (ok : Common.clear q use k t = true) : Common.clear q use j v = true := by
  rw [Common.clear,Scan.outsideWallet_iff,least_wallet_iff] at ok ⊢
  intro i hit
  rw [prefix_least first last sub.prefix hit.2]
  exact sub.wallet le (ok _ (target_later sub.prefix hit))

theorem prefix_users (sub : v.log <+: t.log) : users v.log ⊆ users t.log := by
  intro x
  simp only [users,List.mem_toFinset,List.mem_map,Prod.exists,Scan.mem_leaks]
  rintro ⟨a,s,l,rfl⟩
  exact ⟨a,s,sub.subset l,rfl⟩

namespace LongWindow.Sparse

variable {r : Nat}

theorem prefix_audit (first : Replayed v) (last : Replayed t)
    (sub : StableLog v.dag t.dag v.log t.log)
    (ok : (audit q r t.dag t.log).value = true) :
    (audit q r v.dag v.log).value = true := by
  obtain ⟨clear,few⟩ := (audit_iff q r t).mp ok
  exact (audit_iff q r v).mpr
    ⟨prefix_clear first last sub (Nat.succ_le_succ sub.prefix.length_le) clear,
      (Finset.card_le_card (prefix_users sub.prefix)).trans few⟩

variable {P : Suite} {Ω : Type} {n : Nat}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m)

theorem every_audit (ok : let t := (D.derived f).game.run A k w ω; (audit q r t.dag t.log).value = true)
    (ys : List (Query (User m))) (sub : ys <+: ((D.derived f).game.run A k w ω).log) :
    (audit q r (Agreement.replay ys) ys).value = true := by
  let B : Wide.Player P n m := fun a ↦ Bands.truncate (A a) ys.length
  let t := (D.derived f).game.run A k w ω
  let v := (D.derived f).game.run B k w ω
  have eq : v.log = ys := by
    refine (Bands.run_take (D.derived f).game A k ω w ys.length).trans ?_
    obtain ⟨zs,part⟩ := sub
    rw [← part,List.take_left]
  have pre : v.log <+: t.log := eq.symm ▸ sub
  have yes := prefix_audit (q := q) (r := r)
    (Replayed.derived D f B k w ω.1 ω.2) (Replayed.derived D f A k w ω.1 ω.2)
    (Agreement.stable_derived_of_prefix D f k ω w B A pre) ok
  change (audit q r v.dag v.log).value = true at yes
  have graph : v.dag = Agreement.replay v.log := Agreement.replay_derived D k ω w B f
  rwa [graph,eq] at yes

open Agreement.Observe (protect protect_run protect_iff)

theorem untouched (b : Bool) :
    (D.derived f).game.run ((protect (audit q r)).apply b A) k w ω =
      (D.derived f).game.run A k w ω ↔
    (audit q r ((D.derived f).game.run A k w ω).dag ((D.derived f).game.run A k w ω).log).value =
      true := by
  constructor
  · intro eq
    rw [← eq]
    exact protect_run D f k ω w A _ b (audit_nil _ _ _)
  · intro ok
    exact (protect_iff D f k ω w A _ b).mpr fun ys sub _ ↦ every_audit D f k ω w A ok ys sub

end LongWindow.Sparse

end Proofs.BeeKEM.Security.Live.Phase.Traffic
