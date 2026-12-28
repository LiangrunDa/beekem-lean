module

public import Proofs.BeeKEM.PPT.Frontier.TreeConflict
public import Proofs.BeeKEM.PPT.Frontier.Publish
public import Proofs.BeeKEM.Security.Provenance

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {D : Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

def directBudget (Q : Nat) := (Q+4)*(Q+2)+1

theorem directBudget_mono {q Q : Nat} (le : q ≤ Q) : directBudget q ≤ directBudget Q := by
  unfold directBudget
  gcongr

@[fun_prop] theorem directBudget_time {q : A → Nat} (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun a ↦ directBudget (q a)) enc encUnary :=
  unary_add' (unary_mul' (unary_add' hq (.const 4)) (unary_add' hq (.const 2))) (.const 1)

theorem directBudget_le (Q : Nat) (g : Public.Group (User M) D) (u x : User M)
    (le : g.rank ≤ Q+2) : ((g.tree u).direct x).length ≤ directBudget Q := by
  have sub : g.inbox u ⊆ Finset.range (Q+2) :=
    fun i hi ↦ Finset.mem_range.mpr (inbox_bound Q g le u i hi)
  have count := Finset.card_le_card sub
  rw [Finset.card_range] at count
  have per := materialize_fits g.net (g.inbox u)
  have add : addCountOn g.net (g.inbox u) ≤ (g.inbox u).card := Finset.card_filter_le _ _
  have depth : (g.net.materialize (g.inbox u)).depth ≤ Q+4 := by
    rw [per.height]
    apply Nat.clog_le_of_le_pow
    apply le_trans _ Nat.lt_two_pow_self.le
    have used := per.used
    omega
  exact ((Limited.materialize g.net (g.inbox u)).direct per.perfect x).trans
    (Nat.add_le_add_right (Nat.mul_le_mul depth count) _)

def MsgKeys (P : D.PK → Prop) : Message (User M) D → Prop
  | .add _ pk => P pk
  | .remove .. => True
  | .update _ path _ => P path.personal ∧ ∀ v ∈ path.layers, P v.pk

variable {P : D.PK → Prop} {m : Message (User M) D}

theorem MsgKeys.fresh (ok : MsgKeys P m) {u : User M} {pk : D.PK}
    (eq : m.fresh = some (u,pk)) : P pk := by
  cases m with
  | add a p =>
    cases eq
    exact ok
  | remove => contradiction
  | update a path ds =>
    cases eq
    exact ok.1

theorem MsgKeys.version (ok : MsgKeys P m) {v : Version D} (hv : v ∈ m.versions) :
    P v.pk := by
  cases m with
  | add | remove => contradiction
  | update a path ds => exact ok.2 v hv

theorem direct_keys (g : Public.Group (User M) D) (u x : User M) (P : D.PK → Prop)
    (initial : P g.net.initial) (msgs : ∀ i ∈ g.seen, MsgKeys P (g.net.msg i)) :
    ∀ pk ∈ (g.tree u).direct x, P pk := by
  intro pk hp
  have src := materialize_provenance (N := g.net) (g.sub u)
  rcases src.direct (x := x) hp with ⟨y,j,hj,eq⟩ | ⟨v,hv,rfl⟩
  · cases j with
    | zero =>
      rw [Network.personal] at eq
      split at eq
      · cases eq
        exact initial
      · contradiction
    | succ i =>
      have hi := (issued_succ_iff.mp hj).1
      rw [Network.personal] at eq
      obtain ⟨⟨a,p⟩,fresh,e⟩ := Option.bind_eq_some_iff.mp eq
      split at e
      · cases e
        exact (msgs i hi).fresh fresh
      · contradiction
  · obtain ⟨i,hi,mem⟩ := mem_broadcasts.mp hv
    exact (msgs i hi).version mem

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
