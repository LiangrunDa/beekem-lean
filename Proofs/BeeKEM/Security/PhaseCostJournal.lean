module

public import Proofs.BeeKEM.Security.PhaseJournal
public import Proofs.BeeKEM.Security.CostPathScope

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Meter

open Cost (Tick)
open Cost.Exposed (size)

structure Row (U : Type) where
  creator : U
  seen : View
  past : Nat → View
  inbox : U → View
  sent : U → List Nat

variable {U : Type} [DecidableEq U] {P : Suite} {n : Nat}

def row (g : Public.Group U P) : Row U :=
  ⟨g.net.creator,g.seen,g.net.dag.past,g.inbox,g.sent⟩

def fresh (u : U) : Row U := ⟨u,∅,fun _ ↦ ∅,fun _ ↦ ∅,fun _ ↦ []⟩

theorem fresh_eq (u : U) (pk : P.PK) : fresh u = row (Public.Group.create u pk) := by
  simp [fresh,row,Public.Group.create]
  funext x
  simp [Public.Group.sent]

theorem sent_bound (g : Public.Group U P) (u : U) : (g.sent u).length ≤ g.seen.card := by
  simp only [Public.Group.sent,List.length_reverse,Finset.length_sort]
  exact Finset.card_filter_le _ _

def publish (g : Row U) (u : U) : Tick (Row U) :=
  let key := nextId g.seen
  let prev := g.inbox u
  let past := fun i ↦ if i = key then prev else if i ∈ g.seen then g.past i else ∅
  let old := g.sent u
  let sent := Function.update g.sent u (old ++ [key])
  let inbox := Function.update g.inbox u (insert key prev)
  ⟨⟨g.creator,insert key g.seen,past,inbox,sent⟩,old.length*2+18⟩

theorem publish_value (g : Public.Group U P) (u : U) (msg : Message U P) :
    (publish (row g) u).value = row (g.publish u msg) := by
  have a : Function.update g.inbox u (insert g.rank (g.inbox u)) = g.advance u := by
    funext x
    by_cases same : x = u <;> simp [Public.Group.advance,same]
  have b : Function.update g.sent u (g.sent u ++ [g.rank]) = (g.publish u msg).sent := by
    funext x
    rw [Cost.Path.Scope.sent_publish]
    by_cases same : x = u <;> simp [same]
  exact congrArg₂ (fun inbox sent ↦ Row.mk g.net.creator (insert g.rank g.seen)
    (parents g.net.dag g.seen (g.inbox u)) inbox sent) a b

def deliver (g : Row U) (x : U) (i : Nat) : Row U :=
  if i ∈ g.seen then
    let next := g.inbox x ∪ insert i (g.past i)
    {g with inbox := Function.update g.inbox x next}
  else g

theorem deliver_value (g : Public.Group U P) (x : U) (i : Nat) :
    deliver (row g) x i = row (Phase.delivered g x i) := by
  by_cases ok : i ∈ g.seen
  · have a : Function.update g.inbox x (g.inbox x ∪ g.net.dag.atEvent i) = g.merge x i := by
      funext z
      by_cases same : z = x <;> simp [Public.Group.merge,same]
    rw [Phase.delivered,dite_eq_left ok,deliver,ite_eq_left (show i ∈ (row g).seen from ok)]
    exact congrArg (fun v ↦ {row g with inbox := v}) a
  · rw [Phase.delivered,dite_eq_right ok,deliver,ite_eq_right (show i ∉ (row g).seen from ok)]

def next (g : Option (Row U)) (r : Request U) : Answer U P n → Tick (Option (Row U))
  | .inl (.created u _) => ⟨some (fresh u),9⟩
  | .inl (.published _ e) =>
    match g with
    | none => ⟨none,4⟩
    | some a =>
      let h := publish a e.author
      ⟨some h.value,h.steps+4⟩
  | .inl (.delivered i) =>
    match r with
    | .deliver _ _ x => ⟨g.map fun a ↦ deliver a x i,16⟩
    | _ => ⟨g,5⟩
  | _ => ⟨g,3⟩

theorem next_value (g : Seen U P) (r : Request U) (a : Answer U P n) :
    (next (g.map row) r a).value = (Phase.advance g r a).map row := by
  rcases a with y | y
  · cases y with
    | created u pk => exact congrArg some (fresh_eq (P := P) u pk)
    | published _ e =>
      cases g with
      | none => rfl
      | some x => exact congrArg some (publish_value x e.author e.msg)
    | delivered i =>
      cases r <;> try rfl
      rename_i x
      cases g with
      | none => rfl
      | some t => exact congrArg some (deliver_value t x i)
    | _ => rfl
  · rfl

theorem next_steps (g : Seen U P) (r : Request U) (a : Answer U P n) :
    (next (g.map row) r a).steps ≤ size g*2+22 := by
  unfold next
  split
  · change 9 ≤ _
    omega
  · rename_i _ e
    cases g with
    | none => exact Nat.le_trans (by decide : 4 ≤ 22) (Nat.le_add_left _ _)
    | some x =>
      exact Nat.add_le_add_right (Nat.mul_le_mul_right 2 (sent_bound x e.author)) 22
  · split
    · exact Nat.le_trans (by decide : 16 ≤ 22) (Nat.le_add_left _ _)
    · exact Nat.le_trans (by decide : 5 ≤ 22) (Nat.le_add_left _ _)
  · exact Nat.le_trans (by decide : 3 ≤ 22) (Nat.le_add_left _ _)

theorem advance_size (g : Seen U P) (r : Request U) (a : Answer U P n) :
    size (Phase.advance g r a) ≤ size g+1 := by
  unfold Phase.advance
  split
  · exact Nat.zero_le _
  · cases g with
    | none => exact Nat.zero_le _
    | some x => exact Finset.card_insert_le _ _
  · split
    · cases g with
      | none => exact Nat.zero_le _
      | some x =>
        rw [Option.map_some,Phase.delivered]
        split <;> exact Nat.le_succ _
    · exact Nat.le_succ _
  · exact Nat.le_succ _

end Proofs.BeeKEM.Security.Live.Phase.Meter
