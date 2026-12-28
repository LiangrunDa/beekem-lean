module

public import Proofs.BeeKEM.Security.FixedReplay
public import Proofs.BeeKEM.Security.PathPatch
public import Proofs.BeeKEM.Security.LivePair
public import Proofs.BeeKEM.Security.LiveSingleCalls

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Two

open IdealSecret Batch.Path

abbrev width (_ : Fin 2) : Nat := 1

abbrev Draw (P : Suite) := Input P Unit width

variable {P : Suite} {n : Nat}

def peer (x : Draw P) : P.PK := (x.2 0).1.2 0

def tape (x : Draw P) : Tape P where
  key j := if j = 0 then (x.2 0).1.1.1 else if j = 1 then (x.2 1).1.1.1 else x.1.1.2.1
  dummy _ := (x.2 1).1.2 0
  coins j _ := if j = 1 then (x.2 0).2 0 else (x.2 1).2 0

def initial (a b : P.PK) (u : Bool) : P.PK := if u then b else a

def generate (K : Keys P) (e : P.SK ↪ Bits n) : Data Bool (Draw P) P n where
  anchor := false
  keys _ := K
  initial x := initial (P := P) x.1.1.1 (peer x)
  tape x _ _ := tape x
  encode := e

def group (a : Bool → P.PK) : Tree Bool P :=
  (Tree.createGroup false (a false)).addMember true (a true)

structure Valid (K : Keys P) (x : Draw P) : Prop where
  root : K.sk x.1.1.2.1 = x.1.1.2.2
  lower : K.sk (x.2 0).1.1.1 = (x.2 0).1.1.2
  upper : K.sk (x.2 1).1.1.1 = (x.2 1).1.1.2

def framesOf (x : Draw P) := versions x.1.1.2 x.2

def publicPatch (x : Draw P) : Patch P := patch x.1.1.2.1 (framesOf x)

def recipient (vs : Fin 2 → Version P) : P.PK :=
  match (vs 0).boxes with
  | [] => (vs 0).focus
  | (pk, _) :: _ => pk

theorem recipient_eq (x : Draw P) : recipient (framesOf x) = peer x := by
  simp [recipient, framesOf, versions, send, Batch.Public.pack, List.ofFn_succ, width, peer]

def lowerTrial (x : Draw P) : Trial P :=
  ⟨P.share (peer x) (x.2 0).1.1.2, (x.2 1).1.1.2, (x.2 0).2 0⟩

def upperTrial (x : Draw P) : Trial P :=
  ⟨P.share ((x.2 1).1.2 0) (x.2 1).1.1.2, x.1.1.2.2, (x.2 1).2 0⟩

variable {K : Keys P} {x : Draw P}

theorem plan_eq (u : Bool) (a : Bool → P.PK) (other : a (!u) = peer x)
    (v : Valid K x) :
    (group (P := P) a).plan K u (tape x) =
      ⟨publicPatch x, [upperTrial x, lowerTrial x]⟩ := by
  have form : publicPatch x =
      ⟨(x.2 0).1.1.1, [framesOf x 1, framesOf x 0]⟩ := by
    simp [publicPatch, patch, List.ofFn_succ, framesOf, versions, send, Batch.Public.pack]
  have shape : group (P := P) a = .node (.node (.leaf false (a false))
      (.leaf true (a true)) []) (.node .empty .empty []) [] := rfl
  rw [form, shape]
  cases u <;>
    simp only [Bool.not_false, Bool.not_true] at other <;>
    simp [Tree.plan, Tree.key, Plan.extend, Patch.top,
      Tree.resolve, Version.wrap, Version.targets, Version.trials, Tree.depth, tape, other,
      framesOf, versions, above, send, Batch.Public.pack, Batch.encrypt, List.ofFn_succ,
      upperTrial, lowerTrial, width, v.root, v.lower, v.upper, peer]

end Proofs.BeeKEM.Security.Live.Two
