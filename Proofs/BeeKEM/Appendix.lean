module

public import Proofs.BeeKEM.Update

@[expose] public section

namespace Proofs.BeeKEM.Appendix

variable {P : Suite} {U : Type} [DecidableEq U]

def tryPeers (v : Version P) (s : P.SK) (qs : List P.PK) : Option P.SK :=
  let peers := if qs.isEmpty then v.boxes.map Prod.fst else qs
  peers.findSome? fun q ↦ (Version.lookup q v.boxes).bind (P.dec (P.share q s))

def ascend (vs : List (Version P)) (qs : List P.PK) (s : P.SK) : Option P.SK :=
  match vs with
  | [v] => tryPeers v s qs
  | _ => some s

def derive (x : U) (s : P.SK) : Tree U P → Option P.SK
  | .leaf u _ => if x = u then some s else none
  | .node l r vs =>
    if l.key x = none then (derive x s r).bind (ascend vs l.resolve)
    else (derive x s l).bind (ascend vs r.resolve)
  | _ => none

def decryptSecret (t : Tree U P) (x : U) (s : P.SK) : Option P.SK :=
  t.root.bind fun _ ↦ derive x s t

def pair (a b : P.PK) : Tree Bool P :=
  (Tree.createGroup false a).addMember true b

theorem literal_fails (K : Keys P) (a b : P.PK) (τ : Tape P) (hne : τ.key 0 ≠ b) :
    decryptSecret ((pair a b).update K false τ) true (K.sk b) = none := by
  let v := Version.wrap (τ.key 0) (K.sk (τ.key 0)) (τ.key 1) (K.sk (τ.key 1)) [b] (τ.coins 1)
  let w := Version.wrap (τ.key 1) (K.sk (τ.key 1)) (τ.key 2) (K.sk (τ.key 2)) [τ.dummy 2]
    (τ.coins 2)
  change decryptSecret (.node (.node (.leaf false (τ.key 0)) (.leaf true b) [v])
    (.node .empty .empty []) [w]) true (K.sk b) = none
  simp [decryptSecret, derive, Tree.root, Tree.key, Tree.resolve, ascend, tryPeers, v,
    Version.wrap, Version.lookup, hne]

theorem corrected_pair (K : Keys P) (a b : P.PK) (τ : Tape P)
    (ok : ((pair a b).plan K false τ).Ok) :
    ((pair a b).update K false τ).decryptSecret true (K.sk b) = some (K.sk (τ.key 2)) :=
  (Tree.update_correct (t := pair a b) (K := K)
    (Tree.valid_add (Tree.valid_blank (by trivial) (by trivial)) true b)
    ⟨a, rfl⟩ ok).2 true b rfl

abbrev model : Suite where
  PK := Nat
  SK := Nat
  DK := Nat
  CT := Nat × Nat
  Coins := Unit
  eqPK := inferInstance
  share := Nat.add
  enc := fun k m _ ↦ (k, m)
  dec := fun k c ↦ if k = c.1 then some c.2 else none

def keys : Keys model := ⟨id, fun a b ↦ Nat.add_comm b a⟩

def tape (n : Nat) : Tape model :=
  ⟨fun i ↦ n + 2 * i, fun i ↦ n + 2 * i + 1, fun _ _ ↦ ()⟩

theorem model_ok (e : Trial model) : e.ok := by
  simp [Trial.ok, model]

theorem literal_refuted :
    ¬ (∀ (S : Suite) (k : Keys S) (t : Tree Bool S) (u : Bool) (τ : Tape S),
      t.Valid k → t.Perfect → t.Member u → (t.plan k u τ).Ok →
      ∀ x p, x ≠ u → t.key x = some p →
        decryptSecret (t.update k u τ) x (k.sk p) = some (k.sk (τ.key t.depth))) := by
  intro h
  have bad := h model keys (pair 0 1) false (tape 2)
    (Tree.valid_add (Tree.valid_blank (by trivial) (by trivial)) _ _)
    (Tree.perfect_add (by simp [Tree.createGroup, Tree.Perfect, Tree.depth]) _ _) ⟨0, rfl⟩
    (fun e _ ↦ model_ok e) true 1 (by decide) rfl
  rw [literal_fails keys 0 1 (tape 2) (by decide)] at bad
  contradiction

end Proofs.BeeKEM.Appendix
