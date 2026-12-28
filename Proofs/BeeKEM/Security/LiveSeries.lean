module

public import Proofs.BeeKEM.Security.LiveSeriesState

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

variable {P : Suite} {n q : Nat} {Ω : Type}

def player (tail : Fork.Tail P n) : Game.Player Bool (Pair.Response P n) :=
  fun hello ↦
    .ask (.create false []) fun create ↦
    .ask (.add false true) fun add ↦
    .ask (.deliver false 2 true) fun delivered ↦
    tail [hello, create, add, delivered]

def Admissible : Strategy Bool (Pair.Response P n) → Prop
  | .stop _ => True
  | .ask r next => Allowed r ∧ ∀ z, Admissible (next z)

def Policy (tail : Fork.Tail P n) : Prop := ∀ h, Admissible (tail h)

theorem query_bound {tail : Fork.Tail P n} (rest : ∀ h, (tail h).Within q) :
    Game.QueryBound (player tail) (q + 3) :=
  fun _ _ _ _ ↦ rest _

variable {I : Public.Inputs Bool P} {leaf : Bool → Nat → P.PK}

theorem follows (fresh : Generated I leaf) (k : Nat) {s : Public.State Bool P}
    (start : Active I.initial leaf s.1) {a : Strategy Bool (Pair.Response P n)}
    (ok : Admissible a) : I.FollowsRoots k (roots I.initial leaf) s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih =>
    exact ⟨Active.admits (s := s) start ok.1,
      fun y ↦ ih y (Active.step fresh k start ok.1) (ok.2 y)⟩

theorem multi (k : Nat) {tail : Fork.Tail P n} (fresh : Generated I leaf)
    (ok : Policy tail) : I.Multi k (player tail) (roots I.initial leaf) := by
  refine ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ?_⟩⟩⟩
  simp only [Pair.create_step, Pair.add_step, Pair.deliver_step]
  exact follows fresh k ⟨_, rfl, joined I leaf⟩ (ok _)

theorem bounded (k : Nat) {tail : Fork.Tail P n} (fresh : Generated I leaf)
    (ok : Policy tail) (queries : Game.QueryBound (player tail) q) :
    I.Multi k (player tail) (fun p ↦ roots I.initial leaf p ∧ p.op ≤ q) :=
  (multi k fresh ok).bounded queries

variable (D : Data Bool Ω P n) (ω : Ω)

def personal (u : Bool) (i : Nat) : P.PK := (D.tape ω u i).key 0

theorem generated : Generated (D.publicInputs ω) (personal D ω) :=
  fun u i t ↦ Tree.plan_personal (K := D.keys ω) (τ := D.tape ω u i) t u

theorem real_multi (k : Nat) {tail : Fork.Tail P n} (ok : Policy tail) :
    (D.publicInputs ω).Multi k (player tail) (roots (D.initial ω) (personal D ω)) :=
  multi k (generated D ω) ok

theorem real_bounded (k : Nat) {tail : Fork.Tail P n} (ok : Policy tail)
    (queries : Game.QueryBound (player tail) q) :
    (D.publicInputs ω).Multi k (player tail)
      (fun p ↦ roots (D.initial ω) (personal D ω) p ∧ p.op ≤ q) :=
  (real_multi D ω k ok).bounded queries

theorem peer_bounded {initial : Bool → P.PK} {p : Public.Root Bool P}
    (valid : roots initial leaf p ∧ p.op ≤ q) :
    ∃ peer, p.tree.key (!p.author) = some peer ∧
      (peer = initial (!p.author) ∨ ∃ j : Fin q, 2 ≤ j.val ∧ j.val < p.op ∧
        peer = leaf (!p.author) j.val) := by
  obtain ⟨⟨_, _, peer, key, src⟩, le⟩ := valid
  refine ⟨peer, key, ?_⟩
  exact src.imp_right fun ⟨j, hj, lt, eq⟩ ↦ ⟨⟨j, lt.trans_le le⟩, hj, lt, eq⟩

end Proofs.BeeKEM.Security.Live.Series
