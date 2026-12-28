module

public import Proofs.BeeKEM.Security.LiveForkChoices
public import Proofs.BeeKEM.Security.TwoDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

variable {P : Suite}

def layout (a b : P.PK) (inner top : List (Version P)) : Tree Bool P :=
  .node (.node (.leaf false a) (.leaf true b) inner) (.node .empty .empty []) top

def Shape (t : Tree Bool P) : Prop :=
  ∃ a b inner top, t = layout a b inner top

variable {t : Tree Bool P} {u : Bool} {q : P.PK} {K : Keys P} {τ : Tape P}

theorem Shape.depth (h : Shape t) : t.depth = 2 := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

theorem Shape.member (h : Shape t) (x : Bool) : t.Member x := by
  obtain ⟨a, b, _, _, rfl⟩ := h
  cases x
  · exact ⟨a, rfl⟩
  · exact ⟨b, rfl⟩

theorem Shape.perfect (h : Shape t) : t.Perfect := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  simp [layout, Tree.Perfect, Tree.depth]

def plan (K : Keys P) (τ : Tape P) (q : P.PK) : Plan P :=
  ((⟨⟨τ.key 0, []⟩, []⟩ : Plan P).extend K τ 1 [q]).extend K τ 2 []

theorem plan_eq (shape : Shape t) (other : t.key (!u) = some q) :
    t.plan K u τ = plan K τ q := by
  obtain ⟨a, b, inner, top, rfl⟩ := shape
  cases u
  · change some b = some q at other
    rw [← Option.some.inj other]
    rfl
  · change some a = some q at other
    rw [← Option.some.inj other]
    rfl

theorem plan_congr {r : Tree Bool P} (ht : Shape t) (hr : Shape r)
    (peer : t.key (!u) = r.key (!u)) : t.plan K u τ = r.plan K u τ := by
  obtain ⟨p, hp⟩ := hr.member (!u)
  rw [plan_eq ht (peer.trans hp), plan_eq hr hp]

def direct (leaf inner top : P.PK × P.SK) (dummy peer : P.PK) (low high : P.Coins) : Plan P :=
  let encrypt (sender : P.PK × P.SK) (parent : P.PK × P.SK) (recipient : P.PK)
      (coins : P.Coins) : Trial P := ⟨P.share recipient sender.2, parent.2, coins⟩
  let a := encrypt leaf inner peer low
  let b := encrypt inner top dummy high
  let lower : Version P :=
    ⟨inner.1, leaf.1, [(peer, P.enc a.key a.msg a.coins)]⟩
  let upper : Version P :=
    ⟨top.1, inner.1, [(dummy, P.enc b.key b.msg b.coins)]⟩
  ⟨⟨leaf.1, [upper, lower]⟩, [b, a]⟩

def freshPair (K : Keys P) (τ : Tape P) (j : Nat) : P.PK × P.SK :=
  (τ.key j, K.sk (τ.key j))

theorem direct_eq (K : Keys P) (τ : Tape P) (q : P.PK) :
    direct (freshPair K τ 0) (freshPair K τ 1) (freshPair K τ 2)
      (τ.dummy 2) q (τ.coins 1 q) (τ.coins 2 (τ.dummy 2)) = plan K τ q := rfl

theorem direct_plan (shape : Shape t) (other : t.key (!u) = some q) :
    t.plan K u τ =
      direct (freshPair K τ 0) (freshPair K τ 1) (freshPair K τ 2)
        (τ.dummy 2) q (τ.coins 1 q) (τ.coins 2 (τ.dummy 2)) :=
  (plan_eq shape other).trans (direct_eq K τ q).symm

theorem two_plan {x : Two.Draw P} (valid : Two.Valid K x) :
    plan K (Two.tape x) (Two.peer x) = ⟨Two.publicPatch x, [Two.upperTrial x, Two.lowerTrial x]⟩ := by
  let a : Bool → P.PK := fun _ ↦ Two.peer x
  have shape : Shape (Two.group (P := P) a) := ⟨_, _, [], [], rfl⟩
  have key : (Two.group (P := P) a).key (!false) = some (Two.peer x) := rfl
  exact (plan_eq shape key).symm.trans (Two.plan_eq false a rfl valid)

theorem two_plan_eq {x : Two.Draw P} (valid : Two.Valid K x) (shape : Shape t)
    (other : t.key (!u) = some (Two.peer x)) :
    t.plan K u (Two.tape x) = ⟨Two.publicPatch x, [Two.upperTrial x, Two.lowerTrial x]⟩ :=
  (plan_eq shape other).trans (two_plan valid)

end Proofs.BeeKEM.Security.Live.Series
