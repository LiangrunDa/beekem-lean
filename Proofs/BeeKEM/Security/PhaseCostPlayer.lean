module

public import Proofs.BeeKEM.Security.PhaseCostActor
public import Proofs.BeeKEM.Security.PhasePlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Meter

open IdealSecret
open Wide.Select.Meter (Actor)

variable {U σ : Type} {P : Suite} {n lo q u : Nat} (k hi : Nat) (p : Fin lo → Bits n)

def link : Link U P n where
  send j r := ⟨Phase.send lo hi j r,8⟩
  respond j r a := ⟨Phase.respond p j r a,9⟩

theorem link_steps : (link (U := U) (P := P) hi p).Within 9 :=
  ⟨fun _ _ ↦ Nat.le_succ _,fun _ _ _ ↦ le_rfl⟩

variable [DecidableEq U] (A : Actor U (Answer U P n) σ)

def wrap : Actor U (Answer U P n) (State U P σ) := compose k (link hi p) A

theorem decision (v : σ) (g : Seen U P) (qs : List (Query U)) (j : Nat) :
    ((wrap k hi p A).move (pack v g qs j)).value =
      match (A.move v).value with
      | .inl b => .inl (b && (Cost.check (Public.graph (g,∅)) k qs.reverse).value)
      | .inr r => .inr (Phase.send lo hi j r) := by
  simp only [wrap,compose,action,pack]
  cases (A.move v).value <;> simp only [finish,store_graph,link]

theorem reply (v : σ) (g : Seen U P) (qs : List (Query U)) (j : Nat)
    (r : Request U) (ask : (A.move v).value = .inr r) (a : Answer U P n) :
    ((wrap k hi p A).resume (pack v g qs j) a).value =
      pack (A.resume v (Phase.respond p j r a)).value
        (Phase.advance g r a) (Phase.record g r a :: qs) (j+r.cost) := by
  rw [wrap,answered k (link hi p) A _ (r := r) ask,step_value]
  rfl

theorem compiled (d : Nat) (v : σ) (g : Seen U P) (qs : List (Query U)) (j : Nat) :
    (wrap k hi p A).compile d (pack v g qs j) =
      Phase.wrap k hi p g qs j (A.compile d v) := by
  induction d generalizing v g qs j with
  | zero =>
    rw [Actor.compile,Actor.compile,decision]
    cases (A.move v).value <;> rfl
  | succ d ih =>
    rw [Actor.compile,Actor.compile,decision]
    cases eq : (A.move v).value with
    | inl b => rfl
    | inr req =>
      simp only [Phase.wrap]
      congr 1
      funext a
      rw [reply k hi p A _ _ _ _ req eq,ih]

theorem player (d : Nat) :
    (wrap k hi p A).player d = Phase.player k hi p (A.player d) :=
  funext fun y ↦ compiled k hi p A d (A.boot y).value none [] 0

theorem within (cheap : A.Within q u) :
    (wrap k hi p A).Within q (price q u 9) :=
  bounded k (link hi p) A cheap (link_steps hi p)

end Proofs.BeeKEM.Security.Live.Phase.Meter
