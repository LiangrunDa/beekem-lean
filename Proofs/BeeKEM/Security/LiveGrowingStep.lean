module

public import Proofs.BeeKEM.Security.LiveGrowingRun
public import Proofs.BeeKEM.Security.CostPathScope

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open Wave

variable {U : Type} {P : Suite} [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    {g : Public.Group U P} {u : U} {c e : Nat} (used : Finset (U × Nat))

theorem update (member : (g.tree u).Member u) :
    Run I k (some g, used) [.update u] (some (Round.post I g u), used) [.update u g.rank] := by
  apply Run.one <;> simp only [Public.Inputs.plain, Public.Inputs.process,
    Option.isSome_iff_exists.mpr member, ↓reduceIte] <;> rfl

def request (u : U) (c : Nat) : List (Request U) := [.update u, .challenge u c]

def receipt (u : U) (c e : Nat) : List (Query U) := [.update u e, .challenge u c e]

theorem query (member : (g.tree u).Member u) (cnt : g.count u + 1 = c)
    (free : (u, c) ∉ used) :
    Run I k (some g, used) (request u c) (some (Round.post I g u), insert (u,c) used)
      (receipt u c g.rank) := by
  subst c
  apply (update I k used member).append (rw := [.challenge u (g.count u + 1)])
    (qw := [.challenge u (g.count u + 1) g.rank])
  have idx : (Round.post I g u).index u (g.count u + 1) = some g.rank := g.index_new u _
  apply Run.one <;> simp only [Public.Inputs.plain, Public.fetch, Public.read, free, ↓reduceIte,
    Option.bind_some, Round.lookup, idx] <;> rfl

theorem other_count {x : U} (ne : x ≠ u) (msg : Message U P) :
    (g.publish u msg).count x = g.count x := by
  rw [Public.Group.count, Cost.Path.Scope.sent_publish, ite_eq_right ne]
  rfl

def spread (g : Public.Group U P) (e : Nat) (seen : e ∈ g.seen) :
    List U → Public.Group U P
  | [] => g
  | x :: xs => spread (g.receive x e seen) e seen xs

def deliveries (u : U) (c : Nat) (xs : List U) : List (Query U) := xs.map (.deliver u c)

namespace spread

variable {xs : List U} (he : e ∈ g.seen) (ys : List U)

theorem net : (spread g e he ys).net = g.net := by
  induction ys generalizing g with
  | nil => rfl
  | cons x xs ih => exact ih (g := g.receive x e he) he

theorem seen : (spread g e he ys).seen = g.seen := by
  induction ys generalizing g with
  | nil => rfl
  | cons x xs ih => exact ih (g := g.receive x e he) he

theorem rank : (spread g e he ys).rank = g.rank := congrArg nextId (seen he ys)

theorem count (a : U) : (spread g e he ys).count a = g.count a := by
  induction ys generalizing g with
  | nil => rfl
  | cons x xs ih => exact ih (g := g.receive x e he) he

theorem index (a : U) (c : Nat) : (spread g e he ys).index a c = g.index a c := by
  induction ys generalizing g with
  | nil => rfl
  | cons x xs ih => exact ih (g := g.receive x e he) he

theorem inbox (a : U) : (spread g e he ys).inbox a =
    if a ∈ ys then g.inbox a ∪ g.net.dag.atEvent e else g.inbox a := by
  induction ys generalizing g with
  | nil => simp [spread]
  | cons x xs ih =>
    rw [spread, ih (g := g.receive x e he) he]
    by_cases eq : a = x
    · subst a
      by_cases mem : x ∈ xs <;>
        simp [mem, Public.Group.receive, Public.Group.merge]
    · simp [Public.Group.receive, Public.Group.merge, eq]

theorem run (idx : g.index u c = some e) (distinct : xs.Nodup)
    (ready : ∀ x ∈ xs, g.ready x e = true) :
    Run I k (some g, used) (sendTo u c xs)
      (some (spread g e he xs), used) (deliveries u c xs) := by
  induction xs generalizing g with
  | nil => exact Run.nil I k _
  | cons x xs ih =>
    obtain ⟨fresh, ok⟩ := List.nodup_cons.mp distinct
    have current := ready x List.mem_cons_self
    let b := g.receive x e he
    have after (a : U) (ha : a ∈ xs) : b.ready a e = true := by
      have ne : a ≠ x := fun eq ↦ fresh (eq ▸ ha)
      have stays : b.inbox a = g.inbox a := ite_eq_right ne
      simpa only [Public.Group.ready, Public.Group.merge, Public.Group.invited, stays,
        show b.net = g.net from rfl] using
        ready a (List.mem_cons_of_mem _ ha)
    have step : (I.plain k (some g, used) (.deliver u c x)).state = (some b, used) := by
      simp only [Public.Inputs.plain, Public.Inputs.process, Public.Group.deliver, idx,
        ↓reduceDIte, he, current, ↓reduceIte]
      rfl
    exact Run.cons step rfl (ih (g := b) he idx ok after)

end spread

end Proofs.BeeKEM.Security.Live.Growing
