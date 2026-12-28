module

public import Proofs.BeeKEM.Security.LiveBroadcastFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat} [DecidableEq U] {a b : U} {c : U → Nat} {xs us : List U}
    {v : View} {e i : Nat} {g : Public.Group U P} {rows : List (U × Nat)}
    {used : Finset (U × Nat)} {tree : Tree U P}
    (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool)

def answers (c : U → Nat) (tree : Tree U P) (g : Public.Group U P)
    (e j : Nat) : List U → List (Response U P n)
  | [] => []
  | u :: us => .inl (.published (c u) (Round.entry I g u)) ::
      .inr (some (returned out t w j u e tree)) ::
      answers c tree (Round.post I g u) (e+1) (j+1) us

def readResult : Response U P n → Option (Bits n)
  | .inr value => value
  | .inl _ => none

theorem read_item (c : U → Nat) (tree : Tree U P) (g : Public.Group U P)
    (e j : Nat) {i : Nat} (lt : i < us.length) :
    ((answers I out t w c tree g e j us).filterMap readResult)[i]? =
      some (returned out t w (j+i) us[i] (e+i) tree) := by
  induction us generalizing g e j i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => simp [answers, List.filterMap_cons, readResult]
    | succ i =>
      have prev : i < xs.length := Nat.lt_of_succ_lt_succ lt
      simpa [answers, List.filterMap_cons, readResult, Nat.add_assoc, Nat.add_comm 1] using
        ih (Round.post I g x) (e+1) (j+1) prev

theorem sent_responses (j : Nat) (wait : Round.Waiting v tree g used us)
    (counter : ∀ u ∈ us, g.count u + 1 = c u) :
    responses I k out t w (some g, used) j (send c us) =
      answers I out t w c tree g g.rank j us := by
  induction us generalizing g used j with
  | nil => rfl
  | cons u us ih =>
    have cnt (x : U) (mem : x ∈ us) : (Round.post I g u).count x + 1 = c x := by
      have ne : x ≠ u := fun eq ↦ (List.nodup_cons.mp wait.distinct).1 (eq ▸ mem)
      exact (congrArg Nat.succ (other_count ne (Round.message I g u))).trans
        (counter x (List.mem_cons_of_mem _ mem))
    have step := ih (j+1) (wait.next I) cnt
    have rank : (Round.post I g u).rank = g.rank+1 := nextId_insert _
    have eq : send c (u :: us) = .update u :: .challenge u (c u) :: send c us := rfl
    rw [eq, ← counter u List.mem_cons_self, answers, ← counter u List.mem_cons_self]
    simp only [responses, wait.publish I k, wait.challenge I k, Request.cost, Nat.add_zero,
      Public.responseAt, Sum.map_inl, Sum.map_inr, Option.map_some, id_eq, Round.address,
      wait.prior u List.mem_cons_self, step, rank]
    rfl

def receipts (us : List U) (rows : List (U × Nat)) : List (Response U P n) :=
  rows.flatMap fun (u,i) ↦ List.replicate (us.erase u).length (.inl (.delivered i))

theorem spread_responses (used : Finset (U × Nat)) (j : Nat) (seen : i ∈ g.seen)
    (idx : g.index a e = some i) (distinct : xs.Nodup)
    (ready : ∀ x ∈ xs, g.ready x i = true) :
    responses I k out t w (some g, used) j (sendTo a e xs) =
      List.replicate xs.length (.inl (.delivered i)) := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh, ok⟩ := List.nodup_cons.mp distinct
    have current := ready x List.mem_cons_self
    let d := g.receive x i seen
    have after (a : U) (ha : a ∈ xs) : d.ready a i = true := by
      have ne : a ≠ x := fun eq ↦ fresh (eq ▸ ha)
      have stays : d.inbox a = g.inbox a := ite_eq_right ne
      simpa only [Public.Group.ready, Public.Group.merge, Public.Group.invited, stays,
        show d.net = g.net from rfl] using ready a (List.mem_cons_of_mem _ ha)
    have step : I.plain k (some g, used) (.deliver a e x) =
        ⟨(some d, used), .inl (.delivered i), i, d.inbox x, false⟩ := by
      simp only [Public.Inputs.plain, Public.Inputs.process, Public.Group.deliver, idx,
        ↓reduceDIte, seen, current, ↓reduceIte]
      rfl
    rw [sendTo, List.map_cons, responses, step, List.length_cons, List.replicate_succ]
    exact congrArg (List.cons _) (ih (g := d) seen idx ok after)

theorem relay_responses (used : Finset (U × Nat)) (j : Nat)
    (good : us.Nodup) (active : Rejoin.Active v us g)
    (unique : (rows.map Prod.snd).Nodup)
    (pending : ∀ u i, (u,i) ∈ rows → Pending v c u i g) :
    responses I k out t w (some g, used) j (relay us c rows) = receipts us rows := by
  induction rows generalizing g j with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨u, i⟩ := row
    have p := pending u i List.mem_cons_self
    have ready (x : U) (mem : x ∈ us.erase u) : g.ready x i = true := by
      obtain ⟨ne, inside⟩ := good.mem_erase_iff.mp mem
      exact active.ready inside p.mem p.prior (p.absent _ ne)
    let ys := us.erase u
    let d := spread g i p.mem ys
    have first := spread.run I k used p.mem p.index (good.erase _) ready
    rw [List.map_cons, List.nodup_cons] at unique
    have rest (x : U) (l : Nat) (hit : (x,l) ∈ rows) : Pending v c x l d := by
      have ne : l ≠ i := fun eq ↦ unique.1 (List.mem_map.mpr ⟨(x,l), hit, eq⟩)
      exact (pending x l (List.mem_cons_of_mem _ hit)).independent p ne ys
    change responses I k out t w _ _ (sendTo u (c u) ys ++ relay us c rows) =
      List.replicate ys.length (.inl (.delivered i)) ++ receipts us rows
    rw [responses_split, first.state, spread_responses _ _ _ _ _ _ _ p.mem p.index
      (good.erase _) ready, ih _ (active.spread p.mem ys) unique.2 rest]

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast
