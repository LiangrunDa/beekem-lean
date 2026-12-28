module

public import Proofs.BeeKEM.Security.LiveAdaptiveReaddPlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Readd

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Wave.Return (back removed restored)
open Individual (head)

variable {n : Nat} [DecidableEq U] {a b : U} {xs : List U} {g d : Public.Group U P}
    (I : Public.Inputs U P) (k : Nat) (r : Nat)

def final (a b : U) (d : Public.Group U P) := rotate I (back I b a d) a r

def cycle (a b : U) (d : Public.Group U P) : List (Query U) :=
  let rem := removed b a d
  [.remove b a d.rank, .add b a rem.rank, .deliver b (rem.count b+1) a]

def log (a b : U) (d : Public.Group U P) : List (Query U) :=
  cycle a b d ++ (turns a (back I b a d).rank r ++ [.compromise a ((final I r a b d).inbox a)])

def early (a b : U) (d : Public.Group U P) : List (Response U P n) :=
  let rem := removed b a d
  let added := restored I b a d
  [.inl (.published (d.count b+1) (rem.entry d.rank)),
    .inl (.published (rem.count b+1) (added.entry rem.rank)), .inl (.delivered rem.rank)]

variable (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)
    (used : Finset (U × Nat)) (j : Nat) (judge : Round.Judge U P n) (paired : Pair b a d)
include paired

theorem late_run : Run I k (some (back I b a d), used) (requests a r)
    (some (final I r a b d), used)
    (turns a (back I b a d).rank r ++ [.compromise a ((final I r a b d).inbox a)]) :=
  (Rejoin.Active.rotations I k used (active I paired) List.mem_cons_self r).append (Run.one rfl rfl)

theorem tail_eval {T : Type} (save : Transcript U → T) (hs : List (Response U P n)) :
    let after := responses I k out t w (some (back I b a d), used) j (requests a r)
    let replies := hs ++ early I a b d ++ after
    ((I.script k (some d, used) j save (tail a b r judge hs)).fill out).eval
      (Controller.schedule w t) =
      save ⟨(final I r a b d).net.dag, log I r a b d, judge replies, false⟩ := by
  have trace := late_run I k r used paired
  simp only [tail, Public.Inputs.script, paired.remove_step I k used, paired.add_step I k used,
    paired.receive_step I k used, Public.reading, Request.cost, Nat.add_zero]
  rw [Growing.eval, trace.state, trace.log]
  rfl

omit paired

theorem pair_of_timeline {p : Nat} (h : Timeline I a b xs p g d) : Pair b a d := by
  have ne : a ≠ b := fun eq ↦ (List.nodup_cons.mp h.prepared.distinct).1 (by simp [eq])
  have first : a ∈ a :: b :: xs := List.mem_cons_self
  have next : b ∈ a :: b :: xs := List.mem_cons_of_mem _ List.mem_cons_self
  exact ⟨ne, h.joined.synced _ next, h.joined.synced _ first,
    h.joined.active.active next h.joined.active.base (Finset.Subset.refl _),
    h.joined.active.active first h.joined.active.base (Finset.Subset.refl _)⟩

def front (a b : U) (xs : List U) (p : Nat) (watch : Watch) :=
  let us := a :: b :: xs
  let e := target p xs.length
  head a b xs p watch (records (counter a e) e us)

def history (a b : U) (xs : List U) (p : Nat) (watch : Watch) (g d : Public.Group U P) :=
  let us := a :: b :: xs
  let e := target p xs.length
  let pair := round I k out t w (fun _ ↦ false) (fun _ _ _ ↦ true) a b xs p watch g
  let prefixLog := front a b xs p watch
  let spentBefore := spent (counter a e) us
  start I k out t w a b xs p watch ++ pair.2 ++ receipts us (us.zipIdx e) ++
    early I a b d ++ responses I k out t w (some (back I b a d), spentBefore)
      (challengeCount prefixLog) (requests a r)

theorem observed (p : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup) :
    let A := Continuation.player a b xs p watch (rules a b r judge)
    ∃ g d, Timeline I a b xs p g d ∧
      ((I.tree A k).fill out).eval (Controller.schedule w t) =
        ⟨(final I r a b d).net.dag, front a b xs p watch ++ log I r a b d,
          judge (history I k r out t w a b xs p watch g d), false⟩ := by
  let us := a :: b :: xs
  let e := target p xs.length
  let c := counter a e
  let read : Choice U P n := fun _ _ _ ↦ true
  obtain ⟨g, d, h, trace, seen⟩ := observed_initial p I k out t w (fun _ ↦ false) read watch good
  have all : (round I k out t w (fun _ ↦ false) read a b xs p watch g).1 = records c e us :=
    Individual.full I out t w c _ g e _ _ us
  rw [all] at trace
  refine ⟨g, d, h, ?_⟩
  rw [Public.Inputs.tree, Continuation.player, serial]
  erw [trace.state, trace.log, seen, Nat.zero_add]
  exact tail_eval I k r out t w (spent c us) (challengeCount (front a b xs p watch)) judge
    (pair_of_timeline I h) (prepend (front a b xs p watch)) _

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Readd
