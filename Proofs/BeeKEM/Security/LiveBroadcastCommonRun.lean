module

public import Proofs.BeeKEM.Security.LiveBroadcastCommon

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Adaptive Adaptive.Continuation

variable {n : Nat} [DecidableEq U] {a b : U} {xs us : List U}
    (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool)

theorem window_has (read : Choice U P n) (c : U → Nat) (tree : Tree U P)
    (g : Public.Group U P) (e j : Nat) (hs : List (Response U P n)) (d : Nat) (lt : d < us.length)
    (ask : ∀ ys, read us[d] (c us[d]) ys = true) :
    let qs := (window I out t w (fun _ ↦ false) read c tree g e j hs us).1
    Query.challenge us[d] (c us[d]) (e+d) ∈ qs ∧ Query.update us[d] (e+d) ∈ qs := by
  induction us generalizing g e j hs d with
  | nil => contradiction
  | cons u us ih =>
    cases d with
    | zero =>
      have yes : ∀ ys, read u (c u) ys = true := ask
      simp only [window, yes, Bool.or_true, ↓reduceIte]
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
    | succ d =>
      dsimp only [window]
      rw [show e + (d + 1) = e + 1 + d by omega]
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih _ (e+1) _ _ d
        (Nat.lt_of_succ_lt_succ lt) ask).1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih _ (e+1) _ _ d
        (Nat.lt_of_succ_lt_succ lt) ask).2)⟩

theorem prefix_log (read : Choice U P n) (tail : Wave.Tail U P n)
    (rs : List (Request U)) (hs : List (Response U P n)) :
    let plan := execute (fun _ ↦ false) read tail rs hs
    let head := online I k out t w (fun _ ↦ false) read (none, ∅) 0 hs rs
    let tr := ((I.script k (none, ∅) 0 id plan).fill out).eval (Controller.schedule w t)
    record I k (none, ∅) head.1 ⊆ tr.log := by
  intro plan head tr
  let qs := record I k (none, ∅) head.1
  obtain ⟨z, found⟩ := I.script_range k out (Controller.schedule w t)
    (feed I k (none, ∅) head.1) (0 + challengeCount qs) (fun tr ↦ id (prepend qs tr)) (tail head.2)
  have eq : tr = prepend qs z :=
    (serial I k out t w id read tail (none, ∅) 0 hs rs).trans found
  rw [eq]
  exact List.subset_append_left _ _

variable {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n) (x : Ω)
    (p : Nat) (watch : Watch) (s : Rules U P n) (good : (a :: b :: xs).Nodup)

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length
local notation "ctr" => counter a (target p xs.length)

include good

theorem asked (d : Nat) (lt : d < (us).length)
    (ask : ∀ ys, s.read (us)[d] (ctr (us)[d]) ys = true) :
    let tr := (D.derived f).game.run (Continuation.player a b xs p watch s) k w (x,t)
    Query.challenge (us)[d] (ctr (us)[d]) (e+d) ∈ tr.log ∧ Query.update (us)[d] (e+d) ∈ tr.log := by
  let I := D.publicInputs x
  let result := output D f x
  obtain ⟨g, _, _, pre, _⟩ := observed_initial p I k result t w (fun _ ↦ false) s.read watch good
  have sub := prefix_log I k result t w s.read s.tail (Adaptive.initial a b xs p watch)
    [.inl (.ready I.initial)]
  dsimp only at sub
  rw [pre.log] at sub
  have mem := window_has I result t w s.read ctr (g.net.materialize g.seen) g e 0
    (start I k result t w a b xs p watch) d lt ask
  intro tr
  change _ ∈ (Public.visible tr).log ∧ _ ∈ (Public.visible tr).log
  unfold tr
  rw [D.derived_tree]
  exact ⟨sub (List.mem_append_right _ (List.mem_append_left _ mem.1)),
    sub (List.mem_append_right _ (List.mem_append_left _ mem.2))⟩
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
