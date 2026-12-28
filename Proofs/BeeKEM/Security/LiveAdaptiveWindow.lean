module

public import Proofs.BeeKEM.Security.LiveAdaptiveBranches

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable [DecidableEq U] {a b : U} {xs : List U} {p r k : Nat}
    {I : Public.Inputs U P} {g d : Public.Group U P} {watch : Watch}
    {lock : U → Bool} {qs : List (Query U)}

section

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length
local notation "z" => rolled I r d (us)

theorem changed_window (h : Timeline I a b xs p g d)
    (edits : Changes lock (log a b xs p r watch (z)) qs) :
    BeePred (z).net.dag k qs ↔ challengeCount qs = 0 ∨ 0 < k ∧ k ≤ r := by
  constructor
  · intro pred
    by_cases any : ∃ u c i, Query.challenge u c i ∈ qs
    · right
      obtain ⟨u, c, i, hit⟩ := any
      have asked := (entries h.prepared.distinct (edits.original hit)).1
      have le := (List.mem_zipIdx asked).1
      have up : Query.update u i ∈ qs := edits.update.mpr (sent asked).2
      have leak : Query.compromise a ((z).inbox a) ∈ qs := edits.exposed.mpr (exposed List.mem_cons_self)
      have got := h.all_seen r asked List.mem_cons_self
      obtain ⟨o, ho, above⟩ := ctou_covers (g := (z).net.dag) got ⟨_, up⟩
      have classified := pred.classify hit leak ho
      obtain ⟨pos, _, chain, first, last⟩ := classified.1.mp
        ((Finset.mem_insert.mp above).resolve_left classified.2.2.2)
      have enough := chain.many_after ((z).localClosed a) (ctou_seen ho).1 pos last first
      obtain ⟨lo, done, _⟩ := h.rotated r (x := a) List.mem_cons_self watch
      have sub : ((rotations qs ((z).inbox a) a).filter (i < ·)) ⊆ Finset.Ico lo (lo+r) := by
        intro number mem
        obtain ⟨rot, gt⟩ := Finset.mem_filter.mp mem
        obtain ⟨inbox, byA⟩ := mem_rotations.mp rot
        rw [done.window.view] at inbox
        refine (Finset.mem_union.mp inbox).resolve_left fun hd ↦ ?_
        have small : number < d.rank := lt_nextId hd
        rw [h.joined.rank] at small
        rcases entries h.prepared.distinct (edits.update.mp byA) with
          ⟨_, early⟩ | wave | later
        · unfold target at le; omega
        · rw [List.zipIdx_cons, List.mem_cons] at wave
          rcases wave with eq | tail
          · have same := (Prod.mk.inj eq).2
            omega
          · have inside : a ∈ b :: xs := by
              simpa using List.mem_map_of_mem (f := Prod.fst) tail
            exact (List.nodup_cons.mp h.prepared.distinct).1 inside
        · exact small.not_ge later
      exact ⟨pos, by simpa using enough.trans (Finset.card_le_card sub)⟩
    · left
      apply List.countP_eq_zero.mpr
      intro item mem
      cases item with
      | challenge u c i => exact (any ⟨u, c, i, mem⟩).elim
      | _ => exact Bool.false_ne_true
  · rintro (zero | enough)
    · intro u c i hit
      exact (List.countP_eq_zero.mp zero _ hit rfl).elim
    · exact edits.safe (h.safe enough.1 enough.2)

end

variable {n h : Nat} (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)

theorem window_edits (I : Public.Inputs U P) (lock : U → Bool) (read : Choice U P n)
    (c : U → Nat) (tree : Tree U P) (g : Public.Group U P) (e j : Nat)
    (hs : List (Response U P n)) (members : List U) :
    List.Forall₂ (Edit lock) (records c e members)
      (window I out t w lock read c tree g e j hs members).1 := by
  induction members generalizing g e j hs with
  | nil => exact .nil
  | cons u members ih =>
    rw [show records c e (u :: members) =
        .update u e :: .challenge u (c u) e :: records c (e+1) members from rfl, window]
    refine .cons (.same _) (.cons ?_ (ih _ _ _ _))
    split
    · exact .same _
    · rename_i no
      exact .opened _ _ _ (by simp at no; exact no.1)

def collected (I : Public.Inputs U P) (k : Nat) (a b : U) (xs : List U) (p : Nat)
    (watch : Watch) (s : Decisions U P n h) (g : Public.Group U P) :=
  let pair := round I k out t w s.lock s.read a b xs p watch g
  start I k out t w a b xs p watch ++ pair.2 ++
    receipts (a :: b :: xs) ((a :: b :: xs).zipIdx (target p xs.length))

theorem report_window (ok : Timeline I a b xs p g d) (s : Decisions U P n h) :
    let past := collected out t w I k a b xs p watch s g
    let tr := report I k out t w a b xs p watch s g d
    BeePred tr.dag k tr.log ↔ challengeCount tr.log = 0 ∨ 0 < k ∧ k ≤ (s.rotations past).val := by
  intro past tr
  have base (xs : List (Query U)) : List.Forall₂ (Edit s.lock) xs xs :=
    List.forall₂_same.mpr (fun _ _ ↦ .same _)
  apply changed_window (r := (s.rotations past).val) (watch := watch) (lock := s.lock) ok
  unfold tr report
  dsimp only
  rw [log, sessionLog, List.append_assoc _ (moveLog ..)]
  exact ⟨List.rel_append (List.rel_append (base _)
    (List.rel_append (window_edits out t w I s.lock s.read _ _ g _ _ _ _) (base _))) (base _)⟩

variable {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n) (x : Ω)
    (good : (a :: b :: xs).Nodup) (s : Decisions U P n h)

include good

theorem derived_window (k p : Nat) (watch : Watch) :
    let J := D.publicInputs x
    let tr := (D.derived f).game.run (player a b xs p watch s) k w (x,t)
    ∃ g d, Timeline J a b xs p g d ∧
      let prior := collected (output D f x) t w J k a b xs p watch s g
      BeePred tr.dag k tr.log ↔ challengeCount tr.log = 0 ∨ 0 < k ∧ k ≤ (s.rotations prior).val := by
  intro J tr
  obtain ⟨g, d, ok, eq⟩ := derived_report D f k w x t p watch good s
  refine ⟨g, d, ok, ?_⟩
  intro prior
  change BeePred (Public.visible tr).dag k (Public.visible tr).log ↔
    challengeCount (Public.visible tr).log = 0 ∨ 0 < k ∧ k ≤ (s.rotations prior).val
  rw [show Public.visible tr = _ from eq]
  exact report_window _ _ _ ok s

theorem original_window (k p : Nat) (watch : Watch) :
    let J := D.publicInputs x
    let tr := D.controller.source.game.run (player a b xs p watch s) k w (x,t)
    ∃ g d, Timeline J a b xs p g d ∧
      let prior := collected (D.rootOutput x) t w J k a b xs p watch s g
      BeePred tr.dag k tr.log ↔ challengeCount tr.log = 0 ∨ 0 < k ∧ k ≤ (s.rotations prior).val := by
  rw [← D.original]
  exact derived_window t w D Data.unchanged x good s k p watch

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
