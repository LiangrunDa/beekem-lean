module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierPlayers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (D : Data U Ω P n) (R : Finset U)

private def isolated (s : Live.State U Ω P) :=
  ∀ x, x ∉ insert (D.sample s).net.creator R → s.inbox x = ∅

private theorem publish {seed : Ω} {g : Group U P}
    (old : isolated D R ⟨seed,some g⟩) (a : Action U P) (legal : a.Enabled (g.tree a.author)) :
    isolated D R ⟨seed,some (g.publish a legal)⟩ := by
  have owner : a.author ∈ insert g.whole.net.creator R := by
    by_contra ne
    have blank : g.inbox a.author = ∅ := old a.author ne
    have member : (g.tree a.author).Member a.author := by
      cases a with
      | add | remove => exact legal.1
      | update => exact legal
    have diff : a.author ≠ g.whole.net.creator := fun eq ↦ ne (Finset.mem_insert.mpr (.inl eq))
    simp [Group.tree,blank,Tree.Member,Tree.createGroup,Tree.key,diff] at member
  intro x ne
  change x ∉ insert g.whole.net.creator R at ne
  change g.advance a x = ∅
  rw [Group.advance,ite_eq_right (fun eq : x = a.author ↦ ne (eq.symm ▸ owner))]
  exact old x ne

private theorem step (k : Nat) {s : Live.State U Ω P} (old : isolated D R s) (r : Request U)
    (skip : ∀ a c x, r = .deliver a c x → x ∈ R) :
    isolated D R (D.transition k s r).answer.state := by
  rcases s with ⟨seed,_|g⟩
  · cases r with
    | create u others =>
      cases others
      · exact fun _ _ ↦ rfl
      · exact old
    | _ => exact old
  cases r with
  | create _ others => cases others <;> exact old
  | deliver a c x =>
    have allowed := skip a c x rfl
    erw [Data.transition,Data.deliver]
    split
    · exact old
    split
    · intro u ne
      have diff : u ≠ x := fun eq ↦ ne (Finset.mem_insert_of_mem (eq.symm ▸ allowed))
      change g.merge x _ u = ∅
      rw [Group.merge,ite_eq_right diff]
      exact old u ne
    exact old
  | add | remove | update =>
    erw [Data.transition,Data.issue]
    split
    · exact publish D R old _ _
    · exact old
  | _ => exact old

private theorem execute (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (j : Nat) (st : Archive.Machine U Ω P) (a : Strategy U (Archive.Response U P n))
    (old : isolated D R st.1.1)
    (skip : ∀ u c x, Query.deliver u c x ∈
      (D.controller.source.game.execute k ω w j st a).log → x ∈ R) :
    let last := (D.controller.source.game.finish k ω w j st a).1.1
    isolated D R last ∧ ∀ x s, Query.compromise x s ∈
      (D.controller.source.game.execute k ω w j st a).log → s ⊆ last.inbox x := by
  induction a generalizing j st with
  | stop => exact ⟨old,fun _ _ h ↦ by contradiction⟩
  | ask r next ih =>
    let ans := Archive.answerAt D k ω w j st r
    have no : ∀ u c x, r = .deliver u c x → x ∈ R := by
      rintro u c x rfl
      exact skip u c x List.mem_cons_self
    have same : ans.state.1.1 = (D.transition k st.1.1 r).answer.state := by
      unfold ans Archive.answerAt
      cases r with
      | challenge => cases w j <;> rfl
      | _ => rfl
    have now : isolated D R ans.state.1.1 := same.symm ▸ step D R k old r no
    obtain ⟨only,sub⟩ := ih ans.reply (j+r.cost) ans.state now
      (fun u c x h ↦ skip u c x (List.mem_cons_of_mem _ h))
    refine ⟨only,?_⟩
    intro x s h
    rcases List.mem_cons.mp h with head|tail
    · obtain ⟨_,rfl⟩ := Archive.compromise_result D k ω w j st head
      exact (D.finish_progress k ω w j st (.ask r next)).inbox x
    exact sub x s tail

private theorem trace (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (B : Game.Player U (Archive.Response U P n))
    (skip : ∀ a c x, Query.deliver a c x ∈ (D.controller.source.game.run B k w ω).log → x ∈ R) :
    let v := D.controller.final B k w ω
    (∀ j ∈ v.seen, (v.ops j).author ∈ insert v.net.creator R) ∧
      (∀ x s, Query.compromise x s ∈ (D.controller.source.game.run B k w ω).log →
        s.Nonempty → x ∈ insert v.net.creator R) := by
  let start := D.controller.source.game.init k ω
  let last := (D.controller.source.game.finish k ω w 0 start.1 (B start.2)).1.1
  obtain ⟨only,sub⟩ := execute D R k ω w 0 start.1 (B start.2) (fun _ _ ↦ rfl) skip
  have member (x : U) (h : (last.inbox x).Nonempty) : x ∈ insert (D.sample last).net.creator R :=
    by_contra fun ne ↦ h.ne_empty (only x ne)
  refine ⟨?_,fun x s leak seen ↦ member x (seen.mono (sub x s leak))⟩
  intro j hj
  apply member
  refine ⟨j,?_⟩
  change j ∈ (D.sample last).seen at hj
  change j ∈ last.inbox ((D.sample last).ops j).author
  rcases last with ⟨_,_|g⟩
  · exact (Finset.notMem_empty _ hj).elim
  exact g.mine j hj

theorem recipients {m q h k : Nat} {p : 0 < h} {t : Transcript (User m)}
    (run : Replay.RealLog q p k t) (R : Finset (User m))
    (allowed : ∀ a c x, Query.deliver a c x ∈ t.log → x ∈ R) :
    ∃ (P : Suite) (v : BeeKEM.Sample (User m) P), Roster.Aligned v t.dag t.log ∧
      Proximity.Authored v.net v.ops v.seen ∧
      (∀ j ∈ v.seen, (v.ops j).author ∈ insert v.net.creator R) ∧
      (∀ x s, Query.compromise x s ∈ t.log → s.Nonempty → x ∈ insert v.net.creator R) := by
  cases run with
  | mk K e f x y w B _ _ _ =>
    let D := generate m q h p K e
    refine ⟨_,D.derivedFinal f B k w (x,y),Roster.aligned_derived D k (x,y) w B f,
      ProximityLog.derived D k (x,y) w B f,?_⟩
    change ∀ a c b, Query.deliver a c b ∈
      ((D.derived f).game.run B k w (x,y)).log → b ∈ R at allowed
    rw [Data.adapt_run] at allowed
    simp only [Public.visible,Data.adapt_run,Data.adapt_final]
    exact trace D R k (x,y) w _ allowed

theorem solo {m q h k : Nat} {p : 0 < h} {t : Transcript (User m)}
    (run : Replay.RealLog q p k t)
    (none : ∀ (a : User m) c x, Query.deliver a c x ∉ t.log) :
    ∃ (P : Suite) (v : BeeKEM.Sample (User m) P), Roster.Aligned v t.dag t.log ∧
      Proximity.Authored v.net v.ops v.seen ∧
      (∀ j ∈ v.seen, (v.ops j).author = v.net.creator) ∧
      (∀ x s, Query.compromise x s ∈ t.log → s.Nonempty → x = v.net.creator) := by
  simpa using recipients run ∅ (fun a c x mem ↦ (none a c x mem).elim)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
