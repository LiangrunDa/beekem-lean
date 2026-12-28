module

public import Proofs.BeeKEM.Security.FrontierDelivery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open IdealSecret SingleChallenge

def delivery {U : Type} : Query U → Bool
  | .deliver .. => true
  | _ => false

namespace Serial

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n d : Nat} {g : Group U P}

private def chain (v : BeeKEM.Sample U P) (x : U) (s : View) :=
  ∀ j ∈ s, ∀ l ∈ s, j < l →
    j ∈ v.net.dag.past l ∧ ((v.ops j).author = x → (v.ops l).author = x)

private def ready (g : Group U P) (d : Nat) :=
  (∀ x, chain g.whole x (g.inbox x)) ∧
  (0 < d → ∀ x, x ≠ g.whole.net.creator → g.inbox x = ∅)

private def good (s : Live.State U Ω P) (d : Nat) :=
  s.group.elim True (fun g ↦ ready g d)

private theorem publish (old : ready g d) (a : Action U P) (legal : a.Enabled (g.tree a.author)) :
    ready (g.publish a legal) d := by
  constructor
  · intro x j hj l hl lt
    change j ∈ g.advance a x at hj
    change l ∈ g.advance a x at hl
    change j ∈ (g.network a).dag.past l ∧
      ((g.actions a j).author = x → (g.actions a l).author = x)
    have before (u : Nat) (hu : u ∈ g.advance a x) :
        (u = g.rank ∧ x = a.author) ∨ u ∈ g.inbox x := by
      by_cases eq : x = a.author
      · simp [Group.advance,eq] at hu ⊢
        exact hu
      exact .inr (by simpa [Group.advance,eq] using hu)
    have prev : j ∈ g.inbox x := by
      rcases before j hj with ⟨rfl,_⟩|yes
      · rcases before l hl with ⟨rfl,_⟩|yes
        · exact (Nat.lt_irrefl _ lt).elim
        exact (lt.asymm (g.before (g.sub _ yes))).elim
      exact yes
    rcases before l hl with ⟨rfl,rfl⟩|seen
    · rw [Group.past_new,Group.actions_new]
      exact ⟨prev,fun _ ↦ rfl⟩
    rw [(g.unchanged a).past _ (g.sub x seen),g.actions_old a (g.sub x prev),
      g.actions_old a (g.sub x seen)]
    exact old.1 x j prev l seen lt
  intro more x ne
  have owner : a.author = g.whole.net.creator := by
    by_contra no
    have blank := old.2 more a.author no
    have member : (g.tree a.author).Member a.author := by
      cases a with
      | add | remove => exact legal.1
      | update => exact legal
    simp [Group.tree,blank,Tree.Member,Tree.createGroup,Tree.key,no] at member
  change g.advance a x = ∅
  rw [Group.advance,ite_eq_right (show x ≠ a.author from fun eq ↦ ne (eq.trans owner))]
  exact old.2 more x ne

private theorem receive (old : ready g 1) (x : U) (j : Nat) (hj : j ∈ g.whole.seen) :
    ready (g.receive x j hj) 0 := by
  have owner (i : Nat) (hi : i ∈ g.whole.seen) :
      (g.whole.ops i).author = g.whole.net.creator := by
    by_contra ne
    have mine := g.mine i hi
    rw [old.2 Nat.one_pos _ ne] at mine
    exact Finset.notMem_empty _ mine
  refine ⟨?_,fun no ↦ (Nat.lt_irrefl _ no).elim⟩
  intro u a ha b hb lt
  have ma := owner a ((g.receive x j hj).sub u ha)
  have mb := owner b ((g.receive x j hj).sub u hb)
  have same := ma.trans mb.symm
  exact ⟨(g.receive x j hj).ordered a ((g.receive x j hj).sub u ha) b
    ((g.receive x j hj).sub u hb) lt same,fun eq ↦ same.symm.trans eq⟩

private def spent : Request U → Nat
  | .deliver .. => 1
  | _ => 0

variable (D : Data U Ω P n)

private theorem step (k : Nat) {s : Live.State U Ω P} (r : Request U)
    (old : good s (d + spent r)) (few : d + spent r ≤ 1) :
    good (D.transition k s r).answer.state d := by
  rcases s with ⟨seed,_|g⟩
  · cases r with
    | create u others =>
      cases others
      · exact ⟨fun _ _ hj ↦ (Finset.notMem_empty _ hj).elim,fun _ _ _ ↦ rfl⟩
      · exact trivial
    | _ => exact trivial
  cases r with
  | create _ others => cases others <;> exact old
  | deliver a c x =>
    have zero : d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ few)
    subst d
    have stay : ready g 0 := ⟨old.1,fun no ↦ (Nat.lt_irrefl _ no).elim⟩
    erw [Data.transition,Data.deliver]
    split
    · exact stay
    split
    · exact receive old _ _ _
    exact stay
  | add | remove | update =>
    erw [Data.transition,Data.issue]
    split
    · exact publish old _ _
    · exact old
  | _ => exact old

private theorem execute (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (j : Nat) (st : Archive.Machine U Ω P) (a : Strategy U (Archive.Response U P n))
    (old : good st.1.1 ((D.controller.source.game.execute k ω w j st a).log.countP delivery))
    (few : (D.controller.source.game.execute k ω w j st a).log.countP delivery ≤ 1) :
    let last := (D.controller.source.game.finish k ω w j st a).1.1
    good last 0 ∧ ∀ x s, Query.compromise x s ∈
      (D.controller.source.game.execute k ω w j st a).log → s ⊆ last.inbox x := by
  induction a generalizing j st with
  | stop => exact ⟨old,fun _ _ h ↦ by contradiction⟩
  | ask r next ih =>
    let ans := Archive.answerAt D k ω w j st r
    let tail := D.controller.source.game.execute k ω w (j+r.cost) ans.state (next ans.reply)
    have count : (D.controller.source.game.execute k ω w j st (.ask r next)).log.countP delivery =
        tail.log.countP delivery + spent r := by
      change (r.record ans :: tail.log).countP delivery = _
      rw [List.countP_cons]
      cases r <;> rfl
    rw [count] at old few
    have same : ans.state.1.1 = (D.transition k st.1.1 r).answer.state := by
      unfold ans Archive.answerAt
      cases r with
      | challenge => cases w j <;> rfl
      | _ => rfl
    have now : good ans.state.1.1 (tail.log.countP delivery) := by
      rw [same]
      exact step D k r old few
    obtain ⟨only,sub⟩ := ih ans.reply (j+r.cost) ans.state now
      ((Nat.le_add_right _ _).trans few)
    refine ⟨only,?_⟩
    intro x s h
    rcases List.mem_cons.mp h with head|rest
    · obtain ⟨_,rfl⟩ := Archive.compromise_result D k ω w j st head
      exact (D.finish_progress k ω w j st (.ask r next)).inbox x
    exact sub x s rest

private theorem restrict {v : BeeKEM.Sample U P} {x : U} {s t : View} (ok : chain v x t)
    (sub : s ⊆ t) : chain v x s := fun i hi j hj ↦ ok i (sub hi) j (sub hj)

private def holds (v : BeeKEM.Sample U P) (qs : List (Query U)) :=
  (∀ i ∈ v.seen, chain v (v.ops i).author (v.net.dag.atEvent i)) ∧
  ∀ x s, Query.compromise x s ∈ qs → s ⊆ v.seen ∧ chain v x s

private theorem trace (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (B : Game.Player U (Archive.Response U P n))
    (few : (D.controller.source.game.run B k w ω).log.countP delivery ≤ 1) :
    holds (D.controller.final B k w ω) (D.controller.source.game.run B k w ω).log := by
  let start := D.controller.source.game.init k ω
  let last := (D.controller.source.game.finish k ω w 0 start.1 (B start.2)).1.1
  let qs := (D.controller.source.game.run B k w ω).log
  have result : good last 0 ∧ ∀ x s, Query.compromise x s ∈ qs → s ⊆ last.inbox x :=
    execute D k ω w 0 start.1 (B start.2) trivial few
  change holds (D.sample last) qs
  rcases last with ⟨_,_|g⟩
  · refine ⟨fun _ hi ↦ (Finset.notMem_empty _ hi).elim,?_⟩
    intro x s leak
    have sub : s ⊆ ∅ := result.2 _ _ leak
    exact ⟨sub,fun _ hi ↦ (Finset.notMem_empty _ (sub hi)).elim⟩
  change holds g.whole qs
  refine ⟨fun i hi ↦ restrict (result.1.1 _) (g.whole.net.dag.event_subset (g.closed _)
    (g.mine i hi)),?_⟩
  intro x s leak
  have sub : s ⊆ g.inbox x := result.2 _ _ leak
  exact ⟨sub.trans (g.sub x),restrict (result.1.1 x) sub⟩

variable {m q h k : Nat} {p : 0 < h} {t : Transcript (User m)}

private theorem proved (run : Replay.RealLog q p k t) (few : t.log.countP delivery ≤ 1) :
    ∃ (P : Suite) (v : BeeKEM.Sample (User m) P),
      Roster.Aligned v t.dag t.log ∧ holds v t.log := by
  cases run with
  | mk K e f x y w B _ _ _ =>
    let D := generate m q h p K e
    refine ⟨_,D.derivedFinal f B k w (x,y),Roster.aligned_derived D k (x,y) w B f,?_⟩
    simp only [Public.visible,Data.adapt_run,Data.adapt_final] at few ⊢
    exact trace D k (x,y) w _ few

end Serial

variable {m q h k : Nat} {p : 0 < h} {t : Transcript (User m)} {i : Slot q}

theorem serial (run : Replay.RealLog q p k t) (up : IsUpdate t.log (i.val+1))
    (few : t.log.countP delivery ≤ 1) : TracePlan.SeesPeers i t := by
  obtain ⟨_,v,log,ok⟩ := Serial.proved run few
  obtain ⟨x,sent⟩ := up
  have order := ok.1 _ (update_of_log log (Nat.succ_pos _) sent).1
  unfold Serial.chain at order
  rw [log.graph] at order
  intro l hl _ _ j hj lt _ _ _
  exact (order j hj l hl lt).1

theorem inbox_ordered (run : Replay.RealLog q p k t) (few : t.log.countP delivery ≤ 1)
    {x : User m} {s : View} (leak : Query.compromise x s ∈ t.log) :
    ∀ j ∈ s, ∀ l ∈ s, j < l → j ∈ t.dag.past l := by
  obtain ⟨_,_,log,ok⟩ := Serial.proved run few
  intro j hj l hl lt
  rw [← log.graph]
  exact ((ok.2 x s leak).2 j hj l hl lt).1

theorem inbox_no_return (run : Replay.RealLog q p k t) (few : t.log.countP delivery ≤ 1)
    {x : User m} {s : View} (leak : Query.compromise x s ∈ t.log) :
    ∀ j ∈ s, Query.update x j ∈ t.log → ∀ l ∈ s, j < l → ∀ a, Query.add a x l ∉ t.log := by
  obtain ⟨_,v,log,ok⟩ := Serial.proved run few
  obtain ⟨sub,order⟩ := ok.2 x s leak
  intro j hj up l hl lt a add
  obtain ⟨_,_,sent⟩ := update_of_log log (log.positive _ (sub hj)) up
  have same : (v.ops l).author = x := (order j hj l hl lt).2 (by rw [sent]; rfl)
  have other := Proximity.Departures.other_target v.honest sub hl ((log.add_iff (sub hl)).mp ⟨a,add⟩)
  exact other same

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
