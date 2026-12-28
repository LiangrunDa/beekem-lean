module

public import Proofs.BeeKEM.Security.FrontierTraffic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset Online TracePlan Accounting IdealSecret SingleChallenge

namespace Posted

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat} (R : Finset U)

private def known (s : Live.State U Ω P) : Prop :=
  (∀ g, s.group = some g → Proximity.Within g.whole.net g.whole.seen R) ∧
    ∀ x, x ∉ R → s.inbox x = ∅

private theorem publish {seed : Ω} {g : Group U P} (old : known R ⟨seed,some g⟩)
    (a : Action U P) (legal : a.Enabled (g.tree a.author))
    (join : ∀ x, a.Adds x → x ∈ R) : known R ⟨seed,some (g.publish a legal)⟩ := by
  have people := old.1 g rfl
  constructor
  · intro _ eq
    rw [← Option.some.inj eq]
    refine ⟨people.creator,?_⟩
    intro j hj x add
    change ((g.network a).msg j).Adds x at add
    rcases mem_insert.mp hj with rfl|hj
    · rw [g.msg_new] at add
      exact join x (by cases a <;> exact add)
    rw [(g.unchanged a).msg _ hj] at add
    exact people.join _ hj x add
  have author : a.author ∈ R := by
    apply (people.subset (g.sub a.author)).member g.whole.honest (g.sub a.author)
    cases a with
    | add | remove => exact legal.1
    | update => exact legal
  intro x ne
  change g.advance a x = ∅
  rw [Group.advance,ite_eq_right (fun eq : x = a.author ↦ ne (eq.symm ▸ author))]
  exact old.2 x ne

variable (D : Data U Ω P n)

private theorem step (k : Nat) {s : Live.State U Ω P} (old : known R s) (r : Request U)
    (start : ∀ x rest, r = .create x rest → x ∈ R)
    (join : ∀ a x, r = .add a x → x ∈ R) :
    known R (D.transition k s r).answer.state := by
  rcases s with ⟨seed,_|g⟩
  · cases r with
    | create x rest =>
      cases rest
      · refine ⟨?_,fun _ _ ↦ rfl⟩
        intro _ eq
        rw [← Option.some.inj eq]
        exact ⟨start x [] rfl,fun _ h ↦ (notMem_empty _ h).elim⟩
      · exact old
    | _ => exact old
  cases r with
  | create _ rest => cases rest <;> exact old
  | deliver u c x =>
    erw [Data.transition,Data.deliver]
    split
    · exact old
    split
    · rename_i j idx ready
      have member := ((g.ready_iff x j).mp ready).2.1
      have sub := union_subset (g.sub x)
        (g.whole.net.dag.event_subset g.whole.closed (Group.index_sound idx).1)
      have present := ((old.1 g rfl).subset sub).member g.whole.honest sub member
      refine ⟨?_,?_⟩
      · intro _ eq
        rw [← Option.some.inj eq]
        exact old.1 g rfl
      intro y ne
      change g.merge x _ y = ∅
      rw [Group.merge,ite_eq_right (fun eq : y = x ↦ ne (eq.symm ▸ present))]
      exact old.2 y ne
    exact old
  | add a x =>
    erw [Data.transition,Data.issue]
    split
    · apply publish R old
      intro y eq
      change y = x at eq
      exact eq.symm ▸ join a x rfl
    exact old
  | remove | update =>
    erw [Data.transition,Data.issue]
    split
    · exact publish R old _ _ (fun _ h ↦ False.elim h)
    exact old
  | _ => exact old

private theorem execute (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (j : Nat) (st : Archive.Machine U Ω P) (a : Strategy U (Archive.Response U P n))
    (old : known R st.1.1)
    (start : ∀ x e, Query.create x e ∈
      (D.controller.source.game.execute k ω w j st a).log → x ∈ R)
    (join : ∀ u x e, Query.add u x e ∈
      (D.controller.source.game.execute k ω w j st a).log → x ∈ R) :
    ∀ x s, Query.compromise x s ∈ (D.controller.source.game.execute k ω w j st a).log →
      s.Nonempty → x ∈ R := by
  induction a generalizing j st with
  | stop => intro _ _ h; contradiction
  | ask r next ih =>
    let ans := Archive.answerAt D k ω w j st r
    have found : ∀ x rest, r = .create x rest → x ∈ R := by
      rintro x rest rfl
      exact start x _ List.mem_cons_self
    have add : ∀ u x, r = .add u x → x ∈ R := by
      rintro u x rfl
      exact join u x _ List.mem_cons_self
    have same : ans.state.1.1 = (D.transition k st.1.1 r).answer.state := by
      unfold ans Archive.answerAt
      cases r with
      | challenge => cases w j <;> rfl
      | _ => rfl
    have now : known R ans.state.1.1 := same.symm ▸ step R D k old r found add
    intro x s leak nonempty
    rcases List.mem_cons.mp leak with head|tail
    · obtain ⟨_,rfl⟩ := Archive.compromise_result D k ω w j st head
      exact by_contra fun no ↦ nonempty.ne_empty (old.2 x no)
    exact ih ans.reply (j+r.cost) ans.state now
      (fun u e h ↦ start u e (List.mem_cons_of_mem _ h))
      (fun u y e h ↦ join u y e (List.mem_cons_of_mem _ h)) x s tail nonempty

private theorem trace (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (B : Game.Player U (Archive.Response U P n))
    (start : ∀ x e, Query.create x e ∈ (D.controller.source.game.run B k w ω).log → x ∈ R)
    (join : ∀ u x e, Query.add u x e ∈ (D.controller.source.game.run B k w ω).log → x ∈ R) :
    ∀ x s, Query.compromise x s ∈ (D.controller.source.game.run B k w ω).log →
      s.Nonempty → x ∈ R := by
  let init := D.controller.source.game.init k ω
  exact execute R D k ω w 0 init.1 (B init.2)
    ⟨fun _ h ↦ by contradiction,fun _ _ ↦ rfl⟩ start join

variable {m q h k : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}

private theorem recorded (run : Replay.RealLog q p k t) (S : Finset (User m))
    (start : ∀ x e, Query.create x e ∈ t.log → x ∈ S)
    (join : ∀ u x e, Query.add u x e ∈ t.log → x ∈ S) :
    ∀ x s, Query.compromise x s ∈ t.log → s.Nonempty → x ∈ S := by
  cases run with
  | mk K e f x y w B _ _ _ =>
    let D := generate m q h p K e
    simp only [Public.visible,Data.adapt_run] at start join ⊢
    exact trace S D k (x,y) w _ start join

private def entry (i : Slot q) : Query (User m) → Option (Neighborhood.Coord m q)
  | .create x _ | .add _ x _ => some (.inl x)
  | .update x e => Cover.entry i (.update x e)
  | _ => none

private theorem cover (run : Replay.RealLog q p k t) :
    Cover.touched i t.log ⊆
      (t.log.filterMap (entry i)).toFinset ∪ (emptyReads t).image Sum.inl := by
  let S := (t.log.filterMap (entry i)).toFinset
  have provide := recorded run S.toLeft
    (fun x e h ↦ mem_toLeft.mpr (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,h,rfl⟩)))
    (fun u x e h ↦ mem_toLeft.mpr (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,h,rfl⟩)))
  intro a ha
  by_cases exception : a ∈ (emptyReads t).image Sum.inl
  · exact mem_union_right _ exception
  apply mem_union_left
  obtain ⟨r,mem,eq⟩ := (Cover.mem_touched ..).mp ha
  cases r with
  | create x e =>
    cases e with
    | zero => exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mem,eq⟩)
    | succ => contradiction
  | add u x e =>
    rw [Cover.entry] at eq
    split at eq
    · exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mem,eq⟩)
    contradiction
  | update => exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mem,eq⟩)
  | compromise x s =>
    cases eq
    rcases eq_empty_or_nonempty s with rfl|seen
    · exact (exception (mem_image.mpr ⟨x,mem_emptyReads.mpr mem,rfl⟩)).elim
    exact mem_toLeft.mp (provide x s mem seen)
  | _ => contradiction

private theorem count (i : Slot q) (l : List (Query (User m))) :
    (l.filterMap (entry i)).length + l.countP readOnly ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    rw [List.filterMap_cons,List.countP_cons,List.length_cons]
    by_cases h : readOnly r = true
    · have skip : entry i r = none := by cases r <;> first | rfl | contradiction
      rw [skip,ite_eq_left h]
      exact (Nat.add_assoc _ _ _).ge.trans (Nat.succ_le_succ ih)
    rw [ite_eq_right h]
    cases entry i r <;> simp only [List.length_cons] <;> omega

private theorem marked {x : User m} {l : List (Query (User m))}
    (sent : Query.update x (i.val+1) ∈ l) :
    (l.filterMap (entry i)).length + l.countP readOnly + 1 ≤ l.length := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem sent
  have skip : entry i (Query.update x (i.val+1)) = none := by simp [entry,Cover.entry]
  have ha := count i a
  have hb := count i b
  simp only [List.filterMap_append,List.filterMap_cons,skip,List.length_append,List.length_cons,
    List.countP_append,List.countP_cons,readOnly,Bool.false_eq_true,ite_false]
  omega

end Posted

variable {m q h k : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}

theorem touched_all (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t) :
    (Cover.touched i t.log).card + t.log.countP readOnly ≤ q + (emptyReads t).card := by
  have size := ((card_le_card (Posted.cover (i := i) run)).trans (card_union_le ..)).trans
    (Nat.add_le_add (List.toFinset_card_le _) card_image_le)
  obtain ⟨x,sent⟩ := hit.2.2
  have room := Posted.marked (i := i) sent
  have len : t.log.length ≤ q+1 := by
    cases run with
    | mk K e f x y w B limit _ _ =>
      exact limit.length ((generate m q h p K e).derived f).game k w (x,y)
  omega

theorem touched_posted (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t)
    (vis : Visible t) : (Cover.touched i t.log).card + t.log.countP readOnly ≤ q := by
  simpa only [no_empty vis,card_empty,add_zero] using touched_all run hit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
