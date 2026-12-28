module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossPairLog
public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossLines

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Dyad

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing
open Phase.Learning.HeldOut (Trace)
open Common.Pack Script.Requests

variable {k n : Nat} {v : Trace 1} {x : User 1} {s : View}
  {i : Wide.Slot 12}

theorem position (pre : v.log <+: expected)
    (hit : Common.Targets (Common.all 1) v.log i) :
    i.val+1 = 2 ∨ i.val+1 = 3 := by
  obtain ⟨u,c,_,asked⟩ := hit.1
  have mem := pre.subset asked
  simp [expected] at mem
  grind

theorem few (pre : v.log <+: expected) : (maxima 12 v).card ≤ 2 := by
  have sub : maxima 12 v ⊆ ({1,2} : Finset (Wide.Slot 12)) := by
    intro j h
    have choices := position pre (mem_maxima.mp h).1
    simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
    change j.val = 1 ∨ j.val = 2
    omega
  exact (Finset.card_le_card sub).trans (by decide)

theorem before_leak (pre : v.log <+: expected) (leak : Query.compromise x s ∈ v.log) :
    expected.take 7 <+: v.log := by
  rcases List.prefix_or_prefix_of_prefix (List.take_prefix 7 expected) pre with ok|front
  · exact ok
  have early := front.subset leak
  simp [expected] at early

theorem handoff (pre : v.log <+: expected)
    (hit : Common.Targets (Common.all 1) v.log i) : Handoff v.dag v.log i := by
  have pos := position pre hit
  apply Handoff.of_read
  · intro x s leak _
    have late := before_leak pre leak
    refine ⟨?_,2,?_,0,late.subset ?_⟩
    · intro a e l _ _ joined updated
      have inv := pre.subset joined
      have sent := pre.subset updated
      simp [expected] at inv sent
      grind
    · have snap := pre.subset leak
      simp [expected] at snap
      rcases snap with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
    · simp [expected]
  intro x s leak a b path edge _ _ _
  have early := before_leak pre leak
  obtain ⟨u,sent⟩ := (show IsUpdate v.log (b.val+1) from by
    obtain ⟨_,u,_,_,_,up,_⟩ := edge
    exact ⟨u,up⟩)
  have before : a.val+1 ≤ i.val+1 := by
    rcases Finset.mem_insert.mp path.in_view with he|hp
    · exact he.le
    exact (v.dag.ranked hp).le
  have lt := edge.lt
  have mem := pre.subset sent
  simp [expected] at mem
  have eq : b.val+1 = 2 := by grind
  exact ⟨0,3,early.subset (by simp [eq,expected])⟩

theorem verified (k : Nat) : Script.Requests.inspect schedule 12 2 k form = true := by
  apply inspect_lines (paths := fun _ : Fin 1 ↦ requests)
  intro _ t eq _ _
  rw [log] at eq
  have pre : t.log <+: expected := eq.symm ▸ latest_pre k expected
  exact ⟨few pre,fun _ hit ↦ handoff pre hit⟩

theorem all_windows : inspectAll schedule 12 2 form = true :=
  inspectAll_iff.mpr fun k _ _ ↦ verified k

theorem actual {P : Suite} {Ω : Type} (D : Data (User 1) Ω P n)
    (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (judge : Wave.Round.Judge (User 1) P n) :
    ((D.derived f).game.run (Growing.play requests judge) k w ω).log = expected :=
  (from_line D f k ω w judge requests).1.symm.trans log

theorem graph : (Observe.run Observe.start requests).value.dag = g11.net.dag := by
  have start : requests = requests.take 5 ++ closing := by rfl
  rw [start,Observe.run_append,← opening]
  simp only [closing,Observe.run,Observe.step,at_five.1,next6,next7,next8,next9,next10,next11]
  rfl

theorem replayed : replay expected = g11.net.dag := by
  let ω : Coins Unit (Bits 0) := ((),fun _ _ ↦ false)
  let w := fun _ : Nat ↦ false
  let judge : Wave.Round.Judge (User 1) Syntax.UnitSuite 0 := fun _ ↦ true
  have acts := from_line (model 1) Data.unchanged 1 ω w judge requests
  exact (congrArg replay (log.symm.trans acts.1)).trans
    ((replay_derived (model 1) 1 ω w (Growing.play requests judge) Data.unchanged).symm.trans
      (acts.2.symm.trans graph))

theorem rotated {c r : Nat} (later : c ∈ g11.net.dag.past r)
    (issued : Query.update x r ∈ expected)
    (view : s = g11.net.dag.atEvent r) (o : Nat) (mem : o ∈ ctou g11.net.dag expected s) :
    FSU g11.net.dag 1 expected c x o := by
  obtain ⟨h,head,last⟩ := mem
  have own : r ∈ s := view.symm ▸ Finset.mem_insert_self _ _
  have same : h = r := by
    have yes := head.1
    rw [view] at yes
    exact (Finset.mem_insert.mp yes).resolve_right (head.2 r own)
  subst h
  have eq : o = r := (latestAt_update own ⟨x,issued⟩).mp last
  subst o
  exact ⟨Nat.zero_lt_one,fun _ ↦ r,
    ⟨fun _ ↦ issued,fun {i j} lt ↦ by omega⟩,later,Finset.mem_insert_self _ _⟩

theorem safe : BeePred (replay expected) 1 expected := by
  rw [replayed]
  intro a ctr c challenge x s leak o mem
  simp [expected] at challenge leak
  left
  rcases leak with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply rotated (r := 4) _ (by simp [expected]) (by decide +kernel) o mem
    rcases challenge with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> decide +kernel
  apply rotated (r := 5) _ (by simp [expected]) (by decide +kernel) o mem
  rcases challenge with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> decide +kernel

theorem uncut : latest 1 expected = expected := latest_eq safe

theorem split : Concurrent (replay expected) 2 3 := by
  rw [replayed]
  unfold Concurrent
  decide +kernel

theorem two : (maxima 12 (entry (latest 1 expected))).card = 2 := by
  rw [uncut]
  refine le_antisymm (few (List.prefix_refl _)) ?_
  let rows : Finset (Wide.Slot 12) := {1,2}
  have sub : rows ⊆ maxima 12 (entry expected) := by
    intro j h
    rw [mem_maxima]
    have which : j.val + 1 = 2 ∨ j.val + 1 = 3 := by
      rcases Finset.mem_insert.mp h with rfl|h
      · exact .inl rfl
      obtain rfl := Finset.mem_singleton.mp h
      exact .inr rfl
    constructor
    · rcases which with h|h
      · refine ⟨⟨0,3,rfl,?_⟩,0,?_⟩ <;> simp [entry,expected,h]
      refine ⟨⟨1,1,rfl,?_⟩,1,?_⟩ <;> simp [entry,expected,h]
    intro i hit dep
    have positions := position (v := entry expected) (List.prefix_refl _) hit
    have reach : j.val + 1 ∈ (replay expected).atEvent (i.val + 1) := dep.in_view
    rcases Finset.mem_insert.mp reach with eq|past
    · exact Fin.ext (Nat.succ.inj eq)
    rcases positions with hx|hx <;> rcases which with hy|hy <;> rw [hx,hy] at past
    · exact (DAG.not_past _ _ past).elim
    · exact (split.2.2 past).elim
    · exact (split.2.1 past).elim
    exact (DAG.not_past _ _ past).elim
  exact (show 2 ≤ rows.card from by unfold rows; decide).trans (Finset.card_le_card sub)

end Observe.Windows.Cross.Projection.Dyad

end Proofs.BeeKEM.Security.Live.Agreement
