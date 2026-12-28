module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoAuthors
public import Proofs.BeeKEM.Security.GeneralRosterLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.ProximityLog

open SingleChallenge IdealSecret Proximity

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem denied (st : Live.State U Ω P) (x : U) :
    (D.transition k st (.remove x x)).answer.op = 0 := by
  rcases st with ⟨seed,_ | g⟩
  · rfl
  have no : g.permitted (.remove x x) ≠ true :=
    fun yes ↦ ((g.permitted_iff _).mp yes).2 rfl
  erw [Data.transition,Data.issue,dite_eq_right no]
  rfl

theorem execute (j : Nat) (st : Archive.Machine U Ω P)
    (a : Strategy U (Archive.Response U P n)) (x : U) (i : Nat)
    (mem : Query.remove x x i ∈ (D.controller.source.game.execute k ω w j st a).log) :
    i = 0 := by
  induction a generalizing j st with
  | stop => exact (List.not_mem_nil mem).elim
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    rcases List.mem_cons.mp mem with first | later
    · change Query.remove x x i = r.record ans at first
      cases r <;> simp only [Request.record,reduceCtorEq,Query.remove.injEq] at first
      obtain ⟨rfl,rfl,eq⟩ := first
      exact eq.trans (denied D k st.1.1 _)
    · exact ih ans.reply (j+r.cost) ans.state later

theorem order (st : Live.State U Ω P) :
    let v := D.sample st
    ∀ i ∈ v.seen, ∀ j ∈ v.seen, i < j →
      (v.ops i).author = (v.ops j).author → i ∈ v.net.dag.past j := by
  rcases st with ⟨seed,_ | g⟩
  · exact fun _ h ↦ (Finset.notMem_empty _ h).elim
  · exact g.ordered

variable (A : Game.Player U (Archive.Response U P n))

theorem authored :
    let v := D.controller.final A k w ω
    Authored v.net v.ops v.seen := by
  let start := D.controller.source.game.init k ω
  intro v
  refine ⟨order D _,?_⟩
  intro i hi notOther
  have log := Roster.aligned D k ω w A
  have pos := log.positive i hi
  have events := (log.records i pos _).mpr ⟨hi,rfl⟩
  change (i,Roster.erase (v.ops i)) ∈ _ at events
  cases op : v.ops i with
  | remove a x =>
    rw [op] at notOther events
    obtain rfl : a = x := notOther
    obtain ⟨r,mem,eq⟩ := List.mem_filterMap.mp events
    have same : r = .remove a a i := by
      cases r <;> simp [Roster.item,Roster.erase] at eq ⊢
      grind
    rw [same] at mem
    exact pos.ne' (execute D k ω w 0 start.1 (A start.2) a i mem)
  | _ => rw [op] at notOther; exact notOther

theorem derived (f : Transform Ω n) :
    let v := D.derivedFinal f A k w ω
    Authored v.net v.ops v.seen := by
  rw [Data.adapt_final]
  exact authored D k ω w _

end Proofs.BeeKEM.Security.Live.ProximityLog
