module

public import Proofs.BeeKEM.Security.LiveGrowingChoice
public import Proofs.BeeKEM.Security.GeneralSelectLatestLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice

open IdealSecret SingleChallenge Wide

variable {U Ω : Type} {P : Suite} {n m q k r : Nat}

structure History (a b : U) (xs : List U) (k r : Nat) (tr : Transcript U) : Prop extends
    Reached a b xs k r tr.dag tr.log where
  exchanged : ∃ sa sb, tr.log = log a b xs r sa sb ∧ Archive.AllReceived (Growing.log a b xs r sa sb)
  prior : ∀ c, c = xs.length+4 ∨ c = xs.length+5 →
    3 ∈ tr.dag.past c ∧ ∀ e ∈ tr.dag.past c, e < xs.length+4

section Execution

variable [DecidableEq U] {a b : U} {xs : List U}
    (D : Data U Ω P n) (f : Transform Ω n) (k r : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) (good : (a :: b :: xs).Nodup)

include good

theorem branch_history (guess : Live.Wave.Round.Judge U P n) :
    History a b xs k r ((D.derived f).game.run (Recovery.player a b xs r guess) k w ω) := by
  obtain ⟨g, d, history, run⟩ := timeline D ω.1 k r good
  refine ⟨Recovery.derived D f k r good w ω guess,
    ⟨_, _, congrArg Transcript.log (run.derived ω.2 w D f ω.1 guess), received _ _ history.synced⟩, ?_⟩
  intro c which
  have eq := congrArg Transcript.dag (run.derived ω.2 w D f ω.1 guess)
  let z := Growing.finish (D.publicInputs ω.1) a b d r
  change ((D.derived f).game.run (Recovery.player a b xs r guess) k w ω).dag = z.net.dag at eq
  rw [eq, history.prior which]
  refine ⟨history.prepared.three, fun e mem ↦ ?_⟩
  rw [← history.prepared.rank]
  exact lt_nextId mem

theorem history (pick : Decide U P) (guess : Judges U P n) :
    let j := pick (D.initial ω.1)
    History (lead a b j) (lead b a j) xs k r ((D.derived f).game.run (player a b xs r pick guess)
      k w ω) :=
  branch_history D f k r w ω (swap good (pick (D.initial ω.1))) (guess _)

end Execution

variable {a b : User m} {xs : List (User m)} {tr : Transcript (User m)} {i : Wide.Slot q}
    {M : Select.Mask m q}

def Certified (M : Select.Mask m q) (k c : Nat) (tr : Transcript (User m)) : Prop :=
  M.row (Repeated.slot q c) = true ∧ M.Safe tr.dag tr.log k c ∧ M.LatestPast tr.dag tr.log

namespace History

variable (trace : History a b xs k r tr) (good : (a :: b :: xs).Nodup)

include trace good

theorem early_sender {u : User m} {e : Nat} (up : Query.update u e ∈ tr.log)
    (lt : e < xs.length+4) : u = a := by
  obtain ⟨_, _, eq⟩ := trace.shapes
  rw [eq] at up
  exact Or.resolve_right (entries good ((logs.mp up).resolve_left (by simp))) (by omega)

theorem never_add {u : User m} {e : Nat} (add : Query.add u a e ∈ tr.log) : False := by
  obtain ⟨_, _, eq⟩ := trace.shapes
  rw [eq] at add
  exact (entries good ((logs.mp add).resolve_left (by simp))).1 rfl

theorem latest_past (which : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5) :
    (Four.mark a i).LatestPast tr.dag tr.log := by
  intro op pos bound u up selected x ne
  simp only [Four.mark, decide_eq_true_eq, Fin.ext_iff, Repeated.slot_val bound] at selected
  rcases selected with healing | hit
  · obtain rfl : op = 3 := by omega
    have own := trace.early_sender good up (by omega)
    have diff : x ≠ a := own ▸ ne
    refine ⟨.inl (decide_eq_true diff), ?_⟩
    intro e mem sent _
    exact (diff (trace.early_sender good sent ((tr.dag.ranked mem).trans (by omega)))).elim
  · have target : op = xs.length+4 ∨ op = xs.length+5 := by omega
    obtain ⟨past, all⟩ := trace.prior op target
    constructor
    · by_cases own : x = a
      · subst x
        exact .inr ⟨3, past, by decide, trace.updates.2,
          fun j _ author add ↦ (trace.never_add good add).elim⟩
      · exact .inl (decide_eq_true own)
    · intro e mem sent last
      have lt := all e mem
      obtain rfl : x = a := trace.early_sender good sent lt
      have three := last.2 3 (Finset.mem_insert_of_mem past) trace.updates.2
      obtain ⟨_, _, eq⟩ := trace.shapes
      rw [eq] at sent
      obtain rfl : e = 3 := by
        have := update_range sent three (by omega)
        omega
      simp [Four.mark, Repeated.slot_val (show 3 ≤ q+1 by omega)]

theorem certified (which : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5) :
    Certified (Four.mark a i) k (i.val+1) tr := by
  have index : Repeated.slot q (i.val+1) = i := by
    exact Fin.ext ((Repeated.slot_val i.isLt).trans (Nat.add_sub_cancel i.val 1))
  refine ⟨index.symm ▸ Four.active a i, ?_, trace.latest_past good which⟩
  obtain ⟨sa, sb, eq, all⟩ := trace.exchanged
  obtain ⟨u, c, target⟩ : ∃ u c, Query.challenge u c (i.val+1) ∈ tr.log := by
    rcases which with eq | eq
    · rw [eq]
      exact ⟨a, _, trace.first.1⟩
    · rw [eq]
      exact ⟨b, _, trace.second.1⟩
  rw [eq] at target ⊢
  have ok := mask_safe (g := tr.dag) (k := k) good all target
  exact ⟨ok.1, fun j yes ↦ ok.2 j (Four.shrink (by omega) yes)⟩

theorem marks_peer (enough : xs.length+4 ≤ q+1) (ok : Certified M k (xs.length+4) tr) :
    M.initial b = true := by
  have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
  have view := ok.2.2 _ (Nat.succ_pos _) enough _ trace.first.2 ok.1 b ne
  rcases view.1 with yes | ⟨e, mem, _, up, _⟩
  · exact yes
  · exact (ne (trace.early_sender good up ((trace.prior _ (.inl rfl)).2 e mem))).elim

omit good in
theorem skips_creator (two : 2 ≤ k) (ok : Certified M k (xs.length+4) tr) :
    M.initial a = false := by
  apply Bool.eq_false_iff.mpr
  intro marked
  obtain ⟨d, _, seen | enough⟩ := ok.2.1.1 a marked _ trace.early.1
  · have := Finset.mem_singleton.mp seen.2
    omega
  · have sub : ((rotations tr.log {1} a).filter (d < ·)) ⊆ ({1} : View) :=
      fun _ mem ↦ (mem_rotations.mp (Finset.mem_filter.mp mem).1).1
    have count := Finset.card_le_card sub
    rw [Finset.card_singleton] at count
    omega

theorem different {tr' : Transcript (User m)} {N : Select.Mask m q}
    (other : History b a xs k r tr') (enough : xs.length+4 ≤ q+1) (two : 2 ≤ k)
    (left : Certified M k (xs.length+4) tr) (right : Certified N k (xs.length+4) tr') :
    M ≠ N := by
  intro eq
  subst N
  exact Bool.false_ne_true ((other.skips_creator two right).symm.trans
    (trace.marks_peer good enough left))

end History

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice
