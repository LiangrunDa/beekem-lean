module

public import Proofs.BeeKEM.Security.SelectLevelsZero
public import Proofs.BeeKEM.Security.GeneralWideClosure
public import Proofs.BeeKEM.Security.GeneralWideIsolation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Lineage

open Origin

variable {x : Draw P m q h} {v : BeeKEM.Sample (User m) P} {hh : 0 < h}
    {u : User m} {τ : Tape P} {c : Nat} {a : Address m q h} {i : Slot q}
    (ok : Allocated hh x v) (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)

noncomputable def levels (hh : 0 < h) (v : BeeKEM.Sample (User m) P)
    (c : Nat) (i : Slot q) : Finset (Fin h) := by
  classical
  exact Finset.univ.filter fun l ↦ Reserved hh v c (focus i l)

theorem mem_levels {l : Fin h} :
    l ∈ levels hh v c i ↔ Reserved hh v c (focus i l) := by
  classical
  simp only [levels,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def plan (q : Nat) (hh : 0 < h) (v : BeeKEM.Sample (User m) P)
    (c : Nat) : Profile m q := by
  classical
  exact ⟨fun b ↦ decide (Reserved hh v c (init (q := q) b)),
    fun i ↦ if i = Repeated.slot q c then h else (levels hh v c i).sup fun l ↦ l.val+1⟩

theorem top (q : Nat) (hh : 0 < h) (v : BeeKEM.Sample (User m) P) (c : Nat) :
    (plan q hh v c).keep (Repeated.slot q c) = h := by simp [plan]

theorem cap (i : Slot q) : (plan q hh v c).keep i ≤ h := by
  simp only [plan]
  split
  · exact le_rfl
  · exact Finset.sup_le fun l _ ↦ l.isLt

theorem marks (saved : Reserved hh v c a) : (plan q hh v c).mark a = true := by
  classical
  rcases a with b | _ | ⟨j,l⟩
  · exact decide_eq_true saved
  · rfl
  apply decide_eq_true
  simp only [plan]
  split
  · exact l.isLt
  · exact Finset.le_sup (f := fun l : Fin h ↦ l.val+1) (mem_levels.mpr saved)

include ok mem sent

theorem previous {d : Nat} {le : d+1 < h}
    (saved : Reserved hh v c (focus i ⟨d+1,le⟩)) :
    Reserved hh v c (focus i ⟨d,by omega⟩) := by
  obtain ⟨src,path,addr⟩ := saved
  obtain ⟨_,issued,_⟩ := path.to_root v.closed v.honest mem sent
  cases src with
  | person b idx =>
    simp only [place] at addr
    cases e : Archive.entry v.net idx <;> simp [e,personal,init,focus] at addr
  | spare j l =>
    rw [place] at addr
    split at addr <;> simp [focus,spare] at addr
  | layer j l =>
    obtain ⟨b,σ,up,_,_⟩ := issued.2.issuer v.honest issued.1
    have addr' := addr
    simp only [place] at addr
    split at addr
    · have both := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj addr)))
      obtain rfl := both.1
      have height : (v.net.materialize (v.net.dag.past j)).depth - l = d+1 :=
        congrArg Fin.val both.2
      have lt : d < (v.net.materialize (v.net.dag.past j)).depth := by omega
      exact (ok.recursive mem sent issued.1 up lt ⟨_,path,addr'⟩).1
    · contradiction

theorem lower {l d : Nat} {le : d < h} (lt : l ≤ d)
    (high : Reserved hh v c (focus i ⟨d,le⟩)) :
    Reserved hh v c (focus i ⟨l,lt.trans_lt le⟩) := by
  induction lt using Nat.decreasingInduction with
  | self => exact high
  | of_succ _ _ ih => exact previous ok mem sent ih

theorem marked_earlier {l : Fin h} (ne : i ≠ Repeated.slot q c)
    (sel : l.val < (plan q hh v c).keep i) :
    Reserved hh v c (focus i l) := by
  simp only [plan,ite_eq_right ne,Finset.lt_sup_iff] at sel
  obtain ⟨d,inD,lt⟩ := sel
  exact lower ok mem sent (Nat.le_of_lt_succ lt) (mem_levels.mp inD)

theorem marked_zero (used : 0 < (plan q hh v c).keep i) :
    Reserved hh v c (focus i ⟨0,hh⟩) := by
  by_cases eq : i = Repeated.slot q c
  · subst i
    exact ⟨_,Ancestor.focus v.honest mem sent (Nat.zero_le _),
      ok.path_place mem sent (Nat.zero_le _)⟩
  exact marked_earlier ok mem sent eq used

theorem sources : (plan q hh v c).Sources x v := by
  intro op inside b σ up tree j lt active p hp
  have parent : Reserved hh v c (focus (Repeated.slot q op)
      ⟨j+1,Nat.lt_of_le_of_lt lt (ok.row op inside b σ up).1⟩) := by
    by_cases same : Repeated.slot q op = Repeated.slot q c
    · obtain rfl := ok.bound.same inside mem same
      exact ⟨_,Ancestor.focus v.honest inside up lt, ok.path_place inside up lt⟩
    exact marked_earlier ok mem sent same active
  obtain ⟨dst,prev,saved,value⟩ := (ok.recursive mem sent inside up lt parent).2 p hp
  exact ⟨dst,prev,marks saved,value⟩

end Lineage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
