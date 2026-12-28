module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSync

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Public (boundary)
open Cost.Exposed (AnswerTo)
open Driver Driver.Match

variable {a k : Nat} {M N : Profile m q} {qs : List (Query (User m))}

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (j : Slot q) (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (vs : Fin h → Version P) (d : Fin h → Bits n)

theorem local_found {s : GroupAt m P} {u : User m} {p : P.PK}
    (le : boundary s ≤ a+1)
    (key : LocalKey M.leaves (driver hh g fill pad j pool w aux vs d M).input s u p) :
    Found M.leaves w.1.1.1 a p := by
  rcases key with ⟨free,rfl⟩ | ⟨op,t,pos,early,free,rfl⟩
  · refine ⟨init u,initial_lt u,free,?_⟩
    change table w.1.1.1 (init u) = rebuild M j w.1.1.1 pool vs (init u)
    have mark : M.mark (init (q := q) (h := h) u) = false := free
    simp only [rebuild,fromSlot,mark,Bool.false_eq_true,↓reduceIte,Sum.elim_inl]
  let c : Address m q h := focus (Repeated.slot q op) ⟨0,hh⟩
  refine ⟨c,(focus_lt _).mpr (slot_lt q pos (early.trans_le le)),free,?_⟩
  change table w.1.1.1 c = rebuild M j w.1.1.1 pool vs c
  have mark : M.mark c = false := free
  simp only [rebuild,fromSlot,mark,Bool.false_eq_true,↓reduceIte,Sum.elim_inl]

theorem link (eq : Agree a M N) (bound : a ≤ q+1)
    (safe : M.leaves.OutsideWallet qs k) :
    Link (a+1) k qs (driver hh g fill pad j pool w aux vs d M)
      (driver hh g fill pad j pool w aux vs d N) := by
  have tab := eq.tables j w.1.1.1 pool vs
  have common : Driver.Match (a+1) (driver hh g fill pad j pool w aux vs d M)
      (bridge (driver hh g fill pad j pool w aux vs d M)
        (driver hh g fill pad j pool w aux vs d N)) := by
    refine ⟨funext (fun x ↦ tab.init x),rfl,rfl,?_,?_,?_⟩
    · intro op pos low x t
      have lt := slot_lt q pos low
      have packet := tab.packet_eq hh lt w.1.1.1 fill j x t vs
      simp only [bridge,driver,expose,Plain.clip,render,machine,packet]
    · exact fun op pos low ↦ tab.check_eq _ (slot_lt q pos low)
    intro p low
    simp only [bridge,driver,Plain.read]
    split
    · rename_i ok
      rw [eq.grid g _ _ _ _ _ (slot_lt q ok.1 low)]
    rfl
  refine ⟨common,?_⟩
  intro s le auth log u leak
  let D := driver hh g fill pad j pool w aux vs d M
  let E := driver hh g fill pad j pool w aux vs d N
  have found : ∀ p ∈ D.input.retained s k u, Found M.leaves w.1.1.1 a p := by
    intro p mem
    exact local_found hh g fill pad j pool w aux vs d le
      (log.retained auth safe leak (le.trans (Nat.succ_le_succ bound)) mem)
  constructor
  · have initial : D.input.initial = E.input.initial := common.initial
    have same : E.input.retained s k u = D.input.retained s k u := by
      simp only [Public.Inputs.retained,initial]
    change D.input.compromise u (D.input.retained s k u) = E.input.compromise u (E.input.retained s k u)
    rw [same]
    apply List.map_congr_left
    exact fun p hp ↦ congrArg (Prod.mk p) ((found p hp).lookup eq fill)
  have lists : Screen.Lists D.input := Select.lists _ _ _
  exact (Screen.snapshot_pass (n := n) D.has lists s u (k := k)).mpr
    (fun p hp ↦ (found p hp).recognized) |>.trans
    ((Screen.snapshot_pass (n := n) E.has lists s u (k := k)).mpr
      (fun p hp ↦ ((found p hp).transfer eq).recognized)).symm

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
