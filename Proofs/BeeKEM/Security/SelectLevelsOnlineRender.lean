module

public import Proofs.BeeKEM.Security.SelectLevelsOnlinePacket

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

variable {a : Nat} {M N : Profile m q}

theorem slot_lt {op : Nat} (q : Nat) (pos : 0 < op) (low : op < a+1) :
    (Repeated.slot q op).val < a := by
  by_cases le : op ≤ q+1
  · rw [Repeated.slot_val le]
    omega
  rw [Repeated.slot,dite_eq_right (show ¬ op-1 < q+1 by omega)]
  exact pos.trans_le (Nat.le_of_lt_succ low)

theorem Agree.grid (eq : Agree a M N) (g : MapKey P n) (x : Draw P m q h)
    (r : Plain.Grid n q h) (j : Slot q) (aux : P.PK) (d : Fin h → Bits n)
    (lt : i.val < a) : blend g M x r j aux d i = blend g N x r j aux d i := by
  funext l
  by_cases same : i = j
  · subst j
    simp only [blend,Function.update_self,eq.keep _ lt]
  simp only [blend,Function.update_of_ne same,matrix,eq.keep _ lt]

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (j : Slot q) (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (vs : Fin h → Version P) (d : Fin h → Bits n)

def driver (M : Profile m q) : Driver P n m where
  input := expose fill (book M.leaves w.1.1.1)
    (Plain.clip q h (render M hh fill j pool w.1.1.1 vs))
  test := check M (rebuild M j w.1.1.1 pool vs)
  has := known (book M.leaves w.1.1.1)
  output := Plain.read hh pad (blend g M w.1.1.1 w.2 j aux d)

theorem compare (eq : Agree a M N) (leaf : M.leaves = N.leaves) :
    Driver.Match (a+1) (driver hh g fill pad j pool w aux vs d M)
      (driver hh g fill pad j pool w aux vs d N) := by
  have tab := eq.tables j w.1.1.1 pool vs
  refine ⟨funext (fun x ↦ tab.init x),?_,?_,?_,?_,?_⟩
  · simp only [driver,expose,leaf]
  · simp only [driver,leaf]
  · intro op pos low x b
    have lt := slot_lt q pos low
    have packet := tab.packet_eq hh lt w.1.1.1 fill j x b vs
    simp only [driver,expose,Plain.clip,render,machine,packet]
  · exact fun op pos low ↦ tab.check_eq _ (slot_lt q pos low)
  intro p low
  simp only [driver,Plain.read]
  split
  · rename_i ok
    rw [eq.grid g _ _ _ _ _ (slot_lt q ok.1 low)]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
