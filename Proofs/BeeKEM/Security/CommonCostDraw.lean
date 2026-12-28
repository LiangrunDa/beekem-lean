module

public import Proofs.BeeKEM.Security.CommonMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Menu

variable {m q w L : Nat} (C : Menu m q w) (Lpos : 0 < L) (s : Fin (w^L))

def draw : Menu m q L where
  mask j := C.mask (finFunctionFinEquiv.symm s j)
  fallback := ⟨0,Lpos⟩

theorem draw_mask (i : Fin L) :
    (C.draw Lpos s).mask i = C.mask (finFunctionFinEquiv.symm s i) := rfl

theorem draw_ids (t : Fin L → Fin w) (i : Fin L) :
    (C.draw Lpos (finFunctionFinEquiv t)).mask i = C.mask (t i) := by
  rw [draw_mask,Equiv.symm_apply_apply]

theorem draw_chosen (k : Nat) (use : Access m) (t : Transcript (User m)) :
    (C.draw Lpos s).chosen k use t = true ↔
      ∃ i : Fin L, ValidMask use k t (C.mask (finFunctionFinEquiv.symm s i)) :=
  (C.draw Lpos s).chosen_iff k use t

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Menu
