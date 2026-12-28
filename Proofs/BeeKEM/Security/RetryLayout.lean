module

public import Proofs.BeeKEM.Security.RetryGenerator

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M u a r w : Nat}

open Neighborhood (Coord value)

def wire (m q : Nat) : Coord m q ≃ Fin (m+1+(q+1)) := finSumFinEquiv

def read (m q : Nat) (x : Fin (m+1+(q+1)) → Bool) (c : Coord m q) : Bool :=
  x (wire m q c)

variable (F : Sharing.Profiles m q L) (positive : 0 < L)

def layout : Generator m q L (m+1+(q+1)) where
  build i j x := Cover.mask i ((F i j).read (read m q x))
  active _ _ _ := by simp [Cover.mask]
  fallback := ⟨0,positive⟩

variable {F} {i : Slot q} {t : Transcript (User m)}

theorem supported (clear : (rosterLeast t.dag t.log i).OutsideWallet t.log k)
    (ok : ∃ j, Sharing.Accepts F d k i t j) :
    (layout F positive).Supports i k t d := by
  obtain ⟨j,small,⟨r,matchV⟩⟩ := ok
  let s := Pins.positions k i t
  let bind := (F i j).need s
  refine ⟨j,bind.image (wire m q),fun z ↦ r ((wire m q).symm z),
    Finset.card_image_le.trans small,?_⟩
  intro x held
  have agree : CoveringArray.Agrees bind r (read m q x) := by
    intro c hc
    have h := held _ (Finset.mem_image_of_mem (wire m q) hc)
    simpa only [read,Equiv.symm_apply_apply] using h
  apply Scan.walletRule_iff.mpr
  apply Pins.enough clear ((F i j).read (read m q x))
  exact fun c hc ↦ ((F i j).same s agree hc).trans (matchV c hc)

theorem rich_layout (pass : clear q k t = true)
    (ok : ∀ i : Slot q, Screen.Accept k i.val t → ∃ j, Sharing.Accepts F d k i t j) :
    Rich (layout F positive).menu k t (L * 2^d) :=
  (layout F positive).rich k t fun _ sc ↦ supported positive ((clear_iff t).mp pass _ sc) (ok _ sc)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
