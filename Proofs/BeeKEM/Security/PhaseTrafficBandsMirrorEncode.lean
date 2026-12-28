module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorClasses

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

def directory (qs : List (Query (User m))) (X Y : Mask m q) : List (User m × Nat) :=
  (((labels qs X Y).map toLex.toEmbedding).sort (· ≤ ·)).map ofLex

theorem directory_length : (directory qs X Y).length = (labels qs X Y).card := by
  simp [directory]

theorem directory_has (hit : (x,d) ∈ labels qs X Y) : (x,d) ∈ directory qs X Y := by
  exact List.mem_map.mpr ⟨toLex (x,d),Finset.mem_sort (· ≤ ·) |>.mpr
    (Finset.mem_map.mpr ⟨_,hit,rfl⟩),rfl⟩

def catalog (r : Nat) (qs : List (Query (User m))) (X Y : Mask m q) (l : Fin r) : User m × Nat :=
  let vals := directory qs X Y
  if h : l.val < vals.length then vals[l.val] else (0,0)

theorem catalog_full (h : (labels qs X Y).card ≤ r) (hit : (x,d) ∈ labels qs X Y) :
    ∃ l, catalog r qs X Y l = (x,d) := by
  obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp (directory_has hit)
  let j : Fin r := ⟨n,lt.trans_le (directory_length.le.trans h)⟩
  refine ⟨j,?_⟩
  rw [catalog,dite_eq_left (show j.val < (directory qs X Y).length from lt)]
  exact eq

def page (qs : List (Query (User m))) (X Y : Mask m q) (p : User m × Nat) : Page m q :=
  ((p.1,if X.initial p.1 then 1 else 0),ends q (span qs X Y p.1 p.2))

def printBook (r : Nat) (qs : List (Query (User m))) (X Y : Mask m q) : Book m q r :=
  fun l ↦ page qs X Y (catalog r qs X Y l)

theorem print_covers (actual : Serial 1 t.log) (active : Active X t.log)
    (h : (labels t.log X Y).card ≤ r) :
    Sub X (flip (plain t (printBook r t.log X Y))) := by
  constructor
  · intro u needed
    obtain ⟨n,hit⟩ := leaf_label (qs := t.log) (Y := Y) needed
    obtain ⟨l,eq⟩ := catalog_full h hit
    apply page_initial.mpr
    exact ⟨l,by simp [printBook,page,eq,needed]⟩
  · intro i needed
    obtain ⟨x,up⟩ := active i needed
    have hit : i ∈ owned t.log X x := mem_owned.mpr ⟨needed,up⟩
    obtain ⟨l,eq⟩ := catalog_full h (row_label hit)
    apply (page_row actual).mpr
    refine ⟨l,?_⟩
    simp only [printBook,eq,page]
    exact ⟨up,span_inside (mem_span.mpr ⟨i,hit,rfl,rfl⟩)⟩

theorem print_avoids (actual : Serial 1 t.log) (disjoint : Sub X (flip Y)) :
    Sub Y (plain t (printBook r t.log X Y)) := by
  constructor
  · intro u bit
    apply (plain_initial _).mpr
    intro l eq
    change (catalog r t.log X Y l).1 = u at eq
    have ne := sub_flip.mp disjoint |>.1 _ bit
    change (!X.initial u) = true at ne
    simp only [Bool.not_eq_true'] at ne
    simp [printBook,page,eq,ne]
  · intro i bit
    apply (plain_row _ actual).mpr
    intro l up lo hi
    let p := catalog r t.log X Y l
    exact span_avoids (d := p.2) (i := i) (x := p.1) (qs := t.log)
      disjoint (mem_owned.mpr ⟨bit,up⟩) lo hi

theorem print_ok (actual : Serial 1 t.log) (active : Active X t.log)
    (disjoint : Sub X (flip Y)) (h : (labels t.log X Y).card ≤ r) :
    matchesBook t (printBook r t.log X Y) X Y :=
  ⟨print_covers actual active h,print_avoids actual disjoint⟩

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
