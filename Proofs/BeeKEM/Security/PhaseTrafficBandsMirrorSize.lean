module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorEncode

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

def InPage (p : Page m q) (i : Wide.Slot q) : Prop :=
  p.2.1.val ≤ i.val+1 ∧ i.val+1 ≤ p.2.2.val

def Names (qs : List (Query (User m))) (X Y : Mask m q) (p : Page m q) (z : User m × Nat) : Prop :=
  p.1.1 = z.1 ∧ ((∃ i ∈ owned qs X z.1, rank qs Y z.1 i = z.2 ∧ InPage p i) ∨
    (owned qs X z.1 = ∅ ∧ z.2 = 0))

theorem author_unique (actual : Serial 1 qs) (u v : User m)
    (a : Query.update u (i.val+1) ∈ qs) (b : Query.update v (i.val+1) ∈ qs) : u = v :=
  Query.update.inj (Option.some.inj (((actual.last_update (s := i) u).mpr a).symm.trans
    ((actual.last_update (s := i) v).mpr b))) |>.1

theorem names_label (actual : Serial 1 t.log) (ok : matchesBook t c X Y)
    (p : User m × Nat) (hit : p ∈ labels t.log X Y) :
    ∃ l, Names t.log X Y (c l) p := by
  rcases p with ⟨u,n⟩
  rcases mem_classes.mp (mem_labels.mp hit) with ⟨i,hi,rank⟩ | ⟨none,sel,eq⟩
  · obtain ⟨bit,up⟩ := mem_owned.mp hi
    obtain ⟨l,rot,inside⟩ := (page_row actual).mp (ok.1.2 i bit)
    exact ⟨l,author_unique actual _ _ rot up,.inl ⟨i,hi,rank,inside⟩⟩
  · obtain ⟨l,owner,_⟩ := page_initial.mp (ok.1.1 u sel)
    exact ⟨l,owner,.inr ⟨none,eq⟩⟩

theorem one_rank (actual : Serial 1 t.log) (ok : matchesBook t c X Y)
    (owner : (c l).1.1 = x) (a : InPage (c l) i) (b : InPage (c l) j) (le : i ≤ j) :
    rank t.log Y x i = rank t.log Y x j := by
  apply rank_eq le
  intro z mark lt hi
  obtain ⟨sel,up⟩ := mem_owned.mp mark
  exact (plain_row c actual).mp (ok.2.2 z sel) l (owner.symm ▸ up)
    (a.1.trans (Nat.succ_le_succ lt.le)) ((Nat.succ_le_succ hi).trans b.2)

theorem one_name (actual : Serial 1 t.log) (ok : matchesBook t c X Y)
    {p p' : User m × Nat} (a : Names t.log X Y (c l) p)
    (b : Names t.log X Y (c l) p') : p = p' := by
  rcases p with ⟨x,d⟩
  rcases p' with ⟨y,e⟩
  obtain ⟨hx,left⟩ := a
  obtain ⟨hy,right⟩ := b
  change (c l).1.1 = x at hx
  change (c l).1.1 = y at hy
  subst x y
  rcases left with ⟨i,hi,di,a⟩|⟨nil,zero⟩ <;> rcases right with ⟨j,hj,ej,b⟩|⟨nil',zero'⟩
  · have eq := le_total i j |>.elim (one_rank actual ok rfl a b)
      (fun le ↦ (one_rank actual ok rfl b a le).symm)
    exact Prod.ext rfl (di.symm.trans (eq.trans ej))
  · exact False.elim ((Finset.ne_empty_of_mem hi) nil')
  · exact False.elim ((Finset.ne_empty_of_mem hj) nil)
  · exact Prod.ext rfl (zero.trans zero'.symm)

theorem labels_bound (actual : Serial 1 t.log) (ok : matchesBook t c X Y) :
    (labels t.log X Y).card ≤ r := by
  have choose (p : labels t.log X Y) := names_label actual ok p.val p.property
  let f : labels t.log X Y → Fin r := fun p ↦ (choose p).choose
  have witness (p : labels t.log X Y) : Names t.log X Y (c (f p)) p.val := (choose p).choose_spec
  have inj : Function.Injective f := by
    intro p p' eq
    exact Subtype.ext (one_name actual ok (witness p) (eq.symm ▸ witness p'))
  simpa using Fintype.card_le_of_injective f inj

theorem representable_iff (actual : Serial 1 t.log) (active : Active X t.log)
    (disjoint : Sub X (flip Y)) :
    (∃ c : Book m q r, matchesBook t c X Y) ↔ (labels t.log X Y).card ≤ r :=
  ⟨fun ⟨_,ok⟩ ↦ labels_bound actual ok,
    fun size ↦ ⟨_,print_ok actual active disjoint size⟩⟩

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
