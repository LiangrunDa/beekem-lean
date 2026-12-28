module

public import Proofs.BeeKEM.Security.SelectLevelsCapacity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Origin Finset

variable {x : Draw P m q h} {v : BeeKEM.Sample (User m) P} {hh : 0 < h}
    {u : User m} {τ : Tape P} {c j d : Nat} {a : Address m q h} {p : P.PK}
    {s t : Security.Slot (User m)}

def owner : Address m q h → Slot q
  | .inr (.inr (r,_)) => r
  | _ => 0

theorem fiber_bound (r : Slot q) (n : Nat) (lt : n < h) (S : Finset (Address m q h))
    (all : ∀ l : Fin h, 0 < l.val → l.val ≤ n → focus r l ∈ S) :
    n ≤ (S.filter fun a ↦ owner a = r).card := by
  let low : Fin h := ⟨0,(Nat.zero_le _).trans_lt lt⟩
  let high : Fin h := ⟨n,lt⟩
  have eq : (Ioc low high).card = n := by rw [Fin.card_Ioc]; exact Nat.sub_zero _
  refine eq.ge.trans (card_le_card_of_injOn (focus r) ?_ ?_)
  · intro l mem
    exact mem_filter.mpr ⟨all l (mem_Ioc.mp mem).1 (mem_Ioc.mp mem).2,rfl⟩
  intro l _ k _ e
  exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).2

def volume (J : Finset (Slot q)) (M : Profile m q) := ∏ r ∈ J, max 1 (M.keep r)

theorem volume_bound (J : Finset (Slot q)) (M : Profile m q) :
    volume J M ≤ 2^(∑ r ∈ J, (M.keep r - 1)) := by
  unfold volume
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro j _
  cases M.keep j with
  | zero => simp
  | succ n =>
    rw [max_eq_right (Nat.succ_pos _),Nat.add_sub_cancel]
    exact Nat.lt_two_pow_self

variable (ok : Allocated hh x v) (inj : Function.Injective (table x))

include ok inj

variable (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
include mem sent

local notation "d₀" => Tree.depth (v.net.materialize (v.net.dag.past c))
local notation "M" => plan q hh v c
local notation "i" => Repeated.slot q c

local notation "S" => upstream q hh v true (τ.key (d₀))

omit inj in
theorem target_count : (d₀) ≤ ((S).filter fun a ↦ owner a = i).card := by
  apply fiber_bound i _ (ok.row c mem u τ sent).1
  intro l pos le
  have used : Reserved hh v c (focus (Repeated.slot q c) l) :=
    ⟨_,Ancestor.focus v.honest mem sent le,ok.path_place mem sent le⟩
  simpa only [focus,altitude,pos,decide_true] using root_covers mem sent used

omit inj in
theorem earlier_count {r : Slot q} (ne : r ≠ i) :
    (M).keep r - 1 ≤ ((S).filter fun a ↦ owner a = r).card := by
  have le : (M).keep r ≤ h := cap _
  apply fiber_bound _ _ (by omega)
  intro l pos hl
  have used := marked_earlier ok mem sent ne (l := l) (by omega)
  simpa only [focus,altitude,pos,decide_true] using root_covers mem sent used

theorem layer_capacity {J : Finset (Slot q)} (off : i ∉ J) :
    (d₀) + (∑ r ∈ J, ((M).keep r - 1)) + 1 ≤ 2^(d₀) := by
  have paid := upstream_bound ok inj true (issued_key mem sent (le_refl (d₀)))
  let f := fun r ↦ ((S).filter fun a ↦ owner a = r).card
  have sub : (∑ r ∈ insert i J, f r) ≤ (S).card := by
    unfold f
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  rw [sum_insert off] at sub
  have le := Nat.add_le_add (target_count ok mem sent)
    (sum_le_sum (s := J) fun r hr ↦ earlier_count ok mem sent (show r ≠ i by
      intro eq; exact off (eq ▸ hr)))
  exact (Nat.succ_le_succ (le.trans sub)).trans paid

theorem volume_capacity {J : Finset (Slot q)} (off : i ∉ J) :
    volume J (M) ≤ 2^(2^(d₀) - ((d₀)+1)) := by
  have bound := layer_capacity ok inj mem sent off
  exact (volume_bound J (M)).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage
