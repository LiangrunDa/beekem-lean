module

public import Proofs.BeeKEM.Security.SelectLevelsCrossed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Wallet

open Neighborhood (Coord value distance delta mem_delta inter)
variable {M N : Mask m q} {k : Nat} {i j : Slot q} {t : Transcript (User m)}

open Lottery.Pins (positions)

variable {a : Coord m q} {R : Nat}

theorem necessary_earlier (need : a ∈ necessary i t) :
    (serial m q).place a < (serial m q).place (.inr i) := by
  obtain ⟨ne,hit⟩ := mem_necessary.mp need
  rcases a with x|j
  · exact x.isLt.trans_le (Nat.le_add_right _ _)
  have le : j ≤ i := (rosterLeast_row.mp hit).depends.le
  exact Nat.add_lt_add_left (show j.val < i.val from lt_of_le_of_ne le
    (fun eq ↦ ne (congrArg Sum.inr (Fin.ext eq)))) _

theorem cover_value (early : (serial m q).place a < (serial m q).place (.inr i))
    (v : Coord m q → Bool) : value (Cover.mask i v) a = v a := by
  rcases a with _|j
  · rfl
  have lt : j < i := Nat.lt_of_add_lt_add_left (show (m+1)+j.val < (m+1)+i.val from early)
  simp [value,Cover.mask,lt,lt.ne]

theorem forced_position (early : (serial m q).place a < (serial m q).place (.inr i))
    (forced : a ∈ necessary i t ∨ a ∈ excluded k i t) : a ∈ positions k i t := by
  by_contra absent
  let M := rosterLeast t.dag t.log i
  let v := Lottery.Pins.flip (value M) a
  obtain ⟨on,ok⟩ := Lottery.Pins.free.mp absent
  have active : (Cover.mask i v).row i = true := by simp [Cover.mask]
  have sub : Neighborhood.Sub M (Cover.mask i v) := rosterLeast_subset on active
  have eq : value (Cover.mask i v) a = !(value M a) := by
    rw [cover_value early]
    simp [v,Lottery.Pins.flip]
  rcases forced with need|denied
  · have yes : value M a = true := (mem_necessary.mp need).2
    have same := sub.atCoord a yes
    simp [eq,yes] at same
  have ban := (mem_excluded.mp denied).2
  have no : value M a = false := Bool.eq_false_iff.mpr fun yes ↦
    Bool.false_ne_true (ban.symm.trans ((sub_greatest on ok).atCoord a (sub.atCoord a yes)))
  rw [no] at eq
  exact Bool.false_ne_true (ban.symm.trans ((sub_greatest on ok).atCoord a eq))

theorem crossed_positions (free : ¬ Blocked k i t) (hit : Crossed (serial m q) R k i t) :
    (R+1)+(R+1) ≤ (positions k i t).card := by
  obtain ⟨E,card,left,right,ok⟩ := hit
  have sep : Disjoint (E.image Prod.fst) (E.image Prod.snd) := by
    refine Finset.disjoint_left.mpr ?_
    intro c ha hb
    obtain ⟨x,mem,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,inY,eq⟩ := Finset.mem_image.mp hb
    exact Finset.disjoint_left.mp (separated free) (ok x mem).1 (eq ▸ (ok y inY).2.1)
  have sub : E.image Prod.fst ∪ E.image Prod.snd ⊆ positions k i t := by
    intro c mem
    rcases Finset.mem_union.mp mem with l|r
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp l
      obtain ⟨a,b,le⟩ := ok x hx
      exact forced_position (le.trans_lt (necessary_earlier b)) (.inr a)
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp r
    have need := (ok x hx).2.1
    exact forced_position (necessary_earlier need) (.inl need)
  have le := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint sep,Finset.card_image_of_injOn left,
    Finset.card_image_of_injOn right,card] at le

theorem crossed_length (score : Screen.Accept k i.val t) (free : ¬ Blocked k i t)
    (hit : Crossed (serial m q) R k i t) : 2*R+4 ≤ t.log.length := by
  obtain ⟨u,c,ask⟩ := score.2.1
  obtain ⟨v,up⟩ := score.2.2
  have few := Cover.count_marked i t.log u v c ask up
  have marked := (crossed_positions free hit).trans
    (Finset.card_le_card (Lottery.Pins.subset (not_not.mp (mt blocked_iff.mpr free))))
  omega

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
