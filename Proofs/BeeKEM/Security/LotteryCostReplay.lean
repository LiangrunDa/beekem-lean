module

public import Proofs.BeeKEM.Security.LotteryCostIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open Cost (Tick divide divide_value divide_steps divideBound divide_poly)

variable {U : Type} [DecidableEq U] {q N H : Nat}
    (g : DAG) (qs : List (Query U)) (x : U)

def history (base : Option Nat) (s : View) : Tick (Option Nat) :=
  if hs : s.Nonempty then
    let div := divide g s
    let old := history base div.value.1
    let z := group qs x div.value.2 old.value
    ⟨z.value, div.steps + old.steps + z.steps + 2⟩
  else ⟨base, 1⟩
termination_by s.card
decreasing_by
  simp only [divide_value]
  exact Finset.card_lt_card (g.prior_lt hs)

theorem history_value (c : Nat) (s : View) :
    (history g qs x (Roster.start g qs c x) s).value = Roster.replay g qs c s x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [history, Roster.replay]
    by_cases hs : s.Nonempty
    · simp only [dite_eq_left hs, divide_value, ih _ (g.prior_lt hs), group_value]
    · simp only [dite_eq_right hs]

def roundBound (N H : Nat) := divideBound H + groupBound N H + 2

theorem history_steps (base : Option Nat) (s : View) (len : qs.length ≤ N) (cap : s.card ≤ H) :
    (history g qs x base s).steps ≤ s.card * roundBound N H + 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt : (g.prior s).card < s.card := Finset.card_lt_card (g.prior_lt hs)
      have old := ih _ (g.prior_lt hs) (lt.le.trans cap)
      have span : (g.batch s).sort.length ≤ H := by
        rw [Finset.length_sort]
        exact (Finset.card_le_card (g.batch_sub s)).trans cap
      have next := group_steps qs x _ (history g qs x base (g.prior s)).value len span
      have total := Nat.mul_le_mul_right (roundBound N H) lt
      rw [Nat.succ_mul] at total
      rw [history, dite_eq_left hs]
      simp only [divide_value]
      exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (divide_steps g cap) old)
        next) 2).trans (by unfold roundBound at total ⊢; omega)
    · rw [history, dite_eq_right hs]
      exact Nat.le_add_left 1 _

omit [DecidableEq U] in
theorem ancestors (i : Slot q) : (g.past (i.val+1)).card ≤ q+1 := by
  have sub : g.past (i.val+1) ⊆ Finset.range (q+1) :=
    fun _ h ↦ Finset.mem_range.mpr ((g.ranked h).trans_le i.isLt)
  exact (Finset.card_le_card sub).trans (Finset.card_range _).le

def stamp (i : Slot q) : Tick (Option Nat) :=
  let c := i.val+1
  let first := read qs (Roster.first g c)
  let init := if first.value.map Roster.Event.author = some x then some 0 else none
  let z := history g qs x init (g.past c)
  ⟨z.value, first.steps + 3*(g.past c).card + z.steps + 10⟩

theorem stamp_value (i : Slot q) :
    (stamp g qs x i).value = Roster.stamp g qs (i.val+1) x := by
  simp only [stamp, read_value, Roster.stamp]
  exact history_value g qs x _ _

def report (i : Slot q) : Tick (Option (Option Nat)) :=
  let z := stamp g qs x i
  let j := (z.value.getD 0)-1
  let ev := read qs j
  let addr := z.value.map fun k ↦ match k with
    | 0 => none
    | _+1 => match ev.value with
      | some (.update _) => some j
      | _ => none
  ⟨addr, z.steps + ev.steps + 9⟩

theorem report_value (i : Slot q) :
    (report g qs x i).value = Roster.source g qs (i.val+1) x := by
  simp only [report, stamp_value, read_value, Roster.source]
  cases Roster.stamp g qs (i.val+1) x with
  | none => rfl
  | some k => cases k <;> rfl

def stampBound (N H : Nat) := readBound N + 3*H + (H * roundBound N H + 1) + 10

def reportBound (N q : Nat) := stampBound N (q+1) + readBound N + 9

theorem stamp_steps (i : Slot q) (len : qs.length ≤ N) :
    (stamp g qs x i).steps ≤ stampBound N (q+1) := by
  apply Nat.add_le_add_right _ 10
  apply Nat.add_le_add (Nat.add_le_add (read_steps qs _ len) (Nat.mul_le_mul_left 3 (ancestors g i)))
  exact (history_steps g qs x _ _ len (ancestors g i)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (ancestors g i)) 1)

theorem report_steps (i : Slot q) (len : qs.length ≤ N) :
    (report g qs x i).steps ≤ reportBound N q :=
  Nat.add_le_add_right (Nat.add_le_add (stamp_steps g qs x i len) (read_steps qs _ len)) 9

theorem report_poly {N q : Nat → Nat} (pn : PolyBound N) (pq : PolyBound q) :
    PolyBound (fun z ↦ reportBound (N z) (q z)) :=
  let cap := pq.add (PolyBound.const 1)
  let unit := ((divide_poly cap).add (group_poly pn cap)).add (PolyBound.const 2)
  let hist := (cap.mul unit).add (PolyBound.const 1)
  let stamp := (((read_poly pn).add ((PolyBound.const 3).mul cap)).add hist).add (PolyBound.const 10)
  (stamp.add (read_poly pn)).add (PolyBound.const 9)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
