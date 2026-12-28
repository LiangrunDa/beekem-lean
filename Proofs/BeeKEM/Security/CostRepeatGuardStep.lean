module

public import Proofs.BeeKEM.Security.CostRepeatGuardMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat.Guard.Cache

open Live
open _root_.Proofs.BeeKEM.Security.Live.Repeated

variable {P : Suite} {q : Nat} {i : Slot q}
    (c : Cache P q) (u : Bool) (r : Earlier i) (side : Draw P q) (k : Nat)

def chosen : Option (Public.Group Bool P) → Request Bool → Tick Bool
  | some g, .update a =>
    let t := g.tree a
    if (t.key a).isSome = true ∧ g.rank = i.val + 1 then
      let test := c.approve u r ⟨a, g.rank, t⟩
      ⟨test.value, test.steps + 7⟩
    else ⟨true, 7⟩
  | _, _ => ⟨true, 2⟩

theorem chosen_value (s : Option (Public.Group Bool P)) (req : Request Bool) :
    (c.chosen u r s req).value = Public.permits i.val (fun p ↦ (c.approve u r p).value) s req := by
  cases req with
  | update a =>
    cases s with
    | none => rfl
    | some g =>
      simp only [chosen, Public.permits]
      split <;> rfl
  | _ => cases s <;> rfl

theorem chosen_steps (s : Option (Public.Group Bool P)) (req : Request Bool) :
    (c.chosen u r s req).steps ≤ 7 * (q+1) + 20 := by
  cases req with
  | update a =>
    cases s with
    | none => exact (show 2 ≤ _ from by omega)
    | some g =>
      simp only [chosen]
      split
      · exact (Nat.add_le_add_right (c.approve_steps _ _ _) 7).trans (by omega)
      · exact (show 7 ≤ _ from by omega)
  | _ => cases s <;> exact (show 2 ≤ _ from by omega)

def allowed (i : Slot q) (s : Option (Public.Group Bool P)) :
    Request Bool → Tick Bool
  | .compromise a =>
    let ps := (c.inputs u i side).retained s k a
    let ok := every ps (give side a)
    ⟨ok.value, ok.steps + 3⟩
  | _ => ⟨true, 1⟩

theorem allowed_value (s : Option (Public.Group Bool P)) (req : Request Bool) :
    (c.allowed u side k i s req).value =
      (c.inputs u i side).checkHeld k (Repeated.Guard.give side) s req := by
  cases req with
  | compromise a =>
    rw [Bool.eq_iff_iff]
    simp [allowed, give_value, Public.Inputs.checkHeld, Public.Inputs.release]
  | _ => rfl

def allowBound (q : Nat) := scanBound (q+2) (7 * (q+2) + 7) + 3

theorem allowed_steps {s : Option (Public.Group Bool P)} (room : Exposed.size s ≤ q+1)
    (req : Request Bool) : (c.allowed u side k i s req).steps ≤ allowBound q := by
  cases req with
  | compromise a =>
    have len := (retained_length (c.inputs u i side) s k a).trans (Nat.succ_le_succ room)
    exact Nat.add_le_add_right (every_steps len (fun _ _ ↦ give_steps side a _)) 3
  | _ => exact (show 1 ≤ _ from by unfold allowBound; omega)

def gate (s : Option (Public.Group Bool P)) (req : Request Bool) : Tick Bool :=
  let test := c.chosen u r s req
  if test.value then
    let ok := c.allowed u side k i s req
    ⟨ok.value, test.steps + ok.steps + 1⟩
  else ⟨false, test.steps + 1⟩

theorem gate_value (s : Option (Public.Group Bool P)) (req : Request Bool) :
    (c.gate u r side k s req).value =
      (Public.permits i.val (fun p ↦ (c.approve u r p).value) s req &&
        (c.inputs u i side).checkHeld k (Repeated.Guard.give side) s req) := by
  simp only [gate, chosen_value, allowed_value]
  split <;> simp_all

def gateBound (q : Nat) := 7 * (q+1) + 20 + allowBound q + 1

theorem gate_steps {s : Option (Public.Group Bool P)} (room : Exposed.size s ≤ q+1)
    (req : Request Bool) : (c.gate u r side k s req).steps ≤ gateBound q := by
  have chk := c.chosen_steps u r s req
  simp only [gate]
  split
  · exact Nat.add_le_add_right (Nat.add_le_add chk (c.allowed_steps u side k room req)) 1
  · exact (Nat.add_le_add_right chk 1).trans (by unfold gateBound; omega)

def report (s : Option (Public.Group Bool P)) (a : Bool) (ps : List (P.PK × P.SK)) :
    Snapshot Bool P where
  seen := s.elim ∅ fun g ↦ g.inbox a
  count := s.elim 0 fun g ↦ g.count a
  publicTree := s.bind fun g ↦ if g.net.issued (g.inbox a) a = ∅ then none else some (g.tree a)
  messages := s.elim [] fun g ↦ g.history a
  held := ps

def plain (i : Slot q) (s : Public.State Bool P) (req : Request Bool) :
    Tick (Public.Frame Bool P) :=
  let I := c.inputs u i side
  match req with
  | .compromise a =>
    let keys := release side a (I.retained s.1 k a)
    let snap := report s.1 a keys.value
    ⟨⟨s, .inl (.snapshot snap), 0, s.1.elim ∅ fun g ↦ g.inbox a, false⟩, keys.steps + 9⟩
  | .update a =>
    match s.1 with
    | none => ⟨I.plain k s req, 5⟩
    | some g =>
      let t := g.tree a
      if (t.key a).isSome then
        let pk := (t.key (!a)).getD c.selected.personal
        let update := c.patch u i side a (slot q g.rank) pk
        let ans := g.issue a (.update a update.value (t.direct a))
        ⟨⟨(ans.state, s.2), .inl ans.reply, ans.op, ans.seen, false⟩, update.steps + 13⟩
      else ⟨I.plain k s req, 9⟩
  | _ => ⟨I.plain k s req, 7⟩

theorem plain_value (s : Public.State Bool P) (req : Request Bool) :
    (c.plain u side k i s req).value = (c.inputs u i side).plain k s req := by
  cases req with
  | update a =>
    obtain ⟨g, used⟩ := s
    cases g with
    | none => rfl
    | some g =>
      simp only [plain, Public.Inputs.plain, Public.Inputs.process]
      split <;> rfl
  | _ => rfl

def plainBound (q : Nat) := releaseBound q + (7 * (q+1) + 50) + 13

theorem plain_steps (s : Public.State Bool P) (room : Exposed.size s.1 ≤ q+1) (req : Request Bool) :
    (c.plain u side k i s req).steps ≤ plainBound q := by
  have small : 13 ≤ plainBound q := by unfold plainBound; omega
  cases req with
  | compromise a =>
    have len := (retained_length (c.inputs u i side) s.1 k a).trans (Nat.succ_le_succ room)
    exact (Nat.add_le_add_right (release_steps side a len) 9).trans
      (by unfold plainBound; omega)
  | update a =>
    simp only [plain]
    split
    · exact (show 5 ≤ _ from by omega)
    · split
      · exact (Nat.add_le_add_right (c.patch_steps (i := i) u side _ _ _) 13).trans
          (by unfold plainBound; omega)
      · exact (show 9 ≤ _ from by omega)
  | _ => exact (show 7 ≤ _ from by omega)

theorem gate_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ gateBound (q z)) :=
  let m := hq.add (PolyBound.const 2)
  let one := hq.add (PolyBound.const 1)
  let test := (scan_poly m (((PolyBound.const 7).mul m).add (PolyBound.const 7))).add
    (PolyBound.const 3)
  ((((PolyBound.const 7).mul one).add (PolyBound.const 20)).add test).add (PolyBound.const 1)

theorem plain_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ plainBound (q z)) :=
  ((release_poly hq).add
    (((PolyBound.const 7).mul (hq.add (PolyBound.const 1))).add (PolyBound.const 50))).add
      (PolyBound.const 13)

end Proofs.BeeKEM.Security.Cost.Repeat.Guard.Cache
