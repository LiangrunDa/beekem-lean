module

public import Proofs.BeeKEM.Security.FlexTwinCost
public import Proofs.BeeKEM.Security.FlexVary
public import Proofs.BeeKEM.Security.LaterMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later.Meter

open Cost (Tick scanBound scan_poly collect collect_value collect_steps every every_steps)
open Cost.Repeat (locateKey locateKey_steps locateKey_value locateKey_byKey retained_length)

variable {P : Suite} {m q h : Nat} {i : Slot q} (fill : P.SK) (bk : Book P i)

def load (hh : 0 < h) (i : Slot q) (x : Draw P m q h) : Tick (Book P i) :=
  Cost.Path.table fun j : Tail i ↦ ⟨book hh i x j, 5⟩

theorem load_value (hh : 0 < h) (x : Draw P m q h) : (load hh i x).value = book hh i x :=
  Cost.Path.table_value _

theorem load_steps (hh : 0 < h) (x : Draw P m q h) : (load hh i x).steps ≤ q * 8 + 2 :=
  (Cost.Path.table_steps (p := 5) (fun _ ↦ le_rfl)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right 8 (Nat.sub_le q i.val)) 2)

theorem locate_bound (p : P.PK) : (locateKey (names bk) p).steps ≤ 7*q+5 :=
  (locateKey_steps _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 7 (Nat.sub_le q i.val)) 5)

def recognize (p : P.PK) : Tick Bool :=
  (locateKey (names bk) p).map Option.isSome

theorem recognize_value (p : P.PK) : (recognize bk p).value = known bk p := by
  simp only [recognize, Tick.map, locateKey_value, known]
  split <;> simp_all

def approved (ps : List P.PK) : Tick Bool := every ps (recognize bk)

theorem approved_value (ps : List P.PK) : (approved bk ps).value = ps.all (known bk) := by
  rw [Bool.eq_iff_iff]
  simp [approved, recognize_value, List.all_eq_true]

def release (ps : List P.PK) : Tick (List (P.PK × P.SK)) :=
  collect (fun p ↦
    let j := locateKey (names bk) p
    let value := (j.value.map (fun l ↦ (bk l).2)).getD fill
    ⟨some (p, value), j.steps + 4⟩) ps

theorem release_value (ps : List P.PK) :
    (release fill bk ps).value = ps.map fun p ↦ (p, lookup fill bk p) := by
  rw [release, collect_value]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro p _
  simp only [locateKey_byKey, lookup]

def scan (q : Nat) := scanBound (q+2) (7*q+5+4)

theorem approved_steps {ps : List P.PK} (len : ps.length ≤ q+2) :
    (approved bk ps).steps ≤ scan q :=
  every_steps len fun p _ ↦ Nat.add_le_add (locate_bound bk p) (by decide : 1 ≤ 4)

theorem release_steps {ps : List P.PK} (len : ps.length ≤ q+2) :
    (release fill bk ps).steps ≤ scan q :=
  collect_steps len fun p _ ↦ Nat.add_le_add_right (locate_bound bk p) 4

theorem scan_poly_bound {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ scan (q z)) :=
  scan_poly (pq.add (PolyBound.const 2))
    ((((PolyBound.const 7).mul pq).add (PolyBound.const 5)).add (PolyBound.const 4))

def report (s : Option (Public.Group (User m) P)) (a : User m) (ps : List (P.PK × P.SK)) :
    Snapshot (User m) P where
  seen := s.elim ∅ fun g ↦ g.inbox a
  count := s.elim 0 fun g ↦ g.count a
  publicTree := s.bind fun g ↦ if g.net.issued (g.inbox a) a = ∅ then none else some (g.tree a)
  messages := s.elim [] fun g ↦ g.history a
  held := ps

open Wide.Meter (Cache)
open Varying (clip)
open Cost.Exposed (size)
open IdealSecret

variable {n : Nat} (C : Cache P m q h) (hh : 0 < h) (k : Nat)

def input := expose fill bk (clip (C.inputs hh))

def step (s : Public.State (User m) P) (req : Request (User m)) :
    Tick (Public.Frame (User m) P × Bool) :=
  match req with
  | .compromise a =>
    let ps := (input fill bk C hh).retained s.1 k a
    let held := release fill bk ps
    let guard := approved bk ps
    let snap := report s.1 a held.value
    let ans : Public.Frame (User m) P :=
      ⟨s, .inl (.snapshot snap), 0, s.1.elim ∅ fun g ↦ g.inbox a, false⟩
    ⟨(ans, guard.value), held.steps + guard.steps + 12⟩
  | _ => (Varying.Meter.plain C hh k s req).map (fun a ↦ (a, true))

theorem step_value (s : Public.State (User m) P) (req : Request (User m))
    (cut : Nat) (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n) :
    (step fill bk C hh k s req).value =
      let a := (input fill bk C hh).plain k s req
      (a, Screen.pass (known bk) req (Varying.Meter.reply cut t value req a)) := by
  cases req with
  | compromise a =>
    simp only [step, release_value, approved_value, Screen.pass, Archive.snapshotReply,
      Varying.Meter.reply, Public.Inputs.plain, Public.Inputs.process, Public.Inputs.snapshot,
      List.all_cons, List.all_nil, Bool.and_true]
    apply Prod.ext
    · rfl
    · simp only [input, expose, List.all_map, Function.comp_def]
  | create u xs =>
    simp only [step, Tick.map, Varying.Meter.plain_value]
    rcases s with ⟨_ | g, used⟩ <;> cases xs <;> rfl
  | _ =>
    simp only [step, Tick.map, Varying.Meter.plain_value]
    rcases s with ⟨_ | g, used⟩ <;> rfl

def stepBound (q h N : Nat) := Varying.Meter.clipBound q h N + scan q + scan q + 13

theorem step_steps (s : Public.State (User m) P) (room : size s.1 ≤ q+1)
    (req : Request (User m)) :
    (step fill bk C hh k s req).steps ≤ stepBound q h (count m q h) := by
  unfold step
  split
  · rename_i a
    have len := (retained_length (input fill bk C hh) s.1 k a).trans (Nat.succ_le_succ room)
    exact (Nat.add_le_add_right (Nat.add_le_add (release_steps fill bk len)
      (approved_steps bk len)) 12).trans (by unfold stepBound; omega)
  · exact (Nat.add_le_add_right (Varying.Meter.plain_steps C hh k s room req) 1).trans
      (by unfold stepBound; omega)

theorem step_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ stepBound (q z) (h z) (N z)) :=
  let r := scan_poly_bound pq
  (((Varying.Meter.clip_poly pq ph pn).add r).add r).add (PolyBound.const 13)

end Proofs.BeeKEM.Security.Live.Wide.Later.Meter
