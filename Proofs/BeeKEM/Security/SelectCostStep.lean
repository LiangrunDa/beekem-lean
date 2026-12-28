module

public import Proofs.BeeKEM.Security.SelectCostRows
public import Proofs.BeeKEM.Security.RawPlainRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open Cost (Tick scanBound scan_poly collect collect_value collect_steps every every_steps)
open Cost.Repeat (retained_length)
open Cost.Exposed (size)
open Wide.Meter (Cache)
open Varying.Meter (reply)
open Later.Meter (report)
open IdealSecret

variable {P : Suite} {m q h n N : Nat} (M : Mask m q) (fill : P.SK) (bk : Book P)

def approved (ps : List P.PK) : Tick Bool :=
  every ps fun p ↦ (access bk p).map Option.isSome

theorem approved_value (ps : List P.PK) : (approved bk ps).value = ps.all (known bk) := by
  rw [Bool.eq_iff_iff]
  simp [approved, Tick.map, access_known, List.all_eq_true]

def release (ps : List P.PK) : Tick (List (P.PK × P.SK)) :=
  collect (fun p ↦
    let a := access bk p
    ⟨some (p, (a.value.map Prod.snd).getD fill), a.steps + 4⟩) ps

theorem release_value (ps : List P.PK) :
    (release fill bk ps).value = ps.map fun p ↦ (p, lookup fill bk p) := by
  rw [release, collect_value]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro p _
  simp only [access_key]

def scan (q N : Nat) := scanBound (q+2) (scanBound N 2+4)

theorem approved_steps (cap : bk.length ≤ N) {ps : List P.PK} (len : ps.length ≤ q+2) :
    (approved bk ps).steps ≤ scan q N :=
  every_steps len fun p _ ↦ Nat.add_le_add (access_steps bk cap p) (by decide : 1 ≤ 4)

theorem release_steps (cap : bk.length ≤ N) {ps : List P.PK} (len : ps.length ≤ q+2) :
    (release fill bk ps).steps ≤ scan q N :=
  collect_steps len fun p _ ↦ Nat.add_le_add_right (access_steps bk cap p) 4

theorem scan_poly_bound {q N : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ scan (q z) (N z)) :=
  scan_poly (pq.add (PolyBound.const 2)) ((scan_poly pn (PolyBound.const 2)).add (PolyBound.const 4))

variable (C : Cache P m q h) (hh : 0 < h) (k cut : Nat)
    (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n)

def input := expose fill bk (Plain.clip q h (publicInputs M hh C))

def patch (g : Public.Group (User m) P) (u : User m) : Tick (Patch P) :=
  let s := Repeated.slot q g.rank
  let a := build M hh C.book s u (g.tree u) (C.rows s)
  let d := Plain.width q h g.rank (g.tree u).depth
  ⟨⟨a.value.personal, (a.value.layers.reverse.take d).reverse⟩,
    a.steps + 3 * a.value.layers.length + 11⟩

theorem patch_value (g : Public.Group (User m) P) (u : User m) :
    (patch M C hh g u).value = (Plain.clip q h (publicInputs M hh C)).patch u g.rank (g.tree u) := by
  simp only [patch, build_value, publicInputs, Plain.clip, machine]

theorem patch_steps (g : Public.Group (User m) P) (u : User m) (room : g.seen.card ≤ q+1) :
    (patch M C hh g u).steps ≤ buildBound q h (count m q h) + 3*h + 11 := by
  unfold patch
  simp only [build_value, packet, List.length_reverse, List.length_ofFn]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (build_steps M hh C.book _ u (g.tree u) (Wide.Meter.fits room u) _) _) _

theorem inspect_patch (g : Public.Group (User m) P) (u : User m) (room : g.seen.card ≤ q+1) :
    (inspect M C.book g.rank (patch M C hh g u).value).steps ≤ inspectBound q h (count m q h) := by
  apply inspect_steps
  · simp [patch, build_value, packet]
  · simp only [patch, build_value]
    exact box_limit M hh C.book _ u _ (Wide.Meter.fits room u) _ _

def step (s : Public.State (User m) P) (req : Request (User m)) :
    Tick (Public.Frame (User m) P × Bool) :=
  match req, s.1 with
  | .compromise a, _ =>
    let ps := (input M fill bk C hh).retained s.1 k a
    let held := release fill bk ps
    let guard := approved bk ps
    let snap := report s.1 a held.value
    let ans : Public.Frame (User m) P :=
      ⟨s, .inl (.snapshot snap), 0, s.1.elim ∅ fun g ↦ g.inbox a, false⟩
    ⟨(ans, guard.value), held.steps + guard.steps + 12⟩
  | .update u, some g =>
    if ((g.tree u).key u).isSome then
      let a := patch M C hh g u
      let guard := inspect M C.book g.rank a.value
      let o := g.issue u (.update u a.value ((g.tree u).direct u))
      ⟨(⟨(o.state, s.2), .inl o.reply, o.op, o.seen, false⟩, guard.value),
        a.steps + guard.steps + 15⟩
    else ⟨(⟨(some g, s.2), .inl .denied, 0, ∅, false⟩, true), 6⟩
  | _, _ => ⟨((input M fill bk C hh).plain k s req, true), 9⟩

theorem step_value (s : Public.State (User m) P) (req : Request (User m)) :
    (step M fill bk C hh k s req).value =
      let a := (input M fill bk C hh).plain k s req
      let y := reply cut t value req a
      (a, Gate.pass (check M C.book) req y && Screen.pass (known bk) req y) := by
  cases req with
  | compromise a =>
    simp only [step, release_value, approved_value, Gate.pass, Bool.true_and, Screen.pass,
      Archive.snapshotReply, reply, Public.Inputs.plain, Public.Inputs.process, Public.Inputs.snapshot,
      List.all_cons, List.all_nil, Bool.and_true]
    apply Prod.ext
    · rfl
    · simp only [input, expose, List.all_map, Function.comp_def]
  | update u =>
    rcases s with ⟨_ | g, used⟩
    · rfl
    simp only [step, patch_value, inspect_value, Public.Inputs.plain, Public.Inputs.process]
    split
    · simp only [Gate.pass, Screen.pass, Archive.snapshotReply, reply, Public.Group.issue,
        Public.Group.entry, Public.Group.publish, Public.Group.network, ↓reduceIte, List.all_nil,
        Bool.and_true]
      rfl
    · rfl
  | _ => rfl

def stepBound (q h N : Nat) :=
  buildBound q h N + 3*h + 11 + inspectBound q h N + scan q N + scan q N + 15

theorem step_steps (cap : bk.length ≤ count m q h) (s : Public.State (User m) P)
    (room : size s.1 ≤ q+1) (req : Request (User m)) :
    (step M fill bk C hh k s req).steps ≤ stepBound q h (count m q h) := by
  unfold step
  split
  · rename_i a
    have len := (retained_length (input M fill bk C hh) s.1 k a).trans (Nat.succ_le_succ room)
    exact (Nat.add_le_add_right (Nat.add_le_add (release_steps fill bk cap len)
      (approved_steps bk cap len)) 12).trans (by unfold stepBound; omega)
  · rename_i u g eq
    rw [eq] at room
    split
    · exact (Nat.add_le_add_right (Nat.add_le_add (patch_steps M C hh g u room)
        (inspect_patch M C hh g u room)) 15).trans (by unfold stepBound; omega)
    · change 6 ≤ _
      unfold stepBound
      omega
  · change 9 ≤ _
    unfold stepBound
    omega

theorem step_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ stepBound (q z) (h z) (N z)) :=
  let r := scan_poly_bound pq pn
  let patch := ((build_poly pq ph pn).add ((PolyBound.const 3).mul ph)).add (PolyBound.const 11)
  (((patch.add (inspect_poly pq ph pn)).add r).add r).add (PolyBound.const 15)

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
