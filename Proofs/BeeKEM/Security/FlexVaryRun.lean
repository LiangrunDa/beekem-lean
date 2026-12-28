module

public import Proofs.BeeKEM.Security.ExportWide
public import Proofs.BeeKEM.Security.VaryMachine
public import Proofs.BeeKEM.Security.FlexEfficient

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying.Meter

open Cost (Tick ViewBound checkBound check_poly)
open Cost.Exposed (size AnswerTo)
open Wide.Meter (Cache Handler buildBound build_poly)

variable {P : Suite} {n m q h l : Nat} (C : Cache P m q h) (hh : 0 < h) (k : Nat)

def patch (u : User m) (g : Public.Group (User m) P) : Tick (Patch P) :=
  let a := Wide.Meter.patch C hh u g
  let path := (a.value.layers.reverse.take (g.tree u).depth).reverse
  ⟨⟨a.value.personal, path⟩, a.steps + 3 * a.value.layers.length + 6⟩

theorem patch_value (u : User m) (g : Public.Group (User m) P) :
    (patch C hh u g).value = (clip (C.inputs hh)).patch u g.rank (g.tree u) := by
  simp only [patch, Wide.Meter.patch_value, clip]

def clipBound (q h N : Nat) := buildBound q h N + 3 * h + 6

theorem patch_steps (u : User m) (g : Public.Group (User m) P) (room : g.seen.card ≤ q+1) :
    (patch C hh u g).steps ≤ clipBound q h (count m q h) := by
  have len : (Wide.Meter.patch C hh u g).value.layers.length = h := by
    simp [Wide.Meter.patch_value, Cache.inputs, machine, packet]
  rw [patch]
  simp only [len]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Wide.Meter.patch_steps C hh u g room) _) _

theorem clip_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ clipBound (q z) (h z) (N z)) :=
  ((build_poly pq ph pn).add ((PolyBound.const 3).mul ph)).add (PolyBound.const 6)

def plain (s : Public.State (User m) P) (req : Request (User m)) :
    Tick (Public.Frame (User m) P) :=
  match s.1, req with
  | some g, .update u =>
    if ((g.tree u).key u).isSome then
      let a := patch C hh u g
      let o := g.issue u (.update u a.value ((g.tree u).direct u))
      ⟨⟨(o.state, s.2), .inl o.reply, o.op, o.seen, false⟩, a.steps + 12⟩
    else ⟨⟨(some g, s.2), .inl .denied, 0, ∅, false⟩, 6⟩
  | _, _ => ⟨(clip (C.inputs hh)).plain k s req, 8⟩

theorem plain_value (s : Public.State (User m) P) (req : Request (User m)) :
    (plain C hh k s req).value = (clip (C.inputs hh)).plain k s req := by
  rcases s with ⟨_ | g, used⟩
  · cases req <;> rfl
  · cases req <;> try rfl
    simp only [plain, patch_value, Public.Inputs.plain, Public.Inputs.process]
    split <;> rfl

theorem plain_steps (s : Public.State (User m) P) (room : size s.1 ≤ q+1)
    (req : Request (User m)) :
    (plain C hh k s req).steps ≤ clipBound q h (count m q h) + 12 := by
  unfold plain
  split
  · rename_i g u eq
    rw [eq] at room
    split
    · exact Nat.add_le_add_right (patch_steps C hh u g room) 12
    · change 6 ≤ _
      omega
  · change 8 ≤ _
    omega

variable (f : Handler P n m)

def walk (sent : Bool) (s : Public.State (User m) P) :
    Strategy (User m) (AnswerTo (User m) P n) → Tick (Option (Transcript (User m)))
  | .stop b => ⟨if sent then some ⟨Public.graph s, [], b, false⟩ else none, 3⟩
  | .ask req next =>
    let a := plain C hh k s req
    match f sent req a.value with
    | none => ⟨none, a.steps + 13⟩
    | some b =>
      let tail := walk b.1 a.value.state (next b.2)
      ⟨tail.value.map (fun tr ↦ tr.record req a.value), a.steps + tail.steps + 26⟩

def turnBound (q h N : Nat) := clipBound q h N + 12 + 26

theorem walk_steps (sent : Bool) (s : Public.State (User m) P)
    {a : Strategy (User m) (AnswerTo (User m) P n)} (query : a.Within l)
    (room : size s.1 + l ≤ q+1) :
    (walk C hh k f sent s a).steps ≤ l * turnBound q h (count m q h) + 3 := by
  induction a generalizing sent s l with
  | stop => exact Nat.add_le_add_right (Nat.zero_le _) 3
  | ask req next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have one := plain_steps C hh k s (by omega) req
      have grow := Cost.Exposed.plain_size (clip (C.inputs hh)) k s req
      rw [← plain_value] at grow
      rw [walk, Nat.succ_mul]
      dsimp only
      split
      · exact (Nat.add_le_add_right one 13).trans (by unfold turnBound; omega)
      · rename_i b _
        have tail := ih b.2 b.1 (plain C hh k s req).value.state (query b.2) (by omega)
        exact (Nat.add_le_add_right (Nat.add_le_add one tail) 26).trans
          (by unfold turnBound; omega)

theorem walk_log (sent : Bool) (s : Public.State (User m) P)
    {a : Strategy (User m) (AnswerTo (User m) P n)} (query : a.Within l)
    (room : size s.1 + l ≤ q+1) {tr : Transcript (User m)}
    (hit : (walk C hh k f sent s a).value = some tr) :
    tr.log.length ≤ l ∧ ViewBound tr.log (q+1) := by
  induction a generalizing sent s l tr with
  | stop =>
    cases sent <;> simp [walk] at hit
    subst tr
    exact ⟨Nat.zero_le _, by simp [ViewBound]⟩
  | ask req next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      simp only [walk, plain_value] at hit
      split at hit
      · contradiction
      · rename_i b _
        obtain ⟨prev, tail, rfl⟩ := Option.map_eq_some_iff.mp hit
        have grow := Cost.Exposed.plain_size (clip (C.inputs hh)) k s req
        obtain ⟨len, views⟩ := ih b.2 b.1 _ (query _) (by omega) tail
        refine ⟨Nat.succ_le_succ len, ?_⟩
        intro u v mem
        rcases List.mem_cons.mp mem with eq | old
        · cases req <;> simp [Request.record] at eq
          obtain ⟨rfl, rfl⟩ := eq
          exact (Cost.Exposed.plain_view (clip (C.inputs hh)) k s _).trans (by omega)
        · exact views _ _ old

def play (sent : Bool) (A : Player P n m) : Tick Bool :=
  let a := A (.inl (.ready (clip (C.inputs hh)).initial))
  let res := walk C hh k f sent (none, ∅) a
  let test := Cost.Selected.post k res.value
  ⟨test.value, res.steps + test.steps + 5⟩

def playBound (q h N : Nat) :=
  (q+1) * turnBound q h N + 3 + (checkBound (q+1) (q+1) + 2) + 5

theorem play_steps (sent : Bool) {A : Player P n m} (queries : Game.QueryBound A (q+1)) :
    (play C hh k f sent A).steps ≤ playBound q h (count m q h) := by
  have init := queries (.inl (.ready (clip (C.inputs hh)).initial))
  have steps := walk_steps C hh k f sent (none, ∅) init (Nat.zero_add _).le
  have log (tr : Transcript (User m)) :=
    walk_log C hh k f sent (none, ∅) init (Nat.zero_add _).le (tr := tr)
  exact Nat.add_le_add_right (Nat.add_le_add steps (Cost.Selected.post_steps log)) 5

theorem play_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ playBound (q z) (h z) (N z)) :=
  let s := pq.add (PolyBound.const 1)
  let each := ((clip_poly pq ph pn).add (PolyBound.const 12)).add (PolyBound.const 26)
  (((s.mul each).add (PolyBound.const 3)).add ((check_poly s s).add
    (PolyBound.const 2))).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Live.Wide.Varying.Meter
