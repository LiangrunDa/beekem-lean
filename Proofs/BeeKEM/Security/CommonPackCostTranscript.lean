module

public import Proofs.BeeKEM.Security.CommonPackReplay
public import Proofs.BeeKEM.Security.CommonCostProgram
public import Proofs.BeeKEM.Security.CommonPackCostChecked

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Select.Meter (input walk_value walk_log load load_steps load_value loadBound load_poly
  grids grids_steps grids_value gridBound grid_poly prepare prepare_steps prepare_value
  prepare_book prepareBound prepare_poly)
open Wide.Meter (Cache)

variable {P : Suite} {σ : Type} {n m q h u : Nat}
    (M : Mask m q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (pad : Bits n) (A : Tagged P m n q σ) (j : Slot q) (b : Bool) (v : Input P n m q h)

section Game

variable (bk : Book P) (C : Cache P m q h) (t : Nat → Bits n)
    (value : Public.Root (User m) P → Bits n) (V : Code P m n σ)

def game : Tick (Transcript (User m)) :=
  let hello := V.boot (.inl (.ready (input M fill bk C hh).initial))
  let y := V.guarded M fill bk C hh k (cut q b) t value (q+1) hello.value (none, ∅)
  ⟨y.value,hello.steps+y.steps+4⟩

theorem game_value :
    (game M hh fill k b bk C t value V).value =
      ((((input M fill bk C hh).tree (monitor M C.book bk (V.player (q+1))) k).fill value).eval
        (ReadTree.cut (cut q b) t)) := by
  simp only [game,Actor.guarded_value]
  exact walk_value M fill bk C hh k (cut q b) t value (none, ∅)
    (V.player (q+1) (.inl (.ready (input M fill bk C hh).initial))) 0 id

theorem game_log :
    let r := (game M hh fill k b bk C t value V).value
    r.log.length ≤ q+1 ∧ ViewBound r.log (q+1) := by
  simp only [game,Actor.guarded_value]
  exact walk_log M fill bk C hh k (cut q b) t value (none, ∅)
    (V.compile_within (q+1) _) (Nat.zero_add _).le

theorem game_steps (cap : bk.length ≤ count m q h) (active : V.Within (q+1) u) :
    (game M hh fill k b bk C t value V).steps ≤ Checker.bound q h (count m q h) 1 u := by
  let d : Checker (m := m) (fun _ ↦ true) := ⟨fun _ ↦ ⟨true,1⟩,fun _ ↦ rfl⟩
  have cost := d.play_steps M fill bk C hh k (cut q b) t value V cap
    (fun _ _ _ ↦ le_rfl) active
  simp only [game,Checker.play] at cost ⊢
  omega

end Game

def replay : Tick (Transcript (User m)) :=
  let x := v.side.1.1.1
  let keys := load M x
  let cache := prepare M fill j v.pool x v.frames
  let data := grids g M j x v.side.2 v.keys
  let player := A v.tags
  let result := game M hh fill k b keys.value cache.value
    (Position.extend v.side.1.1.2 pad) (Plain.read hh pad data.value) player.value
  ⟨result.value,keys.steps+cache.steps+data.steps+player.steps+result.steps+10⟩

theorem replay_value :
    (replay M hh g fill k pad A j b v).value =
      transcript M hh g fill k (Actor.select A) pad j b v := by
  simp only [replay,game_value,input,load_value,prepare_book,prepare_value,grids_value]
  rfl

theorem replay_log :
    let t := (replay M hh g fill k pad A j b v).value
    t.log.length ≤ q+1 ∧ ViewBound t.log (q+1) :=
  game_log M hh fill k b _ _ _ _ _

def replayCost (q h N u : Nat) :=
  loadBound N + prepareBound q h N + gridBound q h + u + Checker.bound q h N 1 u + 10

theorem replay_steps (active : Actor.Fits A u) :
    (replay M hh g fill k pad A j b v).steps ≤ replayCost q h (count m q h) u := by
  have cap : (load M v.side.1.1.1).value.length ≤ count m q h := by
    rw [load_value]
    exact book_length _ _
  simp only [replay,replayCost]
  apply Nat.add_le_add_right _ 10
  apply Nat.add_le_add _ (game_steps _ _ _ _ _ _ _ _ _ _ cap (active v.tags).2)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (load_steps _ _) (prepare_steps _ _ _ _ _ _))
    (grids_steps _ _ _ _ _ _)) (active v.tags).1

theorem replay_poly {q h N u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pu : PolyBound u) :
    PolyBound (fun z ↦ replayCost (q z) (h z) (N z) (u z)) :=
  let setup := ((load_poly pn).add (prepare_poly pq ph pn)).add (grid_poly pq ph)
  ((setup.add pu).add (Checker.bound_poly pq ph pn (PolyBound.const 1) pu)).add
    (PolyBound.const 10)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
