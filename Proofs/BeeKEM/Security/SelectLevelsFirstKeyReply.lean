module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK)

theorem expose_all (b : Nat) (history : List P.PK) (l : List (P.PK × P.SK))
    (room : (history ++ l.map Prod.fst).toFinset.card ≤ b) :
    l.map (expose fill (known b (history ++ l.map Prod.fst))) = l := by
  rw [known_full _ _ room]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  have mem : x.1 ∈ (history ++ l.map Prod.fst).toFinset :=
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem hx))
  simp only [expose,mem,↓reduceIte,id_eq]

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
  (ω : Coins Ω (Bits n))

theorem names_eq (st : Backend U Ω P) (r : Request U) (c : Bool) :
    let a := (D.derived f).game.call k ω st r (resulting r c)
    names k r a.reply = offered r a.reply := by
  cases r with
  | compromise x =>
    change ((D.snapshot st.1.1 k x).held.take k).map Prod.fst =
      (D.snapshot st.1.1 k x).held.map Prod.fst
    rw [List.take_of_length_le (D.snapshot_bound st.1.1 k x)]
  | _ => rfl

theorem reply (st : Backend U Ω P) (r : Request U) (c : Bool) (history : List P.PK) (b : Nat) :
    let a := (D.derived f).game.call k ω st r (resulting r c)
    (history ++ offered r a.reply).toFinset.card ≤ b →
      respond fill k b history r a.reply = a.reply := by
  intro a room
  cases r with
  | compromise x =>
    change respond fill k b history (.compromise x) (.inl (.snapshot (D.snapshot st.1.1 k x))) =
      .inl (.snapshot (D.snapshot st.1.1 k x))
    simp only [respond,List.take_of_length_le (D.snapshot_bound st.1.1 k x),
      expose_all fill _ _ _ room]
  | _ => rfl

theorem quiet (st : Backend U Ω P) (r : Request U) (c : Bool) (history : List P.PK) (d : Nat) :
    let a := (D.derived f).game.call k ω st r (resulting r c)
    respond fill k 0 history r a.reply = Redact.deliver fill (Veil.quiet U) d r a.reply := by
  cases r with
  | compromise x =>
    change respond fill k 0 history (.compromise x) (.inl (.snapshot (D.snapshot st.1.1 k x))) =
      Redact.deliver fill (Veil.quiet U) d (.compromise x)
        (.inl (.snapshot (D.snapshot st.1.1 k x)))
    simp [respond,Redact.deliver,Veil.quiet,Redact.cover,known,expose,
      List.take_of_length_le (D.snapshot_bound st.1.1 k x)]
  | _ => rfl

variable (w : Nat → Bool)

theorem hidden (st : Backend U Ω P) (j d : Nat) (history : List P.PK)
    (a : Strategy U (Response U P n)) :
    (D.derived f).game.execute k ω w j st (adapt fill k 0 history a) =
      (D.derived f).game.execute k ω w j st (Redact.adapt fill (Veil.quiet U) d a) := by
  induction a generalizing st j d history with
  | stop => rfl
  | ask r next ih =>
    rw [adapt,Redact.adapt,Game.execute,Game.execute]
    dsimp only
    have eq := quiet fill D f k ω st r (w j) history d
    dsimp only [resulting] at eq
    rw [eq,ih _ _ _ (d+1)]

theorem start (A : Veil.Player U P n) :
    (D.derived f).game.run (player fill k 0 A) k w ω =
      (D.derived f).game.run (Redact.player fill (Veil.quiet U) A) k w ω :=
  hidden fill D f k ω w _ 0 0 [] _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey
