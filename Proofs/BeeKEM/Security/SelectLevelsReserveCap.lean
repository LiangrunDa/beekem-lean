module

public import Proofs.BeeKEM.Security.SelectLevelsReserveCompare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (k : Nat) (D : Data U Ω P n)
    (f : Transform Ω n) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem trim (st : Backend U Ω P) (j d : Nat) (r : Request U) (b : Bool) :
    let y := ((D.derived f).game.call k ω st r (resulting r b)).reply
    let z := Redact.deliver fill (Narrow.top U 1) j r y
    Veil.trim (Narrow.top U k) d r z = z := by
  cases r with
  | compromise x =>
    let z := D.snapshot st.1.1 k x
    let t : Response U P n := .inl (.snapshot z)
    change Veil.trim (Narrow.top U k) d (.compromise x)
      (Redact.deliver fill (Narrow.top U 1) j (.compromise x) t) = _
    dsimp only [t,Redact.deliver,Veil.trim,Narrow.top]
    rw [List.take_of_length_le ((Redact.size _ _ _).trans_le (D.snapshot_bound st.1.1 k x))]
    rfl
  | _ => rfl

theorem capped (j : Nat) (st : Backend U Ω P) (d u : Nat)
    (a : Strategy U (Response U P n)) :
    let G := (D.derived f).game
    G.execute k ω w j st (Redact.adapt fill (Narrow.top U 1) u (Veil.cap (Narrow.top U k) d a)) =
      G.execute k ω w j st (Redact.adapt fill (Narrow.top U 1) u a) := by
  induction a generalizing j st d u with
  | stop => rfl
  | ask r next ih =>
    have eq := trim fill k D f ω st u d r (w j)
    dsimp only [resulting] at eq
    dsimp only [Redact.adapt,Veil.cap,Game.execute]
    rw [eq,ih]

variable (d : User m → Nat) (i : Nat)

def body (l : Collect.Bag P) (A : Veil.Player (User m) P n) :=
  Redact.overlay fill k (Veil.limit (Narrow.top _ k)
    (collect d fill l (EndFilter.wrap (test d k i) A)))

theorem drop (D : Data (User m) Ω P n) (pos : 0 < k) (l : Collect.Bag P)
    (A : Veil.Player (User m) P n) :
    let G := (D.derived f).game
    Game.Accept 1 true (G.run (body fill k d i l A) 1 w ω) ↔
      Game.Accept 1 true (G.run (inner fill d k i l A) 1 w ω) := by
  have le : 1 ≤ k := pos
  let G := (D.derived f).game
  let C := EndFilter.wrap (test d k i) A
  let B := collect d fill l C
  have a := (Redact.actual fill k (Narrow.top _ 1) D f ω w
    (Veil.limit (Narrow.top _ k) B)).1
  have b := (Narrow.rebuilt fill 0 1 k D f ω w B).1
  rw [min_eq_left le] at b
  have same : G.run (Redact.player fill (Narrow.top _ 1) (Veil.limit (Narrow.top _ k) B)) k w ω =
      G.run (Redact.player fill (Narrow.top _ 1) B) k w ω :=
    capped fill k D f ω w 0 (G.init k ω).1 0 0 (B (G.init k ω).2)
  have eq : G.run (Redact.player fill (Narrow.top _ 1) B) k w ω =
      G.run (Narrow.player fill 0 1 B) k w ω :=
    compare fill d D f k ω w 0 0 (G.init k ω).1 Observe.start l (C (G.init k ω).2)
      ⟨Observe.fits_start _ _,fun _ _ _ h ↦ nomatch h⟩
  dsimp only [inner,body]
  rw [(Narrow.run D f ω w le _).accept,(Narrow.run D f ω w le _).accept,a,b,same,eq]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
