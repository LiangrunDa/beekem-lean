module

public import Proofs.BeeKEM.Security.SelectLevelsFilterScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Reserve (Covers Protects Policy skip tip)

variable {L : Nat} (fill : P.SK) (k : Nat) (i : Slot q) (a : Fin (count q L))

noncomputable def part (A : Veil.Player (User m) P n) :=
  EndFilter.wrap (test i k a) A

theorem budget {A : Veil.Player (User m) P n} (lim : Game.QueryBound A u) :
    Game.QueryBound (part k i a A) u :=
  fun y ↦ Reserve.limited (lim y) _ _

noncomputable def body (l : Collect.Bag P) (A : Veil.Player (User m) P n) :=
  Redact.overlay fill k (Veil.limit (Narrow.top _ k)
    (Reserve.collect (rule m i a) fill l (part k i a A)))

noncomputable def outer (A : Veil.Player (User m) P n) :=
  Reserve.preload (Reserve.ids m) (fun l ↦ body fill k i a l A)

variable (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) {c : Target.Choice m q} {A : Veil.Player (User m) P n}

theorem run (pos : 0 < k) (ok : Target.Before c A) :
    let G := (D.derived f).game
    Game.Accept 1 true (G.run (outer fill k c.2.2.1 a A) 1 w ω) ↔
      Assigned k c.2.2.1 a (G.run A k w ω) := by
  intro G
  let i := c.2.2.1
  let d := rule m i a
  let l := (Reserve.ids m).reverse.map (D.initial ω.1)
  let keys := Collect.book (D.keys ω.1).sk l
  let C := part k i a A
  let B := Reserve.collect d fill keys C
  have orig := score fill D f ω w a pos ok (l := l) fun x ↦
    List.mem_map_of_mem (List.mem_reverse.mpr (Reserve.ids_mem x))
  have le : 1 ≤ k := pos
  have red := (Redact.actual fill k (Narrow.top _ 1) D f ω w
    (Veil.limit (Narrow.top _ k) B)).1
  have same : G.run (Redact.player fill (Narrow.top _ 1) (Veil.limit (Narrow.top _ k) B)) k w ω =
      G.run (Redact.player fill (Narrow.top _ 1) B) k w ω :=
    Reserve.capped fill k D f ω w 0 (G.init k ω).1 0 0 (B (G.init k ω).2)
  have eq : G.run (Redact.player fill (Narrow.top _ 1) B) k w ω =
      G.run (Narrow.player fill 0 1 B) k w ω :=
    Reserve.compare fill d D f k ω w 0 0 (G.init k ω).1 Observe.start keys (C (G.init k ω).2)
      ⟨Observe.fits_start _ _,fun _ _ _ h ↦ nomatch h⟩
  apply (Reserve.preload_iff D f ω w (Reserve.ids m) (fun l ↦ body fill k i a l A)).trans
  change Game.Accept 1 true (G.run (Redact.overlay fill k (Veil.limit (Narrow.top _ k) B)) 1 w ω) ↔ _
  rw [(Narrow.run D f ω w le _).accept,red,same,eq]
  exact orig

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook
