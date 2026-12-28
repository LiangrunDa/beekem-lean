module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Storage (Screens)
variable {p : Instant.Rule (User m)} {F : EndFilter.Test (User m)}
    {a : Target.Choice m q} {A : Veil.Player (User m) P n}

variable (fill : P.SK) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem base (screen : Screens p k i F) (pos : 0 < k)
    {l : List P.PK} (registered : ∀ x, D.initial ω.1 x ∈ l) :
    let G := (D.derived f).game
    let B := Reserve.collect p fill (Collect.book (D.keys ω.1).sk l) (EndFilter.wrap F A)
    Game.Accept k true (G.run (EndFilter.wrap F A) k w ω) →
    Same (G.run (Narrow.player fill 0 1 B) k w ω) (G.run A k w ω) := by
  intro G B hit
  have rel := collected fill p D f k ω w pos l (EndFilter.wrap F A)
  dsimp only at rel
  rw [Reserve.commute,EndFilter.actual] at rel
  rw [EndFilter.actual] at hit
  have ready := Reserve.ready_of registered
    (screen _ (Timing.actual_derived D k ω w A f) hit.2).2.2
  have eq : G.run (Reserve.player p fill l A) k w ω = G.run A k w ω :=
    Reserve.same fill p D f k ω w _ 0 l _ (.inr ready)
  rw [eq] at rel
  exact ⟨rel.dag,rel.log⟩

theorem main (screen : Screens p k i F) (pos : 0 < k) :
    let G := (D.derived f).game
    let l := Collect.book (D.keys ω.1).sk ((Reserve.ids m).reverse.map (D.initial ω.1))
    Game.Accept k true (G.run (EndFilter.wrap F A) k w ω) →
    Same (G.run (Instant.base fill p k F l A) 1 w ω) (G.run A k w ω) := by
  intro G book hit
  let l := (Reserve.ids m).reverse.map (D.initial ω.1)
  let keys := Collect.book (D.keys ω.1).sk l
  let C := EndFilter.wrap F A
  let B := Reserve.collect p fill keys C
  have orig := base fill D f ω w screen pos (l := l) (fun x ↦
    List.mem_map_of_mem (List.mem_reverse.mpr (Reserve.ids_mem x))) (A := A) hit
  have le : 1 ≤ k := pos
  have red := (Redact.actual fill k (Narrow.top _ 1) D f ω w
    (Veil.limit (Narrow.top _ k) B)).1
  have same : G.run (Redact.player fill (Narrow.top _ 1) (Veil.limit (Narrow.top _ k) B)) k w ω =
      G.run (Redact.player fill (Narrow.top _ 1) B) k w ω :=
    Reserve.capped fill k D f ω w 0 (G.init k ω).1 0 0 (B (G.init k ω).2)
  have eq : G.run (Redact.player fill (Narrow.top _ 1) B) k w ω =
      G.run (Narrow.player fill 0 1 B) k w ω :=
    Reserve.compare fill p D f k ω w 0 0 (G.init k ω).1 Observe.start keys (C (G.init k ω).2)
      ⟨Observe.fits_start _ _,fun _ _ _ h ↦ nomatch h⟩
  have narrow := Narrow.run D f ω w le (Instant.base fill p k F book A)
  refine Same.trans ⟨narrow.dag,congrArg Roster.events narrow.log⟩ ?_
  change Same (G.run (Veil.limit (Narrow.top _ 1) (Redact.overlay fill k
    (Veil.limit (Narrow.top _ k) B))) k w ω) _
  rw [red,same,eq]
  exact orig

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
