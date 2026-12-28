module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable (fill : P.SK) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

variable {a : Target.Choice m q} {A : Veil.Player (User m) P n}

theorem score (screen : Screens p k a.2.2.1 F) (pos : 0 < k) (ok : Target.Before a A)
    {l : List P.PK} (registered : ∀ x, D.initial ω.1 x ∈ l) :
    let G := (D.derived f).game
    let B := Reserve.collect p fill (Collect.book (D.keys ω.1).sk l) (EndFilter.wrap F A)
    Game.Accept 1 true (G.run (Narrow.player fill 0 1 B) k w ω) ↔
      Game.Accept k true (G.run (EndFilter.wrap F A) k w ω) := by
  have rel := Reserve.actual fill p D f k ω w pos l (EndFilter.wrap F A)
  dsimp only at rel
  rw [Reserve.commute,EndFilter.actual] at rel
  have step := aligned screen pos rel (Timing.entries_derived D k ω w _ f)
    ((Reserve.before fill _ ok l).run D f k ω w)
  apply (step.trans (unchanged fill D f ω w screen A registered)).trans
  rw [EndFilter.actual,Game.Accept]
  exact (and_iff_right_of_imp fun yes ↦ (screen _ (Timing.actual_derived D k ω w A f) yes).1.1.1).symm

theorem run (screen : Screens p k a.2.2.1 F) (pos : 0 < k) (ok : Target.Before a A) :
    let G := (D.derived f).game
    Game.Accept 1 true (G.run (Instant.regular fill p k F A) 1 w ω) ↔
      Game.Accept k true (G.run (EndFilter.wrap F A) k w ω) := by
  intro G
  let l := (Reserve.ids m).reverse.map (D.initial ω.1)
  let keys := Collect.book (D.keys ω.1).sk l
  let C := EndFilter.wrap F A
  let B := Reserve.collect p fill keys C
  have orig := score fill D f ω w screen pos ok (l := l) fun x ↦
    List.mem_map_of_mem (List.mem_reverse.mpr (Reserve.ids_mem x))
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
  apply (Reserve.preload_iff D f ω w (Reserve.ids m) (fun l ↦ Instant.base fill p k F l A)).trans
  change Game.Accept 1 true (G.run (Redact.overlay fill k (Veil.limit (Narrow.top _ k) B)) 1 w ω) ↔ _
  rw [(Narrow.run D f ω w le _).accept,red,same,eq]
  exact orig

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
