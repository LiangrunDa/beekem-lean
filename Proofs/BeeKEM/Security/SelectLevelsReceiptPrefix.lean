module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptReceive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    {p : Instant.Rule (User m)} {B : Bag P → Veil.Player (User m) P n}

theorem sequence (ok : ∀ l y, Instant.Exact p none (B l y))
    (keys : User m → P.PK × P.SK) (xs : List (User m)) (l : Bag P) :
    let G := (D.derived f).game
    let hello := (G.init 1 ω).2
    let s := Reserve.start (fun v ↦ B v hello) xs l
    Same (G.execute 1 ω w 0 (G.init 1 ω).1
        (deliver p (D.keys ω.1).sk (receive none (xs.map keys) s)))
      (G.run (B ((xs.map keys).reverse ++ l)) 1 w ω) := by
  induction xs generalizing l with
  | nil =>
    let G := (D.derived f).game
    exact simulate p D f ω w 0 (G.init 1 ω).1 [] (ok l (G.init 1 ω).2)
      (D.empty_sourced _) (fun _ h ↦ nomatch h)
  | cons x xs ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Reserve.start,receive,deliver,Game.execute]
    apply Same.idle
    have stay := idle D f ω ((D.derived f).game.init 1 ω).1 (w 0) x
    dsimp only [resulting] at stay
    rw [stay]
    exact ih (keys x :: l)

theorem converted {A : Veil.Player (User m) P n} (ok : Instant.Strict p A) :
    Instant.Accept p (run D f p (convert A) w ω) ↔
      Game.Accept 1 true ((D.derived f).game.run A 1 w ω) := by
  obtain ⟨B,rfl,all⟩ := ok
  apply Iff.trans _ (Instant.preloaded D f ω w all).symm
  let keys := fun x ↦ (D.initial ω.1 x,(D.keys ω.1).sk (D.initial ω.1 x))
  have h := sequence D f ω w all keys (Reserve.ids m) []
  have eq : Instant.initial D ω.1 = ((Reserve.ids m).map keys).reverse := by
    simp only [Instant.initial,Collect.book,List.map_reverse,List.map_map]
    rfl
  rw [List.append_nil,← eq] at h
  unfold run feed convert
  dsimp only [Game.run]
  conv => lhs; rw [eq,List.reverse_reverse]
  exact h.accept

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt
