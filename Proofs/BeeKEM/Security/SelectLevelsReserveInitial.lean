module

public import Proofs.BeeKEM.Security.SelectLevelsReserveScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Collect (Bag learn)

theorem empty_view (g : DAG) (k : Nat) (qs : List (Query U)) (x : U) :
    BeePred g k (.compromise x ∅ :: qs) ↔ BeePred g k qs := by
  have sub : Veil.Sub qs (.compromise x ∅ :: qs) :=
    ⟨fun _ _ ↦ by simp,fun _ _ _ h ↦ List.mem_cons_of_mem _ h,
      fun _ _ h ↦ List.mem_cons_of_mem _ h⟩
  refine ⟨sub.safe,?_⟩
  intro old z n i ask y s leak o seen
  have mem : o ∈ ctou g qs s := by
    simpa [ctou,LatestAt,IsUpdate] using seen
  have has : Query.compromise y s ∈ qs := by
    apply (List.mem_cons.mp leak).resolve_left
    intro eq
    have empty := (Query.compromise.inj eq).2
    exact Finset.notMem_empty o (empty ▸ (ctou_seen mem).1)
  have chain {f : Fin k → Nat} (ok : UpdateChain g qs y f) :
      UpdateChain g (.compromise x ∅ :: qs) y f :=
    ⟨fun j ↦ List.mem_cons_of_mem _ (ok.present j),ok.ordered⟩
  rcases old z n i (by simpa using ask) y s has o mem with
    ⟨pos,f,t,h⟩|⟨r,t,h⟩|⟨pos,f,t,h⟩
  · exact .inl ⟨pos,f,chain t,h⟩
  · exact .inr (.inl ⟨r,List.mem_cons_of_mem _ t,h⟩)
  · exact .inr (.inr ⟨pos,f,chain t,h⟩)

def start (next : Bag P → Strategy U (Response U P n)) :
    List U → Bag P → Strategy U (Response U P n)
  | [], l => next l
  | x :: xs, l => .ask (.compromise x) fun y ↦ start next xs (learn l y)

def preload (xs : List U) (B : Bag P → Veil.Player U P n) : Veil.Player U P n :=
  fun y ↦ start (fun l ↦ B l y) xs []

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (w : Nat → Bool)

theorem run_start (next : Bag P → Strategy U (Response U P n)) (xs : List U)
    (l : List P.PK) :
    let G := (D.derived f).game
    let st := (G.init 1 ω).1
    let bk := Collect.book (D.keys ω.1).sk
    Game.Accept 1 true (G.execute 1 ω w 0 st (start next xs (bk l))) ↔
      Game.Accept 1 true (G.execute 1 ω w 0 st (next (bk (xs.reverse.map (D.initial ω.1) ++ l)))) := by
  induction xs generalizing l with
  | nil => simp only [start,List.reverse_nil,List.map_nil,List.nil_append]
  | cons x xs ih =>
    let G := (D.derived f).game
    let st := (G.init 1 ω).1
    let bk := Collect.book (D.keys ω.1).sk
    let t := G.execute 1 ω w 0 st (start next xs (bk (D.initial ω.1 x :: l)))
    change (BeePred t.dag 1 (.compromise x ∅ :: t.log) ∧ t.guess = true) ↔ _
    rw [empty_view]
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append]
    exact ih (D.initial ω.1 x :: l)

theorem preload_iff (xs : List U) (B : Bag P → Veil.Player U P n) :
    let G := (D.derived f).game
    let l := Collect.book (D.keys ω.1).sk (xs.reverse.map (D.initial ω.1))
    Game.Accept 1 true (G.run (preload xs B) 1 w ω) ↔ Game.Accept 1 true (G.run (B l) 1 w ω) := by
  have h := run_start D f ω w (fun l ↦ B l (((D.derived f).game.init 1 ω).2)) xs []
  simp only [List.append_nil] at h
  exact h

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
