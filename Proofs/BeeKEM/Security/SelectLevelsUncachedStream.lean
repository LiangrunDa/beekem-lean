module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

def stream (c : Nat) (l : List P.PK) : List (Frame U Ω P n) → List P.PK
  | [] => []
  | v :: vs =>
    missing l (FirstKey.offered v.request v.answer.reply) ++
      stream c (Collect.advance c l v.request v.answer.reply) vs

theorem sub (c : Nat) (l : List P.PK) (vs : List (Frame U Ω P n)) :
    (stream c l vs).toFinset ⊆ FirstKey.disclosed vs := by
  induction vs generalizing l with
  | nil => simp [stream]
  | cons v vs ih =>
    intro p hp
    rw [stream,List.mem_toFinset,List.mem_append] at hp
    rw [FirstKey.disclosed,List.flatMap_cons,List.mem_toFinset,List.mem_append]
    rcases hp with here|later
    · exact .inl (mem_missing.mp here).1
    exact .inr (List.mem_toFinset.mp (ih _ (List.mem_toFinset.mpr later)))

variable (fill : P.SK) (c : Nat) (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

def trace (A : Veil.Player U P n) :=
  stream c [] (journal (D.derived f).game k ω w A)

theorem enough {A : Veil.Player U P n} (lim : Game.QueryBound A q) :
    (trace c D f k ω w A).toFinset.card ≤ q :=
  (Finset.card_le_card (sub c [] _)).trans (FirstKey.enough D f k ω w lim)

theorem zero_reply (st : Backend U Ω P) (r : Request U) (u : Bool) (l history : List P.PK) :
    let a := (D.derived f).game.call k ω st r (resulting r u)
    respond fill k 0 l history r a.reply = Collect.masked fill l r a.reply := by
  cases r with
  | compromise x =>
    let y : Response U P n := .inl (.snapshot (D.snapshot st.1.1 k x))
    change respond fill k 0 l history (.compromise x) y = Collect.masked fill l (.compromise x) y
    simp [y,respond,Collect.masked,FirstKey.known,List.take_of_length_le (D.snapshot_bound st.1.1 k x)]
  | _ => rfl

theorem hidden (st : Backend U Ω P) (j : Nat) (l history : List P.PK)
    (a : Strategy U (Response U P n)) :
    (D.derived f).game.execute k ω w j st (adapt fill c k 0 l history a) =
      (D.derived f).game.execute k ω w j st (Collect.adapt fill c l a) := by
  induction a generalizing st j l history with
  | stop => rfl
  | ask r next ih =>
    rw [adapt,Collect.adapt,Game.execute,Game.execute]
    dsimp only
    have eq := zero_reply fill D f k ω st r (w j) l history
    dsimp only [resulting] at eq
    rw [eq,ih]

theorem start (A : Veil.Player U P n) :
    (D.derived f).game.run (player fill c k 0 A) k w ω =
      (D.derived f).game.run (Collect.player fill c A) k w ω :=
  hidden fill c D f k ω w _ 0 [] [] _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
