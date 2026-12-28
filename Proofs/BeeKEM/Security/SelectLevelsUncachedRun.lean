module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedStream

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

variable (fill : P.SK)

theorem expose_all (b : Nat) (l history : List P.PK) (v : List (P.PK × P.SK))
    (room : (history ++ missing l (v.map Prod.fst)).toFinset.card ≤ b) :
    v.map (FirstKey.expose fill
      (l.toFinset ∪ FirstKey.known b (history ++ missing l (v.map Prod.fst)))) = v := by
  rw [FirstKey.known_full _ _ room]
  conv => rhs; rw [← List.map_id v]
  apply List.map_congr_left
  intro x hx
  have mem : x.1 ∈ l.toFinset ∪ (history ++ missing l (v.map Prod.fst)).toFinset := by
    rw [Finset.mem_union,List.mem_toFinset,List.mem_toFinset,List.mem_append,mem_missing]
    by_cases h : x.1 ∈ l
    · exact .inl h
    exact .inr (.inr ⟨List.mem_map_of_mem hx,h⟩)
  simp only [FirstKey.expose,mem,↓reduceIte,id_eq]

variable (c : Nat) (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem reply (st : Backend U Ω P) (r : Request U) (u : Bool)
    (l history : List P.PK) (b : Nat) :
    let a := (D.derived f).game.call k ω st r (resulting r u)
    (history ++ missing l (FirstKey.offered r a.reply)).toFinset.card ≤ b →
      respond fill k b l history r a.reply = a.reply := by
  intro a room
  cases r with
  | compromise x =>
    let y : Response U P n := .inl (.snapshot (D.snapshot st.1.1 k x))
    change respond fill k b l history (.compromise x) y = y
    simp only [y,respond,List.take_of_length_le (D.snapshot_bound st.1.1 k x),
      expose_all fill _ _ _ _ room]
  | _ => rfl

variable {b : Nat}

theorem unchanged (st : Backend U Ω P) (j : Nat) (l history : List P.PK)
    (a : Strategy U (Response U P n))
    (room : (history ++ stream c l (frames (D.derived f).game k ω w j st a)).toFinset.card ≤ b) :
    (D.derived f).game.execute k ω w j st (adapt fill c k b l history a) =
      (D.derived f).game.execute k ω w j st a ∧
    frames (D.derived f).game k ω w j st (adapt fill c k b l history a) =
      frames (D.derived f).game k ω w j st a := by
  induction a generalizing st j l history with
  | stop => exact ⟨rfl,rfl⟩
  | ask r next ih =>
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    let ks := history ++ missing l (FirstKey.offered r y.reply)
    let l' := Collect.advance c l r y.reply
    have room' : (ks ++ stream c l'
        (frames (D.derived f).game k ω w (j+r.cost) y.state (next y.reply))).toFinset.card ≤ b := by
      simpa only [ks,l',y,frames,stream,List.append_assoc] using room
    have localRoom : ks.toFinset.card ≤ b := by
      rw [List.toFinset_append] at room'
      exact (Finset.card_le_card Finset.subset_union_left).trans room'
    have ok := reply fill D f k ω st r (w j) l history b localRoom
    have eq := FirstKey.names_eq D f k ω st r (w j)
    have tail := ih y.reply y.state (j+r.cost) l' ks room'
    dsimp only [ks,l',y,resulting] at eq ok tail
    simp only [adapt,Game.execute,frames,resulting,ok,eq,tail.1,tail.2,true_and]

theorem saturated (A : Veil.Player U P n)
    (room : (trace c D f k ω w A).toFinset.card ≤ b) :
    (D.derived f).game.run (player fill c k b A) k w ω = (D.derived f).game.run A k w ω ∧
    journal (D.derived f).game k ω w (player fill c k b A) = journal (D.derived f).game k ω w A :=
  unchanged fill c D f k ω w _ 0 [] [] _ room

theorem finish {A : Veil.Player U P n} (lim : Game.QueryBound A q) :
    (D.derived f).game.run (player fill c k q A) k w ω = (D.derived f).game.run A k w ω :=
  (saturated fill c D f k ω w A (enough c D f k ω w lim)).1

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
