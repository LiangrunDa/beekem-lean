module

public import Proofs.BeeKEM.Security.SelectLevelsReserveReady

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
variable {α : Type} [Policy U α]

variable {d : α} {l : List P.PK} {v : Frame U Ω P n} {vs : List (Frame U Ω P n)}

theorem Ready.now (ok : Ready d l (v :: vs)) :
    ∀ p ∈ FirstKey.offered v.request v.answer.reply, p ∈ l := by
  intro p has
  exact (ok [] v vs rfl p has).resolve_right (by simp)

theorem Ready.later (ok : Ready d l (v :: vs)) :
    Ready d (advance d l v.request v.answer.reply) vs := by
  intro pre u tail part p mem
  rcases ok (v::pre) u tail (congrArg (List.cons v) part) p mem with seen|⟨w,h,saved⟩
  · exact .inl (advance_iff.mpr (.inl seen))
  rcases List.mem_cons.mp h with eq | hit
  · subst w
    exact .inl (advance_iff.mpr (.inr saved))
  exact .inr ⟨w,hit,saved⟩

variable (fill : P.SK)

omit [DecidableEq U] in
theorem response {r : Request U} {y : Response U P n}
    (ok : ∀ p ∈ FirstKey.offered r y, p ∈ l) : Collect.masked fill l r y = y := by
  cases r with
  | compromise x =>
    rcases y with y|_
    · cases y with
      | snapshot z =>
        have same : z.held.map (FirstKey.expose fill l.toFinset) = z.held := by
          conv => rhs; rw [← List.map_id z.held]
          apply List.map_congr_left
          intro e mem
          exact ite_eq_left (List.mem_toFinset.mpr (ok e.1 (List.mem_map_of_mem mem)))
        simp only [Collect.masked,same]
      | _ => rfl
    · rfl
  | _ => rfl

variable (d : α) (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem same (st : Backend U Ω P) (j : Nat) (l : List P.PK)
    (a : Strategy U (Response U P n)) :
    let G := (D.derived f).game
    Ready d l (frames G k ω w j st (adapt d fill l a)) ∨ Ready d l (frames G k ω w j st a) →
      G.execute k ω w j st (adapt d fill l a) = G.execute k ω w j st a := by
  induction a generalizing st j l with
  | stop => exact fun _ ↦ rfl
  | ask r next ih =>
    let ans := (D.derived f).game.call k ω st r (resulting r (w j))
    let l' := advance d l r ans.reply
    dsimp only [frames,adapt,Game.execute]
    intro ok
    have eq : Collect.masked fill l r ans.reply = ans.reply :=
      response fill (ok.elim Ready.now Ready.now)
    have step := ih ans.reply ans.state (j+r.cost) l'
    dsimp only [ans,l',resulting] at eq step ok
    rw [eq] at ok ⊢
    rw [step (ok.imp Ready.later Ready.later)]

def Scored (d : U → Nat) (k i : Nat) (t : Transcript U) :=
  Screen.Accept k i t ∧ tip t.dag t.log (i+1) = d

theorem matches_iff (fill : P.SK) (d : U → Nat) (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Veil.Player U P n)
    (registered : ∀ x, D.initial ω.1 x ∈ l) (i : Nat) :
    let G := (D.derived f).game
    Scored d k i (G.run (player d fill l A) k w ω) ↔ Scored d k i (G.run A k w ω) := by
  intro G
  have help (B : Veil.Player U P n) (hit : Scored d k i (G.run B k w ω)) :
      Ready d l (journal G k ω w B) :=
    ready (c := i+1) registered ⟨hit.1.1.1,hit.1.2.1,hit.2⟩
  have eq : Scored d k i (G.run (player d fill l A) k w ω) ∨ Scored d k i (G.run A k w ω) →
      G.run (player d fill l A) k w ω = G.run A k w ω :=
    fun hits ↦ same fill d D f k ω w _ 0 l _ (hits.imp (help _) (help _))
  exact ⟨fun hit ↦ (eq (.inl hit)) ▸ hit,fun hit ↦ (eq (.inr hit)).symm ▸ hit⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
