module

public import Proofs.BeeKEMVariants.D1.Play.Fresh

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

variable (e : Setup Q M P S W)

def supply (w : ℕ → Bool) (clock : Fin Q → W) (a : Point Q M) : W :=
  if w a.2.val then (e.d a.1).1.word else clock a.2

theorem real {a : Point Q M} (h : loc s q r = some a) :
    respond e s q r (some (e.d a.1).1.word) = respond e s q r none := by
  obtain ⟨i,ask,rfl⟩ := loc_hit h
  have eq : s.idx.plan (.inr r) = .ask true i := ask
  simp only [respond,answerWord,readWord,eq]

theorem denied_bit (b : Option Bool) (h : b ≠ some false) :
    demand s q r b = none := by
  unfold demand
  split
  · contradiction
  rfl

theorem respond_supply (time : s.idx.state.log.length = q.val)
    (w : ℕ → Bool) (clock : Fin Q → W) :
    respond e s q r ((loc s q r).map (supply e w clock)) =
      call e clock s r (challengeBit r (w (challengeCount s.idx.state.log))) := by
  have ok := time.trans_lt q.isLt
  have eq : (⟨_,ok⟩ : Fin Q) = q := Fin.ext time
  simp only [call,dite_eq_left ok,eq]
  cases h : loc s q r with
  | none =>
    have clear (b : Option Bool) : demand s q r b = none := by
      by_cases hit : b = some false
      · subst b
        exact h
      exact denied_bit b hit
    rw [clear]
    rfl
  | some a =>
    have shape : r.cost = 1 ∧ a.2.val = challengeCount s.idx.state.log := by
      obtain ⟨i,ask,rfl⟩ := loc_hit h
      obtain ⟨x,y,ex,_⟩ := Ledger.ask_origin ask
      exact ⟨by rw [ex]; rfl,counter_eq _ _ time⟩
    simp only [Option.map_some,supply,challengeBit,shape.1,one_ne_zero,↓reduceIte,← shape.2]
    cases hb : w a.2.val with
    | false => simp [show demand s q r (some false) = some a from h]
    | true =>
      simp only [denied_bit (s := s) (q := q) (r := r) (some true) (by decide),Option.map_none,
        ↓reduceIte]
      exact real e h

theorem execute (x : Fin M) (w : ℕ → Bool) (clock : Fin Q → W)
    (u : Strategy (Fin M) (Reply M P S W)) (j : ℕ)
    (sync : s.idx.state.log.length < Q → j = challengeCount s.idx.state.log) :
    (game e x).execute e.k clock w j s u = (diagram e s u).run (supply e w clock) := by
  induction u generalizing s j with
  | stop => rfl
  | ask req tail ih =>
    rw [Game.execute]
    change ((game e x).execute e.k clock w (j + req.cost)
      (call e clock s req (challengeBit req (w j))).state
      (tail (call e clock s req (challengeBit req (w j))).reply)).record req
      (call e clock s req (challengeBit req (w j))) = _
    by_cases time : s.idx.state.log.length < Q
    · let q : Fin Q := ⟨_,time⟩
      rw [diagram_run e s q rfl,sync time,← respond_supply e (q := q) rfl]
      dsimp only
      exact congrArg (fun t : Transcript (Fin M) ↦ t.record req _)
        (ih _ _ fun _ ↦ (respond_count e _).symm)
    · have dead : call e clock s req (challengeBit req (w j)) = denied s := by
        simp only [call,dite_eq_right time,denied]
      rw [dead,diagram]
      simp only [dite_eq_right time,save_run]
      exact congrArg (fun t : Transcript (Fin M) ↦ t.record req (denied s))
        (ih _ _ fun h ↦ (time h).elim)

end BeeKEMVariants.Dynamic.Play
