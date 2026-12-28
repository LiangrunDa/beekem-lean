module

public import Proofs.BeeKEM.PPT.Frontier.PlayerMode

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Select.Meter (Actor)

variable {P : Suite} {M n : Nat} {σ : Type} {V : Actor.Code P M n σ}
    {c : Bool} {d t : Nat} {x : Option (Nat × σ)}

theorem guarded_reached (reach : (Guarded.player (Guarded.mode c V d)).Reached t x)
    (i : Nat) (s : σ) (eq : x = some (i,s)) : i = d - t ∧ V.Reached t s := by
  induction reach generalizing i s with
  | start y =>
    cases y with
    | none => contradiction
    | some y =>
      change some (d,(V.boot y).value) = some (i,s) at eq
      cases eq
      exact ⟨rfl, .start y⟩
  | @after t x req _ asked y ih =>
    rcases x with _ | ⟨j,a⟩
    · contradiction
    cases y with
    | none => contradiction
    | some y =>
      change some (j-1,(V.resume a y).value) = some (i,s) at eq
      cases eq
      obtain ⟨count, prior⟩ := ih j a rfl
      refine ⟨by rw [count, Nat.sub_sub], .after prior (req := req) ?_ y⟩
      cases c
      · exact asked
      · exact Compile.Track.request V (s := (j,a)) asked

theorem mode_some_length (e : σ → Word) (i : Nat) (s : σ) :
    (modeState e (some (i,s))).length = 2*i + (e s).length + 4 := by
  simp only [modeState, maybeCode, present, pair, frame, length_encProd, encBits_apply,
    List.length_singleton, encUnary_apply, List.length_replicate]
  omega

theorem mode_length (reach : (Guarded.player (Guarded.mode c V d)).Reached t x)
    (e : σ → Word) (B : Nat) (bound : ∀ s, V.Reached t s → (e s).length ≤ B) :
    (modeState e x).length ≤ 2*d + B + 8 := by
  rcases x with _ | ⟨i,s⟩
  · change 1 ≤ 2*d + B + 8
    omega
  · obtain ⟨count, prior⟩ := guarded_reached reach i s rfl
    have len := bound s prior
    rw [mode_some_length]
    omega

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
