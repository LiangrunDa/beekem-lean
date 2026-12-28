module

public import Proofs.BeeKEM.PPT.Frontier.PathBalance

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open IdealSecret
open Live.Wide.Select.Meter (Actor)

private theorem follows_of_stable {m n q : Nat} {P : Suite} {σ : Type} {fill : P.SK}
    {C : Actor (User m) (Messages m P n) σ} (ok : VisibleRoute.Secret.Stable fill C q)
    (pre post : History m P n) {u : Request (User m)} {y y' : Messages m P n} (b : Bool)
    (change : Replace fill u y y') (d l : Nat) (s : σ) (reach : C.Reached d s) (budget : d+l = q) :
    Follows (C.compile l s) (pre ++ (u,y)::post) b ↔
      Follows (C.compile l s) (pre ++ (u,y')::post) b := by
  induction l generalizing d s pre with
  | zero => cases pre <;> rfl
  | succ l ih =>
    rw [Actor.compile]
    cases go : (C.move s).value with
    | inl => cases pre <;> rfl
    | inr req =>
      cases pre with
      | nil =>
        simp only [List.nil_append,Follows]
        apply and_congr_right
        rintro rfl
        cases change with
        | keep => rfl
        | secret x v dark pk sk len pos shape =>
          rw [ok d s reach (by omega) x go v dark pk sk len pos shape]
      | cons p pre =>
        obtain ⟨r,w⟩ := p
        simp only [List.cons_append,Follows]
        exact and_congr_right fun _ ↦ ih pre (d+1) _ (.after reach go w) (by omega)

theorem permutes_of_stable {m n r q : Nat} {P : Suite} {σ : Type} {fill : P.SK}
    (C : Fin r → Select.Meter.Actor (User m) (Messages m P n) σ) (y : Messages m P n)
    (ok : ∀ i, VisibleRoute.Secret.Stable fill (C i) q) :
    Permutes fill (fun i ↦ (C i).player q y) := by
  intro pre post u v v' b change
  refine ⟨Equiv.refl _,fun i ↦ ?_⟩
  exact follows_of_stable (ok i) pre post b change 0 q _ (.start y) (Nat.zero_add q)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths
