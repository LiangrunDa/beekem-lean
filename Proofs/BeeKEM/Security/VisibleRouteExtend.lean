module

public import Proofs.BeeKEM.Security.VisibleRouteFactor
public import Proofs.BeeKEM.Security.VisibleRouteActorEq

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent

open Agreement IdealSecret SingleChallenge
open Wide.Select.Meter (Actor)

variable {U Ω σ : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (D : Data U Ω P n) (A B : Actor U (Response U P n) σ)

structure Extension : Prop where
  boot : B.boot = A.boot
  move : B.move = A.move
  image : ∀ s y, ∃ z, B.resume s y = A.resume s z
  only : ∀ l, Redact.PublicOnly B l
  agree : ∀ (f : Transform Ω n) s (st : Backend U Ω P) k r (b : Bool) (ω : Coins Ω (Bits n)),
    D.Sourced st.1.1 → (A.move s).value = .inr r →
    let y := ((D.derived f).game.call k ω st r (resulting r b)).reply
    B.resume s y = A.resume s y

theorem extend (steady : ∀ a b, D.keys a = D.keys b) :
    ∃ B : Actor U (Response U P n) σ, Extension D A B := by
  choose g prop using fun s ↦ factor observe (Valid D) (faithful D steady)
    (fun v ↦ A.resume s (.inl (.snapshot v)))
  let resume (s : σ) (y : Response U P n) :=
    match (A.move s).value, y with
    | .inr (.compromise _), .inl (.snapshot v) => g s v
    | _, _ => A.resume s y
  refine ⟨⟨A.boot,A.move,resume⟩,rfl,rfl,?_,?_,?_⟩
  · intro s y
    change ∃ z, resume s y = A.resume s z
    unfold resume
    split
    · rename_i v _
      obtain ⟨u,_,eq⟩ := (prop s).2.2 v
      exact ⟨.inl (.snapshot u),eq⟩
    · exact ⟨_,rfl⟩
  · intro l d s _ _ x go v held eq
    change (A.move s).value = _ at go
    change (resume s _).value = (resume s _).value
    simp only [resume,go]
    exact congrArg Cost.Tick.value ((prop s).2.1 _ v (Prod.ext rfl eq))
  intro f s st k r bit ω src go
  change resume s _ = A.resume s _
  cases r with
  | compromise x =>
    change resume s (.inl (.snapshot (D.snapshot st.1.1 k x))) =
      A.resume s (.inl (.snapshot (D.snapshot st.1.1 k x)))
    simp only [resume,go]
    exact (prop s).1 _ ⟨st.1.1,k,x,src,rfl⟩
  | _ => simp only [resume,go]

variable {D A B}

theorem Extension.reached (ext : Extension D A B) {d : Nat} {s : σ}
    (reach : B.Reached d s) : A.Reached d s := by
  induction reach with
  | start y => rw [ext.boot]; exact .start y
  | @after d s r _ go y ih =>
    obtain ⟨z,eq⟩ := ext.image s y
    rw [eq]
    rw [ext.move] at go
    exact .after ih go z

theorem Extension.within (ext : Extension D A B) {l u : Nat} (bound : A.Within l u) :
    B.Within l u := by
  constructor
  · rw [ext.boot]; exact bound.boot
  · intro d s reach le
    rw [ext.move]
    exact bound.move d s (ext.reached reach) le
  intro d s r reach lt go y
  obtain ⟨z,eq⟩ := ext.image s y
  rw [eq]
  rw [ext.move] at go
  exact bound.resume d s r (ext.reached reach) lt go z

theorem Extension.run (ext : Extension D A B) (f : Transform Ω n)
    (l k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) :
    (D.derived f).game.run (B.player l) k w ω =
      (D.derived f).game.run (A.player l) k w ω :=
  same_run D f A B ext.boot ext.move (ext.agree f) l k ω w

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent
