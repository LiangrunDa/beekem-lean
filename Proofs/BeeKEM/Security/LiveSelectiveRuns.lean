module

public import Proofs.BeeKEM.Security.LiveSelectiveChange
public import Proofs.BeeKEM.Security.PhaseIntegral

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open IdealSecret

variable {U Ω : Type} {P : Suite} {n : Nat}
    {use : U → Nat → Prop}

variable [DecidableEq U]

theorem tree_change (I : Inputs U P) (k : Nat)
    {A : Game.Player U (Controller.Reply n (Reply U P))} (reads : Reads use A)
    (out : Root U P → Bits n) (t : Nat → Bits n) (b d : Nat → Bool) :
    let run := fun w ↦ ((I.tree A k).fill out).eval (Controller.schedule w t)
    run b ≠ run d → Used use (run b) (run d) :=
  I.script_change out t b d k (a := A (.inl (.ready I.initial))) (s := (none,∅))
    (save := id) (j := 0) (Finset.notMem_empty _) (covered_none _) (fun _ _ ↦ id) (reads _)

theorem derived_change (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    {A : Game.Player U (Controller.Reply n (Reply U P))} (reads : Reads use A)
    (ω : SingleChallenge.Coins Ω (Bits n)) (b d : Nat → Bool) :
    let run := fun w ↦ visible ((D.derived f).game.run A k w ω)
    run b ≠ run d → Used use (run b) (run d) := by
  rcases ω with ⟨x,t⟩
  simp only [D.derived_tree]
  exact tree_change _ _ reads _ _ b d

end Proofs.BeeKEM.Security.Live.Public

namespace Proofs.BeeKEM.Security.Live.Phase

open IdealSecret

variable {U : Type} [DecidableEq U] {P : Suite} {n lo hi k Q N : Nat} {use : U → Nat → Prop}

theorem wrap_reads {a : Play U P n} (reads : Public.ReadsOnly use a)
    (p : Fin lo → Bits n) (g : Seen U P) (qs : List (Query U)) (j k hi : Nat) :
    Public.ReadsOnly use (wrap k hi p g qs j a) := by
  induction a generalizing g qs j with
  | stop => rw [wrap]; trivial
  | ask r next ih =>
    rw [wrap]
    constructor
    · intro u c eq off z w
      cases r <;> simp only [send] at eq
      all_goals try contradiction
      split at eq <;> try contradiction
      obtain ⟨rfl,rfl⟩ := Request.challenge.inj eq
      simp only [advance,record,respond]
      split
      · rfl
      · rw [reads.1 _ _ rfl off z w]
    · intro y
      exact ih _ (reads.2 _) _ _ _

theorem stage_reads {A : Player U P n} (reads : Public.Reads use A)
    (J : Partition Q N) (k : Nat) (s : Seed n N Q) :
    Public.Reads use (stage J k s A) :=
  fun y ↦ wrap_reads (reads y) _ _ _ _ _ _

end Proofs.BeeKEM.Security.Live.Phase
