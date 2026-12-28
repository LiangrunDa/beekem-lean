module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoBook
public import Proofs.BeeKEM.Security.PhasePrivateSinglePlayer
public import Proofs.BeeKEM.Security.PhaseWindowSingle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single

open IdealSecret SingleChallenge Wide Wide.Select
open Window Agreement.Observe.Windows
open Learning.BatchFit.Prune.Sampling (Setup)

section Execution
variable {U R Ω S : Type} {A : Game.Player U R} {a : Strategy U R} {b : Nat}

theorem Within.execute (ok : Within a b) (G : Game U Ω S R) (k : Nat)
    (ω : Ω) (w : Nat → Bool) (i : Nat) (s : S) :
    challengeCount (G.execute k ω w i s a).log ≤ b := by
  induction a generalizing b i s with
  | stop => simp [Game.execute,challengeCount]
  | ask r next ih =>
    rw [Within] at ok
    rw [Game.execute,Transcript.count]
    exact (Nat.add_le_add_left (ih _ (ok.2 _) _ _) _).trans
      (Nat.add_sub_of_le ok.1).le

theorem Once.count (one : Once A) (G : Game U Ω S R)
    (k : Nat) (w : Nat → Bool) (ω : Ω) :
    challengeCount (G.run A k w ω).log ≤ 1 :=
  (one _).execute G k ω w _ _

theorem count_prefix {xs ys : List (Query U)} (sub : xs <+: ys) :
    challengeCount xs ≤ challengeCount ys := by
  obtain ⟨rest,rfl⟩ := sub
  simp [challengeCount,List.countP_append]

theorem Once.prefix (one : Once A) (G : Game U Ω S R)
    (k : Nat) (w : Nat → Bool) (ω : Ω) {xs : List (Query U)}
    (sub : xs <+: (G.run A k w ω).log) : challengeCount xs ≤ 1 :=
  (count_prefix sub).trans (one.count G k w ω)

end Execution

section Targets
variable {m q : Nat} {R Ω S : Type} {A : Game.Player (User m) R}
  {qs : List (Query (User m))} {use use' : Common.Access m} {i j : Wide.Slot q}

theorem Once.latest (one : Once A) (G : Game (User m) Ω S R)
    (k : Nat) (w : Nat → Bool) (ω : Ω) (d : Nat) :
    challengeCount (Agreement.Observe.Windows.latest d (G.run A k w ω).log) ≤ 1 :=
  one.prefix G k w ω (latest_pre d _)

theorem Once.front (one : Once A) (G : Game (User m) Ω S R)
    (k : Nat) (w : Nat → Bool) (ω : Ω) (d : Nat) :
    challengeCount (Last.front d (Public.visible (G.run A k w ω))).log ≤ 1 :=
  one.latest G k w ω d

theorem unique (le : challengeCount qs ≤ 1)
    (x : Common.Targets use qs i) (y : Common.Targets use' qs j) : i = j := by
  obtain ⟨_,_,_,xi⟩ := x.1
  obtain ⟨_,_,_,yj⟩ := y.1
  exact Fin.ext (Nat.succ.inj (Query.challenge.inj (unique_challenge le xi yj)).2.2)

end Targets

section Families
variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {A : Original P bits m σ r} {T : Tagged P bits m q σ r}
    {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {j z a : Nat}

theorem RawOnce.history (one : RawOnce q A)
    {t} (ht : t ∈ Cross.Projection.histories hh S f (fun i u _ ↦ rawPlayer q A i u) j z a) :
    challengeCount t.log ≤ 1 := by
  obtain ⟨ω,rfl⟩ := ht
  exact (one z j).front ((protocol S hh m q z).derived (f z)).game a (fun _ ↦ false) ω a

theorem FlexOnce.history (one : FlexOnce T)
    {t} (ht : t ∈ Cross.Projection.histories hh S f (flexPlayer T) j z a) :
    challengeCount t.log ≤ 1 := by
  obtain ⟨ω,rfl⟩ := ht
  exact (one z j (Derived.tags ω.1)).front
    ((protocol S hh m q z).derived (f z)).game a (fun _ ↦ false) ω a

end Families

end Proofs.BeeKEM.Security.Live.Phase.Private.Single
