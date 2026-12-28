import Scratch.BeeKEMPPT.ObserverState
import Proofs.BeeKEM.PPT.Frontier.HeightGuardMain

/-! An exact successor obligation can fail while the very same program
has a vanishing joint score in both worlds. -/

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ObserverState
open Live Live.Wide Live.Wide.Select Levels SingleChallenge
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open VisibleRoute.Coherent
open Meter (Actor)
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
  {z M : ℕ}

theorem no_positive {Ω R X : Type} (G : Game (User M) Ω X R) (k : Nat)
    (ω : Ω) (w : Nat → Bool) (j : Nat) (x : X) (start reply : R → Word)
    (n : Nat) (s : Machine.Cell) :
    (G.execute k ω w j x ((Machine.policy buffer M start reply).compile n s)).guess = false := by
  have query (d : ℕ) (v : Word) :
      ((Machine.policy buffer M start reply).move (some (d,v))).value =
        .inr (.compromise 0) :=
    Machine.parse_command (M := M) (.inr (.compromise 0))
  induction n generalizing j x s with
  | zero =>
    rcases s with _ | ⟨d,v⟩
    · rfl
    rw [Actor.compile, query]
    rfl
  | succ n ih =>
    rcases s with _ | ⟨d,v⟩
    · rfl
    rw [Actor.compile, query]
    dsimp only [Game.execute,Transcript.record]
    apply ih

set_option maxHeartbeats 640000

variable (S W m q r) (hh : ∀ z, 0 < h z)

theorem buffer_empty (z k : ℕ) (w : Nat → Bool) :
    {ω | Game.Accept k true ((flexGame S hh m q r z).run
      (flexActor (Machine.tagged buffer (channel S W m) W q r) z) k w ω)} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro ω acc
  have out := acc.2
  simp only [flexGame,flexActor,Phase.Private.run,Source.compiled_run] at out
  simp only [Phase.Private.read,Machine.tagged,Actor.select,Game.run,Actor.player,
    no_positive] at out
  contradiction

/-- With no private bits every actor is already an extension of itself. -/
theorem width_zero (S : Setup P bits) (z : Nat) (zero : bits z = 0)
    {U Ω σ : Type} [DecidableEq U] (D : Data U Ω (P z) (bits z))
    (A : Actor U (Agreement.Response U (P z) (bits z)) σ) : Extension D A A := by
  refine ⟨rfl,rfl,fun _ y ↦ ⟨y,rfl⟩,?_,fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩
  intro _ _ _ _ _ _ _ v l same
  have inj : Function.Injective (Prod.fst : (P z).PK × (P z).SK → (P z).PK) := by
    intro a b eq
    refine Prod.ext eq ((S.e z).injective ?_)
    funext i
    have hi := i.isLt
    omega
  have eq : l = v.held := List.map_injective_iff.mpr inj same
  rw [eq]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem zero_ki : UniformSmall (flexKI S hh (Machine.tagged buffer (channel S W m) W q r)) := by
  refine ⟨_,Negligible.zero,fun z k _ ↦ ?_⟩
  simp only [flexKI, Game.ki,Game.outputProb,buffer_empty,sub_self,abs_zero,ENNReal.ofReal_zero]
  exact le_rfl

variable {S W m q r hh}
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem secure (p : Inputs S W m q r) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (honest : Negligible S.honestError) :
    FlexSecure hh S (Machine.tagged buffer (channel S W m) W q r) :=
  (HeightGuard.iff_ki (hh := hh) (T := Machine.tagged buffer (channel S W m) W q r)
    room honest p).mpr (zero_ki (S := S) (W := W) (m := m) (q := q) (r := r) hh)

theorem comparison (p : Inputs S W m q r) (hk : HKR S W)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (honest : Negligible S.honestError) :
    FlexSecure hh S (Machine.tagged buffer (channel S W m) W q r) ∧
    (∀ z (start : Start P bits z (m z)), ∃ B, Extension
      (Phase.Private.protocol S hh m q z) (ObserverState.actor S W z start) B) ∧
    (∀ b : Machine.Program, ∀ᶠ z in Filter.atTop, 0 < bits z →
      ∀ start alt, ¬realizes S W b z (m z) (q z) (h z) (hh z) start alt) := by
  refine ⟨secure p room honest,fun z start ↦ ?_,fun b ↦ ?_⟩
  · exact extend _ _ (fun _ _ ↦ rfl)
  · exact (separation p hk b).mono (fun z hz pos ↦ hz pos _ _ _ (hh z))

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
/-- Fix even the original start maps. The eventual all-machine, same-state extension
property is equivalent to eventual zero width under the original HKR. -/
theorem all_extensions (p : Inputs S W m q r) (hk : HKR S W) (hh : ∀ z, 0 < h z)
    (start : ∀ z, Start P bits z (m z)) :
    (∀ a : Machine.Program, ∃ b : Machine.Program, ∀ᶠ z in Filter.atTop,
      Extension (Phase.Private.protocol S hh m q z)
        (Machine.policy a (m z) (start z) (responseCode S W z))
        (Machine.policy b (m z) (start z) (responseCode S W z))) ↔
    ∀ᶠ z in Filter.atTop, bits z = 0 := by
  constructor
  · intro existsAll
    obtain ⟨b,agree⟩ := existsAll buffer
    filter_upwards [separation p hk b,agree] with z sep same
    exact Nat.eq_zero_of_not_pos (fun pos ↦ sep pos _ _ _ (hh z) (start z) (start z) same)
  · intro zero a
    exact ⟨a,zero.mono fun z hz ↦ width_zero S z hz _ _⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ObserverState
