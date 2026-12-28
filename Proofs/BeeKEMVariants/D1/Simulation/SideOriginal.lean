module

public import Proofs.BeeKEMVariants.D1.Simulation.SideArena

@[expose] public section

namespace BeeKEMVariants.Dynamic.Side

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open PPT PPT.Frontier PPT.Frontier.Fields
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r s : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A : ℕ → Type}

variable {T : Type} {z : ℕ} {b : ℕ → ℕ} {D : Driver}
    {c : Stage.Client (m z+1) (P z).PK (P z).SK (Bits (bits z)) T}
    {C : D1Port.Family P bits m r A}

def original (c : Stage.Client (m z+1) (P z).PK (P z).SK (Bits (bits z)) T) :
    Actor (Fin (m z+1)) (Raw P bits m z × Word) T where
  boot _ := ⟨c.init,1⟩
  move h := ⟨c.move h,1⟩
  resume h y := ⟨c.react h y.1,1⟩

def includeClient (C : D1Port.Family P bits m r A) : Family P bits m r A :=
  fun z t ↦ original (m := m) (P := P) (bits := bits) (z := z) (C z t)

def forget (D : Driver) : Driver where
  boot w := D.boot (D1Port.bootWord (Inspect.qTag w) (left (right w)))
  move := D.move
  resume x := D.resume (x.1,left x.2)

theorem forget_time (h : D.Time) : (forget D).Time := by
  have x := ComputableInPolyTime.id' (encIn := encProd encBits encBits)
  exact ⟨h.boot.comp (D1Port.bootWord_time (Inspect.qTag_time id') (left_time (right_time id'))),
    h.move,h.resume.comp (x.fst'.prod (left_time x.snd'))⟩

local notation "orig" => original (m := m) (P := P) (bits := bits) (z := z) c

theorem original_reached {i : ℕ} {x : T} (live : (orig).Reached i x) :
    (D1Port.asActor c).Reached i x := by
  induction live with
  | start y => exact .start y.1
  | after _ ask y ih => exact .after ih ask y.1

theorem original_limited {n i : ℕ} {x : T} {u : Word}
    (live : Limited orig (first S W z u) (showReply S W z) n i x) :
    Limited (D1Port.asActor c) (fun _ ↦ D1Port.bootWord z u) (D1Port.replyCode S W z) n i x := by
  induction live with
  | boot y short =>
    refine Limited.boot y.1 ?_
    simp only [first,clientInput,showReply,TreeStack.size_pair,TreeStack.size_unary,
      List.length_nil] at short
    rw [D1Port.boot_length]
    omega
  | after _ ask y short ih =>
    refine Limited.after ih ask y.1 ?_
    simp only [showReply,TreeStack.size_pair] at short
    omega

theorem include_uniform (ok : D1Port.Uniform S W m q r C) :
    Uniform S W m q r (includeClient C) := by
  obtain ⟨d,g,time,poly,acts⟩ := ok
  refine ⟨forget d,g,forget_time time,poly,?_⟩
  intro z t
  obtain ⟨e,h⟩ := acts z t
  refine ⟨e,fun y ↦ ?_,fun i x live le ↦ h.move i x (original_reached live) le,
    fun i x live le req ask y ↦ ?_,fun n i x live le ↦ h.size n i x (original_limited live) le⟩
  · simp only [forget,first,clientInput,Inspect.qTag,left_pair,right_pair,TreeStack.size_unary]
    exact h.boot y.1
  simp only [forget,showReply,left_pair]
  exact h.resume i x (original_reached live) le req ask y.1

theorem original_compile (S : Setup P bits) (W : Wire P) (f : Feed) (seed : Word)
    (d : ℕ) (h : Memo T) :
    (D1Port.asActor (client S W f z seed orig)).compile d h =
      (D1Port.asActor c).compile d h.2 := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [Actor.compile,Actor.compile]
    simp only [client,D1Port.asActor,original]
    cases c.move h.2 with
    | inl b => rfl
    | inr req =>
      apply congrArg (Strategy.ask req)
      funext y
      exact ih _

theorem original_run (p : Inputs S W m q r) (f : Feed) (s : ℕ → ℕ)
    (C : D1Port.Family P bits m r A) (z k : ℕ) (w : ℕ → Bool) (o : Samples S q m r s z) :
    (game p f s z).run (player (includeClient C) q z) k w o =
      (D1.game p z).run (D1.player (q := q) C z) k w (o.1,o.2.1,o.2.2.2) := by
  rcases o with ⟨u,g,v,X⟩
  rw [game,player,Play.Tape.run_eq (session p f s z)
    (fun h ↦ h.1.idx.state.hist.dag) (fun _ _ ↦ rfl)]
  refine Eq.trans (run S W f z (List.ofFn v)
    (Play.external (Q := D1Bounds.Q q z) p z (Stage.anchorAt m z) X)
    (includeClient C z u) k g w (D1Bounds.Q q z) rfl) ?_
  refine Eq.trans ?_ (ordinary_run p C z k w u g X).symm
  apply congrArg (fun a ↦ (Play.external (Q := D1Bounds.Q q z) p z
    (Stage.anchorAt m z) X).run a k w g)
  funext y
  exact original_compile (c := C z u) (z := z) (m := m) S W f (List.ofFn v)
    (D1Bounds.Q q z) (f.start (z,List.ofFn v),(C z u).init)

end BeeKEMVariants.Dynamic.Side
