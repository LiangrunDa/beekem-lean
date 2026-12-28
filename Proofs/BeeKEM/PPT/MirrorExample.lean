module

public import Proofs.BeeKEM.PPT.Mirror
public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorThree

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.MirrorExample

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Traffic.Bands.Mirror
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Example.Meter (States)

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {d : Nat}

abbrev Plans (P : Nat → Suite) (bits m r : Nat → Nat) :=
  DrawCode r (fun z ↦ Example.Meter.Setup (P z) (bits z) (m z))

abbrev Policies (P : Nat → Suite) (bits m q r : Nat → Nat) :=
  DrawCode r (fun z ↦ (Wide.Slot (q z) → (P z).PK) →
    Cost.Tick (Example.Meter.Setup (P z) (bits z) (m z)))

def raw (A : Plans P bits m r) : Phase.Private.Original P bits m (States P bits m) r :=
  fun z i ↦ (A z i).map Example.Meter.Setup.run

def flex (B : Policies P bits m q r) : Tagged P bits m q (States P bits m) r :=
  fun z i ↦ (B z i).map fun choose tags ↦ (choose tags).map Example.Meter.Setup.run

def Fits {U : Suite} {n u : Nat} (c : Example.Meter.Setup U n u) (q d : Nat) :=
  Example.budget c.batch ≤ q ∧ Example.places c.batch ≤ d

private theorem checked {U : Suite} {n u l k : Nat} {Ω : Type}
    (D : Data (User u) Ω U n) (g : Transform Ω n) (ω : Coins Ω (Bits n)) (b : Bool)
    (c : Example.Meter.Setup U n u) (ok : Fits c l d) (hk : 1 ≤ k) :
    let t := Public.visible ((D.derived g).game.run (c.run.player (l+1)) k (fun _ ↦ b) ω)
    Game.Accept k true t → Test d l k t := by
  unfold Example.Meter.Setup.run
  rw [Example.Meter.player _ _ (Nat.succ_le_succ ok.1)]
  intro t hit
  have test := Example.tested D g k (fun _ ↦ b) ω.1 ω.2 c.batch
    (Example.Meter.route c.decide) (Example.Meter.judge c.decide) ok.1 hk hit
  exact ⟨test.1, test.2.trans ok.2⟩

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

theorem raw_tested (A : Plans P bits m r)
    (ok : ∀ z i, Fits (A z i).value (q z) d) :
    Tested d hh S f (fun _ j z _ ↦ rawPlayer q (raw A) j z) := by
  intro a j z ω b ha
  exact checked (protocol S hh m q z) (f z) ω b (fix A j z) (ok z _) ha

theorem flex_tested (B : Policies P bits m q r)
    (ok : ∀ z i tags, Fits ((B z i).value tags).value (q z) d) :
    Tested d hh S f (fun _ ↦ flexPlayer (flex B)) := by
  intro a j z ω b ha
  exact checked (protocol S hh m q z) (f z) ω b
    ((fix B j z) (Derived.tags ω.1)).value (ok z _ _) ha

open Growing.RepeatedRecovery
open Example.Meter (yes)

variable (p turns : Nat → Nat) (watch : Nat → Watch)

def queries (p turns : Nat → Nat) (z : Nat) :=
  Example.Meter.Three.cap (p z) (turns z + 1)

theorem queries_poly (hp : PolyBound p) (ht : PolyBound turns) :
    PolyBound (queries p turns) :=
  ((PolyBound.const 14).add ((PolyBound.const 2).mul hp)).add
    ((PolyBound.const 2).mul (ht.add (PolyBound.const 1)))

def three (P : Nat → Suite) (bits : Nat → Nat) :
    Plans P bits (fun _ ↦ 2) (fun _ ↦ 0) :=
  fun z _ ↦ ⟨Example.Meter.Three.plan (p z) (turns z + 1) (watch z)
    (yes fun _ ↦ ⟨true, 1⟩), 1⟩

variable {g : ∀ z, Transform (Draw (P z) 2 (queries p turns z) (h z)) (bits z)}

theorem three_tested :
    Tested 2 hh S g (fun _ j z _ ↦
      rawPlayer (queries p turns) (raw (three p turns watch P bits)) j z) :=
  raw_tested _ fun z _ ↦ ⟨(Example.Meter.Three.cap_eq (p z) (turns z + 1) (watch z)).le,
    le_rfl⟩

theorem three_accept (a j z : Nat)
    (ω : Coins (Draw (P z) 2 (queries p turns z) (h z)) (Bits (bits z)))
    (b : Bool) (ha : 1 ≤ a) (enough : a ≤ turns z + 1) :
    let t := Joint.run a (protocol S hh (fun _ ↦ 2) (queries p turns) z) (g z)
      (fun _ ↦ rawPlayer (queries p turns) (raw (three p turns watch P bits)) j z) ω b
    Game.Accept a true t ∧ Query.compromise 0 (earlyView (p z + 1)) ∈ t.log ∧
      Query.update 0 (p z + 3) ∈ t.log := by
  intro t
  have hit := Example.Meter.Three.reached (protocol S hh (fun _ ↦ 2) (queries p turns) z)
    (g z) a (fun _ ↦ b) (p z) (turns z + 1) (watch z) ω.1 ω.2 ha enough true
  have reached : Broadcast.Reached (P z) 0 1 [] (p z) (turns z + 1) (watch z) t.dag t.log :=
    hit.2.2
  exact ⟨hit.1, (reached.early (p z + 1) (Nat.succ_pos _) le_rfl
    (by simp [Growing.RepeatedRecovery.observe])).2.1, reached.recovery.1⟩

theorem three_stores_snapshots (bits : Nat → Nat) (z j : Nat) (pk : (P z).PK)
    {x y : (P z).SK} (ne : x ≠ y) :
    ¬ Levels.Redact.PublicOnly (fix (raw (three (fun _ ↦ 0) turns watch P bits)) j z)
      (queries (fun _ ↦ 0) turns z + 1) := by
  let C := fix (raw (three (fun _ ↦ 0) turns watch P bits)) j z
  let start : Wave.Response (User 2) (P z) (bits z) := .inl (.ready fun _ ↦ pk)
  let s₀ := (C.boot start).value
  let s₁ := (C.resume s₀ (.inl (.created 0 pk))).value
  let s₂ := (C.resume s₁ (.inl .denied)).value
  have h₀ : C.Reached 0 s₀ := .start start
  have h₁ : C.Reached 1 s₁ := .after (req := .create 0 []) h₀ rfl (.inl (.created 0 pk))
  have h₂ : C.Reached 2 s₂ := .after (req := .update 0) h₁ rfl (.inl .denied)
  have go : (C.move s₂).value = .inr (.compromise 0) := rfl
  let v : Snapshot (User 2) (P z) := ⟨∅, 0, none, [], [(pk,y)]⟩
  intro only
  have lt : 2 < queries (fun _ ↦ 0) turns z + 1 := by
    unfold queries Example.Meter.Three.cap
    omega
  have same := only 2 s₂ h₂ lt 0 go v [(pk,x)] rfl
  have history := congrArg (fun s ↦ s.2.2) same
  have held : [(pk,x)] = [(pk,y)] := congrArg Snapshot.held
    (Reply.snapshot.inj (Sum.inl.inj (List.cons.inj history).1))
  exact ne (congrArg Prod.snd (List.cons.inj held).1)

end Proofs.BeeKEM.Security.PPT.MirrorExample
