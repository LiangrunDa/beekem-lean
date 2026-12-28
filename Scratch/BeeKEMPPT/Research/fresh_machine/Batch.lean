module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Trained

@[expose] public section

noncomputable section

namespace JointRows.Trained

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM.Security.PPT.Frontier.Fields (pair)
open scoped NNReal

variable {X : ℕ → Type} (μ : ∀ z, PMF (X z)) (v : ∀ z, X z → W)
    (s : Sample) (n : ℕ → ℕ)

def blind : Sample := fun _ ↦ s false

theorem blind_ready (hs : Ready s) : Ready (blind s) := fun _ ↦ hs false

def batch : Sample := fun b ↦ pack (if b then s else blind s) n

theorem batch_ready (hs : Ready s) (hn : ComputableInPolyTime n encUnary encUnary) :
    Ready (batch s n) := by
  intro b
  cases b
  · exact pack_time _ (blind_ready _ hs) hn
  · exact pack_time _ hs hn

def seed (p : ℕ × W) (x : W) : ProbComp W := do
  let b ← ProbComp.sampleDyadicCoin 1 1
  let y ← if b then pure x else s false p
  return pair (if b then [true] else [false]) y

theorem seed_time (hs : Ready s) :
    IsPPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun x ↦ seed s x.1 x.2) := by
  have h := hs false
  realize_ppt [seed]

theorem seed_law (p : ℕ × W) (b : Bool) :
    (ProbComp.eval (s b p)).bind (fun x ↦ ProbComp.eval (seed s p x)) =
      ProbComp.eval (tagged (if b then s else blind s) p) := by
  simp only [seed, tagged, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  congr 1 with j : 1
  cases j <;> cases b <;>
    simp only [blind, Bool.false_eq_true, ite_true, ite_false, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_const]

abbrev Slot := ((ℕ × W) × ℕ) × W
abbrev slotEncoding := encProd (encProd (encProd encUnary encBits) encUnary) encBits

def plug (x : Slot) : ProbComp (List W) := do
  let y ← seed s x.1.1 x.2
  let front ← OracleComp.replicate x.1.2 (tagged s x.1.1)
  let back ← OracleComp.replicate (n x.1.1.1 - (x.1.2+1)) (tagged (blind s) x.1.1)
  return front ++ (y :: back)

def code (x : Slot) : ProbComp W := encList encBits <$> plug s n x

theorem code_time (hs : Ready s) (hn : ComputableInPolyTime n encUnary encUnary) :
    IsPPTOn slotEncoding encBits (code s n) := by
  have hs1 := seed_time _ hs
  have ht := tagged_time s hs
  have hb := tagged_time (blind s) (blind_ready _ hs)
  unfold Valid at ht hb
  apply (isPPTOn_iff_encoded (output := encList encBits) (program := plug s n)).mp
  unfold slotEncoding
  realize_ppt [plug]

def inspector (d : Reader) : Menu := fun y ↦ do
  let state ← code s n y
  d (y.1.1,state)

theorem inspector_fast (hs : Ready s) (hn : ComputableInPolyTime n encUnary encUnary)
    (d : Reader) (hd : Fast d) : Uniform (inspector s n d) := by
  have ht := code_time _ _ hs hn
  unfold slotEncoding at ht
  unfold Fast at hd
  unfold Uniform
  realize_ppt [inspector]

def bridge (i : ℕ) (p : ℕ × W) : ProbComp (List W) := do
  let front ← OracleComp.replicate i (tagged s p)
  let back ← OracleComp.replicate (n p.1 - i) (tagged (blind s) p)
  return front ++ back

theorem plug_value (p : ℕ × W) (i : ℕ) (b : Bool) (hi : i < n p.1) :
    (ProbComp.eval (s b p)).bind (fun y ↦ ProbComp.eval (plug s n ((p,i),y))) =
      ProbComp.eval (bridge s n (if b then i+1 else i) p) := by
  have hj : n p.1 - i = n p.1 - (i+1) + 1 := by omega
  simp only [plug, ProbComp.eval_bind, ← PMF.bind_bind, seed_law]
  cases b
  · simp only [Bool.false_eq_true, ite_false, bridge, hj, OracleComp.replicate_succ,
      ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
  · simp only [ite_true, bridge, OracleComp.replicate_snoc, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_bind, PMF.bind_map, Function.comp_def, List.append_assoc, List.singleton_append]
    rw [PMF.bind_comm]

def hybrid (d : Reader) (z i : ℕ) : Game :=
  (μ z).bind fun x ↦ (ProbComp.eval (bridge s n i (z, v z x))).bind
    fun w ↦ ProbComp.eval (d ((z,v z x), encList encBits w))

theorem inspector_rate (d : Reader) (z i : ℕ) (hi : i < n z) (b : Bool) :
    rate μ v s (atRow (inspector s n d) i) b z =
      hybrid μ v s n d z (if b then i+1 else i) := by
  simp only [rate, trial, atRow, inspector, code, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def, hybrid]
  congr 1 with x : 1
  rw [← PMF.bind_bind, plug_value s n (z,v z x) i b hi]

theorem first_end (d : Reader) (z : ℕ) :
    hybrid μ v s n d z 0 = rate μ v (batch s n) d false z := by
  simp only [hybrid, bridge, OracleComp.replicate_zero, Nat.sub_zero, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind, List.nil_append, rate, trial, batch,
    Bool.false_eq_true, ite_false, pack, ProbComp.eval_map, PMF.bind_map, Function.comp_def]

theorem last_end (d : Reader) (z : ℕ) :
    hybrid μ v s n d z (n z) = rate μ v (batch s n) d true z := by
  simp only [hybrid, bridge, Nat.sub_self, OracleComp.replicate_zero, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind, List.append_nil, rate, trial, batch,
    ite_true, pack, ProbComp.eval_map, PMF.bind_map, Function.comp_def]

theorem batch_secure (hs : Ready s) (h : Secure μ v s)
    (hn : ComputableInPolyTime n encUnary encUnary) : Secure μ v (batch s n) := by
  intro d hd
  obtain ⟨ε,he,all⟩ := secure_selection μ v s n (inspector s n d) hs h hn
    (inspector_fast s n hs hn d hd)
  have close : Negligible (fun z ↦ Game.advantage
      (hybrid μ v s n d z 0) (hybrid μ v s n d z (n z))) := by
    apply Game.negligible_hybrid hn.polynomiallyBounded he.sqrt
    intro z i hi
    have e := all (fun k _ ↦ min i (n k)) (fun _ _ ↦ min_le_right _ _) z
    have q : score μ v s (atRow (inspector s n d) i) z ≤ ε z := by
      simpa only [selectedScore, score, min_eq_left hi.le] using e
    have r := NNReal.le_sqrt_iff_sq_le.mpr ((gap_sq μ v s _ _).trans q)
    rw [gap, inspector_rate μ v s n d z i hi true, inspector_rate μ v s n d z i hi false] at r
    exact (Game.advantage_comm _ _).le.trans r
  simp_rw [first_end, last_end] at close
  exact negligible_of_le close (fun _ ↦ (Game.advantage_comm _ _).le)

def coinMark (y : W) (b : Bool) : W := pair (if b then [true] else [false]) y

theorem blind_law (p : ℕ × W) :
    ProbComp.eval (tagged (blind s) p) =
      (ProbComp.eval (s false p)).bind fun y ↦
        (ProbComp.eval (ProbComp.sampleDyadicCoin 1 1)).map (coinMark y) := by
  simp only [tagged, blind, ite_self, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  rfl

theorem batch_law (p : ℕ × W) (b : Bool) :
    ProbComp.eval (batch s n b p) =
      (PMF.iid (ProbComp.eval (tagged (if b then s else blind s) p)) (n p.1)).map
        (fun a ↦ encList encBits (List.ofFn a)) := by
  simp only [batch, pack, ProbComp.eval_map, ProbComp.eval_replicate_iid,
    PMF.map_comp, Function.comp_def]

open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Bee

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem orientation_secure (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (hn : ComputableInPolyTime n encUnary encUnary) :
    Secure (rows p) (projection showBox) (batch (labels p) n) :=
  batch_secure _ _ _ _ (ready p) (projected_secure p hk se showBox) hn

theorem whole_square (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (t : Train) (ht : Valid t) (k : ℕ → ℕ) (h : ComputableInPolyTime k encUnary encUnary)
    (f : Menu) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧
      ∀ a : ℕ → Row × W → ℕ, (∀ z x, a z x ≤ k z) →
      ∀ z, selectedScore (loaded (rows p) (projection showBox) t) (view (projection showBox))
        (after (batch (labels p) n)) f a z ≤ ε z :=
  secure_selection _ _ _ k f (after_ready _ (batch_ready _ _ (ready p) hn))
    (secure _ _ _ _ ht (orientation_secure n p hk se showBox hn)) h hf

theorem whole_mixture (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (t : Train) (ht : Valid t) (k : ℕ → ℕ) (h : ComputableInPolyTime k encUnary encUnary)
    (f : Menu) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧
      ∀ a : ℕ → Row × W → ℕ, (∀ z x, a z x ≤ k z) →
      ∀ c : ℕ → Row × W → ℝ, (∀ z x, |c z x| ≤ 1) →
      ∀ z, |mixture (loaded (rows p) (projection showBox) t) (view (projection showBox))
        (after (batch (labels p) n)) f a c z| ≤ (ε z : ℝ) :=
  mixed_selection _ _ _ _ _ ht (batch_ready _ _ (ready p) hn)
    (orientation_secure n p hk se showBox hn) _ h hf

end JointRows.Trained
