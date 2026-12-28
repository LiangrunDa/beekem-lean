module

public import Proofs.BeeKEM.Security.VisibleRouteCouple

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow

open Online Accounting Finset Agreement IdealSecret SingleChallenge

variable {m q h k v d : Nat} {hh : 0 < h} {i : Slot q} {s t : Transcript (User m)}

theorem charge (run : Replay.RealLog q hh v s) (hit : Screen.Accept v i.val s)
    (full : Cuts.Full hh v i s) (few : (Scan.leaks s.log).length * v ≤ d) :
    Cuts.price hh v i s ≤ (q+1)^d := by
  refine (Cuts.edits_bound run hit full).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)
  exact (edits_fee.trans (wallet_count run)).trans ((min_le_left _ _).trans
    ((Nat.mul_le_mul_right v (List.toFinset_card_le _)).trans few))

theorem Coupled.budget (pair : Coupled v k s t)
    (run : Replay.RealLog q hh v s) (le : v ≤ k)
    (all : ∀ j : Slot q, Screen.Accept k j.val t → Cuts.Full hh k j t)
    (few : (Scan.leaks s.log).length * v ≤ d) (hit : Screen.Accept v i.val s) :
    Cuts.Full hh v i s ∧ Cuts.price hh v i s ≤ (q+1)^d := by
  have full := pair.full le (all i (pair.mark hit))
  exact ⟨full,charge run hit full few⟩

variable {P : Suite} {Ω : Type} {n : Nat} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (b : Bool) (p : Veil.Plan (User m)) (B : Ω → Player P n m)
    (fill : P.SK)

structure Fits (v k d : Nat) (p : Veil.Plan (User m)) : Prop where
  pos : 0 < v
  le : v ≤ k
  cap : ∀ a x, min (p a x).value k ≤ v
  slots : ∃ J : Finset Nat, J.card * v ≤ d ∧ ∀ a x, (p a x).value ≠ 0 → a ∈ J

theorem budget (ok : Fits v k d p)
    (run : Replay.RealLog q hh v (Endpoint.run D f
      (fun x ↦ Veil.guard p k (Redact.overlay fill k (B x))) v b ω))
    (full : ∀ i : Slot q, Screen.Accept k i.val
      (Endpoint.run D f (fun x ↦ Redact.player fill p (B x)) k b ω) →
      Cuts.Full hh k i (Endpoint.run D f (fun x ↦ Redact.player fill p (B x)) k b ω))
    (hit : Screen.Accept v i.val (Endpoint.run D f
      (fun x ↦ Veil.guard p k (Redact.overlay fill k (B x))) v b ω)) :
    Cuts.Full hh v i (Endpoint.run D f
      (fun x ↦ Veil.guard p k (Redact.overlay fill k (B x))) v b ω) ∧
    Cuts.price hh v i (Endpoint.run D f
      (fun x ↦ Veil.guard p k (Redact.overlay fill k (B x))) v b ω) ≤ (q+1)^d := by
  have pair := restore D f ω (fun _ ↦ b) p (B ω.1) fill ok.pos ok.le ok.cap
  apply pair.budget run ok.le full _ hit
  obtain ⟨J,small,allowed⟩ := ok.slots
  exact (Nat.mul_le_mul_right v (locations (v := v) D f ω (fun _ ↦ b) p
    (EndFilter.wrap (Veil.test k) (Redact.overlay fill k (B ω.1))) J allowed)).trans small

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow
