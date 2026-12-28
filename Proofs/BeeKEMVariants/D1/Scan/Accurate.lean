module

public import Proofs.BeeKEMVariants.D1.Scan.Step

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Entry

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller
open Proofs.BeeKEM.Variants.C1

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (a : Fields.Machine.Program)

theorem advanceRow_value {K m₀ z₀ : ℕ}
    (v : D1Port.World P bits z₀ K (m₀+1) Fields.Machine.Cell)
    (i j₀ : Fin K) (x : Fold.Input)
    (hz : z x = z₀) (hm : M p x = m₀+1) (hq : Q p x = K)
    (hn : n p x = bits z₀) (hk : k x = v.k) (hj : j x = j₀.val)
    (hs : slot p x = (Birth.session (m₀+1) j₀).val) (ht : t p x = v.t)
    (hl : lane x = D1Exec.laneCode S W z₀ v.lane)
    (hi : ∀ b, v.ideal b = KeyLaw.readBits (bits z₀) (Product.part (bits z₀) b.val (ideals x)))
    (hc : v.client = D1Port.client S W a z₀ m₀ (player x)) (hp : v.π = primitive S z₀) :
    advanceRow p a x (code W z₀ v j₀ i.val) i.val =
      code W z₀ v j₀ (i.val+1) := by
  have hd := D1PortRun.resolve_eq hc i
  rw [← v.old i] at hd
  have hstate := D1Logic.Roll.advance_eq W z₀ v i
  rw [D1Logic.Roll.code_eq W z₀ v i] at hstate
  have send := D1Link.emit_eq p.good.share v hp i
  have respond := D1Logic.Lookup.reply_value S W z₀ v (ideals x) hi i
  have stored := D1PortRun.advance_eq hc i
  have he := D1Logic.Lookup.mark_step v i (Birth.session (m₀+1) j₀)
  simp only [advanceRow,code,D1Logic.Roll.code_eq W z₀ v i,← v.old i,
    hm,hq,hz,hj,hn,hk,hl,ht,hs,hd,send]
  rw [D1PortRun.stop_eq hc i,D1PortRun.req_eq hc i]
  rw [D1Logic.core_encode,hstate,respond,stored,Roll.update_eq,← he]

variable (z₀ k₀ : ℕ) (j₀ : Fin (D1Bounds.Q q z₀)) (s : Bool) (w u : Word)
    (d : Env (D1Bounds.B q m z₀) (MaterialAt P bits z₀))

local notation "raw" => input p z₀ k₀ j₀ s w u d
local notation "tr" => trace p a z₀ k₀ j₀ s w u d

theorem advanceRow_eq (i : Fin (D1Bounds.Q q z₀)) :
    advanceRow p a raw (code W z₀ tr j₀ i.val) i.val =
      code W z₀ tr j₀ (i.val+1) :=
  advanceRow_value p a tr i j₀ raw rfl rfl rfl rfl rfl rfl (slot_input ..)
    (t_trace ..) rfl (fun _ ↦ rfl) rfl rfl

end BeeKEMVariants.Dynamic.Embedding.Sensor.Entry
