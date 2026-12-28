module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsSplit
public import Proofs.BeeKEM.Security.CommonPackSyntaxWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

def audit (F : Syntax.Form (User m)) (r q : Nat) : Bool :=
  (List.range (F.limit+1)).all fun i ↦
    (F.scored (i+1)).all fun t ↦
      decide ((blocks (i+1) t.log).length ≤ r) && Common.clear q (Common.all m) (i+1) t

theorem audit_iff (F : Syntax.Form (User m)) :
    audit F r q = true ↔
    ∀ k, 1 ≤ k → k ≤ F.limit+1 → ∀ t ∈ F.scored k,
      (blocks k t.log).length ≤ r ∧ Common.clear q (Common.all m) k t = true := by
  simp only [audit,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro ok k pos le
    obtain _|k := k
    · omega
    · exact ok _ le
  · exact fun ok i lt ↦ ok (i+1) (Nat.succ_pos i) lt

theorem clear_cap {N : Nat} (bound : t.log.length ≤ N)
    (short : Common.clear q (Common.all m) (min k (N+1)) t = true) :
    Common.clear q (Common.all m) k t = true := by
  rw [Common.clear,Scan.outsideWallet_iff,Scan.limits_iff] at short ⊢
  intro d hit
  exact (min_le_iff.mp (short _ hit)).resolve_right fun bad ↦
    Nat.not_succ_le_self N (bad.trans ((Scan.limit_bound hit).trans bound))

theorem audit_ok {F : Syntax.Form (User m)} (checked : audit F r q = true) (pos : 0 < k)
    (hit : t ∈ F.scored k) (log : RealLog t.dag t.log) : Accounted r q k t := by
  have short := F.cap_scored pos hit
  obtain ⟨mem,accept⟩ := (Syntax.Form.mem_scored _ _).mp hit
  obtain ⟨small,clear⟩ := (audit_iff _).mp checked _ (le_min pos (Nat.succ_pos _))
    (min_le_right _ _) t short
  refine ⟨.of_gap log ((Spaced.of_blocks small).grow (min_le_left _ _)),?_⟩
  rw [DutiesAt,← Lottery.clear_iff_duties log pos, Common.lottery_clear_iff]
  exact fun _ ↦ clear_cap (Syntax.Form.length mem) clear

variable {P : Suite} {n : Nat} {A : Wide.Player P n m}

def Policy (r q : Nat) (A : Wide.Player P n m) : Prop :=
  ∀ {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat), 0 < k →
    ∀ (w : Nat → Bool) (ω : SingleChallenge.Coins Ω (IdealSecret.Bits n)),
      let t := Public.visible ((D.derived f).game.run A k w ω)
      Game.Accept k true t → Accounted r q k t

theorem Policy.of_audit {F : Syntax.Form (User m)} (checked : audit F r q = true)
    (allowed : F.Allows A) : Policy r q A := by
  intro Ω D f k pos w ω u won
  exact audit_ok checked pos (allowed.scored k D f ω.1 ω.2 w won) (real_log_derived D k ω w A f)

theorem Policy.of_gaps {F : Syntax.Form (User m)} (allowed : F.Allows A)
    (localOK : Allowed A) (short : ∀ t ∈ F.records, (blocks 1 t.log).length ≤ r) :
    Policy r q A := by
  intro Ω D f k pos w ω u _
  have log : RealLog u.dag u.log := real_log_derived D k ω w A f
  have enough : Concise r q k u :=
    .of_gap log ((Spaced.of_blocks (short u (allowed.derived k D f ω.1 ω.2 w))).grow pos)
  exact .scheduled enough log pos (localOK.scheduled D f k w ω)

theorem Policy.of_count {F : Syntax.Form (User m)} (allowed : F.Allows A)
    (localOK : Allowed A) (short : ∀ t ∈ F.records, (Scan.leaks t.log).toFinset.card ≤ r) :
    Policy r q A := by
  intro Ω D f k pos w ω u _
  have log : RealLog u.dag u.log := real_log_derived D k ω w A f
  have enough : Concise r q k u :=
    .of_card log.toEntryLog (short u (allowed.derived k D f ω.1 ω.2 w))
  exact .scheduled enough log pos (localOK.scheduled D f k w ω)

def precheck (F : Syntax.Form (User m)) (r : Nat) : Bool :=
  verify F && F.records.all (fun t ↦ decide ((blocks 1 t.log).length ≤ r) ||
    decide ((Scan.leaks t.log).toFinset.card ≤ r))

theorem Policy.of_precheck {F : Syntax.Form (User m)} (checked : precheck F r = true)
    (allowed : F.Allows A) : Policy r q A := by
  simp only [precheck,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    at checked
  intro Ω D f k pos w ω u _
  have log : RealLog u.dag u.log := real_log_derived D k ω w A f
  apply Accounted.scheduled _ log pos ((allowed_of_verify checked.1 allowed).scheduled D f k w ω)
  rcases checked.2 u (allowed.derived k D f ω.1 ω.2 w) with short|small
  · exact .of_gap log ((Spaced.of_blocks short).grow pos)
  · exact .of_card log.toEntryLog small

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
