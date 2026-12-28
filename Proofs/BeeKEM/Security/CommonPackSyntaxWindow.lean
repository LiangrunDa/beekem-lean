module

public import Proofs.BeeKEM.Security.CommonPackSyntaxFamily
public import Proofs.BeeKEM.Security.GeneralWalletCritical

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

variable {U : Type} [DecidableEq U]

theorem Branch.length {a : State U} {b : Branch U} {t : Transcript U} (hit : t ∈ b.records a) :
    t.log.length ≤ b.limit := by
  induction b generalizing t a with
  | stop b =>
    rw [records,List.mem_singleton] at hit
    subst t
    exact le_rfl
  | ask r d bs ih =>
    rw [records] at hit
    obtain ⟨i,_,chosen⟩ := List.mem_flatMap.mp hit
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp chosen
    exact Nat.succ_le_succ ((ih i mem).trans
      (Finset.le_sup (f := fun i ↦ (bs i).limit) (Finset.mem_univ i)))

theorem Form.length {S : Form U} {t : Transcript U} (hit : t ∈ S.records) :
    t.log.length ≤ S.limit := by
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hit
  exact (Branch.length mem).trans
    (Finset.le_sup (f := fun i ↦ (S.start i).limit) (Finset.mem_univ i))

variable {m q W : Nat} (S : Form (User m)) (F : Feature m q W)
    (use : Access m) (B : Nat)

namespace Form

def checkAll : Bool :=
  (List.range (S.limit+1)).all fun i ↦ (S.build F use (i+1) B).isSome

theorem cap_scored {t : Transcript (User m)} {k : Nat} (hk : 1 ≤ k)
    (hit : t ∈ S.scored k) : t ∈ S.scored (min k (S.limit+1)) := by
  rw [mem_scored] at hit ⊢
  exact ⟨hit.1,hit.2.1.shorten (le_min hk (Nat.succ_pos _)) (min_le_left _ _),hit.2.2⟩

theorem cap_accepts {t : Transcript (User m)} {k : Nat} {T : Feature.Table m q B W}
    (hit : t ∈ S.records) (ok : F.Accepts use (min k (S.limit+1)) T t) :
    F.Accepts use k T t := by
  obtain ⟨i,goal,roster,safe⟩ := ok
  refine ⟨i,goal,roster,Scan.limits_iff.mpr ?_⟩
  intro r mem
  have lim := (Scan.limit_bound mem).trans (length hit)
  exact (min_le_iff.mp (Scan.limits_iff.mp safe _ mem)).resolve_right
    (fun h ↦ Nat.not_succ_le_self _ (h.trans lim))

theorem checkAll_iff (pos : 0 < B) :
    S.checkAll F use B = true ↔ ∀ k, 1 ≤ k → (S.build F use k B).isSome = true := by
  rw [checkAll,List.all_eq_true]
  constructor
  · intro ok k hk
    obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (show 0 < min k (S.limit+1) from le_min hk (Nat.succ_pos _)))
    change min k (S.limit+1) = i + 1 at eq
    have le := min_le_right k (S.limit+1)
    rw [eq] at le
    have accepted := ok i (List.mem_range.mpr le)
    rw [← eq,S.build_iff F use _ B pos] at accepted
    obtain ⟨T,all⟩ := accepted
    exact (S.build_iff F use _ B pos).mpr ⟨T,fun t hit ↦
      S.cap_accepts F use B ((mem_scored k t).mp hit).1 (all t (S.cap_scored hk hit))⟩
  exact fun ok i _ ↦ ok _ (Nat.succ_pos i)

end Form

theorem Forms.fixed_iff {m q B W : Nat → Nat} (S : ∀ z, Form (User (m z)))
    (F : ∀ z, Feature (m z) (q z) (W z)) (use : ∀ z, Access (m z)) (pos : ∀ z, 0 < B z) :
    Forms.Checked (fun z _ ↦ S z) (q := q) (B := B) (W := W)
      ⟨pos,fun z _ ↦ F z,fun z _ ↦ use z⟩ ↔
      ∀ z, (S z).checkAll (F z) (use z) (B z) = true :=
  forall_congr' fun z ↦ ((S z).checkAll_iff (F z) (use z) (B z) (pos z)).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
