module

public import Proofs.BeeKEM.Security.PhaseWindowHit
public import Proofs.BeeKEM.Security.PhaseForgetScan
public import Proofs.BeeKEM.Security.CommonMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

def clip {U : Type} (lo hi : Nat) (t : Transcript U) : Transcript U :=
  { t with log := window lo hi t.log }

theorem clip_accept {U : Type} (lo hi : Nat) {k : Nat} {b : Bool} {t : Transcript U}
    (ok : Game.Accept k b t) : Game.Accept k b (clip lo hi t) :=
  ⟨window_safe lo hi ok.1,ok.2⟩

open Wide Wide.Select
variable {m q k L M lo hi : Nat} {t : Transcript (User m)} {R : Mask m q}
  {use : Common.Access m}

def target (lo hi : Nat) (use : Common.Access m) (qs : List (Query (User m)))
    (i : Wide.Slot q) : Prop :=
  (∃ a c, use a c = true ∧ InWindow lo hi qs a c (i.val+1)) ∧ IsUpdate qs (i.val+1)

theorem target_iff (lo hi : Nat) (use : Common.Access m) (qs : List (Query (User m)))
    (i : Wide.Slot q) :
    target lo hi use qs i ↔ Common.Targets use (window lo hi qs) i := by
  simp only [target,Common.Targets,window_hit,window_update]

theorem target.original {qs : List (Query (User m))} {i : Wide.Slot q}
    (hit : target lo hi use qs i) : Common.Targets use qs i := by
  obtain ⟨⟨a,c,read,within⟩,op⟩ := hit
  exact ⟨⟨a,c,read,within.mem⟩,op⟩

theorem target.mono {qs : List (Query (User m))} {i : Wide.Slot q} {lo' hi' : Nat}
    (hit : target lo hi use qs i) (left : lo' ≤ lo) (right : hi ≤ hi') :
    target lo' hi' use qs i := by
  obtain ⟨⟨a,c,read,within⟩,op⟩ := hit
  exact ⟨⟨a,c,read,within.mono left right⟩,op⟩

def cover (lo hi : Nat) (use : Common.Access m) (k : Nat)
    (t : Transcript (User m)) (R : Mask m q) : Prop :=
  (∀ i, target lo hi use t.log i → R.row i = true) ∧
    R.Rostered t.dag t.log ∧ R.OutsideWallet t.log k

theorem rostered_iff {qs ys : List (Query (User m))}
    (log : List.Forall₂ Weakens qs ys) (R : Mask m q) (g : DAG) :
    R.Rostered g qs ↔ R.Rostered g ys := by
  rw [← Scan.rostered_iff,← Scan.rostered_iff,rostered log]

theorem outsideWallet_iff {qs ys : List (Query (User m))}
    (log : List.Forall₂ Weakens qs ys) (R : Mask m q) (k : Nat) :
    R.OutsideWallet qs k ↔ R.OutsideWallet ys k := by
  rw [← Scan.outsideWallet_iff,← Scan.outsideWallet_iff,outsideWallet log]

theorem cover_iff :
    cover lo hi use k t R ↔ Common.ValidMask use k (clip lo hi t) R := by
  simp only [cover,Common.ValidMask,clip,target_iff,rostered_iff (window_weakens lo hi t.log),
    outsideWallet_iff (window_weakens lo hi t.log)]

theorem cover.mono {lo' hi' : Nat} (ok : cover lo hi use k t R)
    (left : lo ≤ lo') (right : hi' ≤ hi) : cover lo' hi' use k t R :=
  ⟨fun i hit ↦ ok.1 i (hit.mono left right),ok.2⟩

theorem cover.of_valid (lo hi : Nat) (ok : Common.ValidMask use k t R) :
    cover lo hi use k t R := ⟨fun i hit ↦ ok.1 i hit.original,ok.2⟩

theorem fits_iff :
    Common.fits use k (clip lo hi t) R = true ↔ cover lo hi use k t R :=
  (Common.fits_iff ..).trans cover_iff.symm

theorem chosen_iff (C : Common.Menu m q L) :
    C.chosen k use (clip lo hi t) = true ↔ ∃ r, cover lo hi use k t (C.mask r) := by
  rw [C.chosen_iff]
  exact exists_congr fun _ ↦ cover_iff.symm

theorem design_iff (C : Common.Menu m q L) :
    (C.design k use).ok (clip lo hi t) = true ↔ ∃ r, cover lo hi use k t (C.mask r) :=
  chosen_iff C

def project (lo hi : Nat) (J : Common.Design m q k L M) : Common.Design m q k L M where
  ok t := J.ok (clip lo hi t)
  choose t := J.choose (clip lo hi t)
  mask := J.mask
  count _ yes ok := J.count _ (clip_accept lo hi yes) ok

theorem project_cell (lo hi : Nat) (J : Common.Design m q k L M) (r : Fin L)
    (t : Transcript (User m)) :
    (Common.cell (project lo hi J) r).Accept t ↔
      Game.Accept k true t ∧ (Common.cell J r).Accept (clip lo hi t) := by
  rw [Common.cell_iff,Common.cell_iff]
  exact ⟨fun ⟨⟨yes,ok⟩,take⟩ ↦ ⟨yes,⟨clip_accept lo hi yes,ok⟩,take⟩,
    fun ⟨yes,⟨_,ok⟩,take⟩ ↦ ⟨⟨yes,ok⟩,take⟩⟩

end Proofs.BeeKEM.Security.Live.Phase
