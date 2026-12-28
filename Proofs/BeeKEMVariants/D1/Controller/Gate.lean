module

public import Proofs.BeeKEMVariants.D1.Controller.Closure

/-! The selector stops before generating the target session. The final
joint score, including the no-exposure indicator, is checked after the
adaptive run. Only this final indicator can be dropped in honest worlds. -/

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Controller
open Replay

variable {B : ℕ} {P S W A : Type} (π : Primitive P S W) (L : Program B P S W A)

structure Goal (B : ℕ) (A : Type) where
  slot : Fin B
  live : A → Bool
  win : A → Bool

variable (G : Goal B A)

def clean (d : Lane B P S W) (n : ℕ) : Prop :=
  Disjoint (deps (tree π L) d G.slot) (prefixAt π L d n).exposed

instance (d : Lane B P S W) (n : ℕ) : Decidable (clean π L G d n) := by
  unfold clean
  infer_instance

def choose : Select B (Material P S W) := fun d ↦
  if G.live (prefixAt π L d G.slot.val).value ∧ clean π L G d G.slot.val
  then some G.slot else none

def win (d : Lane B P S W) : Prop :=
  G.win (prefixAt π L d B).value ∧ clean π L G d B

instance (d : Lane B P S W) : Decidable (win π L G d) := by
  unfold win
  infer_instance

def score : Score B (Material P S W) := fun _ d ↦ if win π L G d then 1 else 0

theorem bounded : Bounded (score π L G) := by
  intro _ d
  unfold score
  split <;> simp

variable {π L G} {d e : Lane B P S W} {b q : Fin B} {n : ℕ}

theorem clean.not_seen (yes : clean π L G d n) (u : Uses (tree π L) d q G.slot) :
    q ∉ (prefixAt π L d n).exposed :=
  Finset.disjoint_left.mp yes ((deps_iff (ordered π L)).mpr u)

theorem clean.smaller {m : ℕ} (yes : clean π L G d n) (le : m ≤ n) :
    clean π L G d m := Disjoint.mono_right (exposed_subset π L le) yes

theorem clean_transfer (agree : Agree (tree π L) d e G.slot)
    (eq : prefixAt π L d n = prefixAt π L e n) :
    clean π L G d n ↔ clean π L G e n := by
  unfold clean
  rw [deps_agree (ordered π L) agree,eq]

theorem Mask.safe (p : Mask π L q d e) (u : Uses (tree π L) d q G.slot)
    (yes : clean π L G d n) : prefixAt π L d n = prefixAt π L e n :=
  p.read fun h ↦ (yes.not_seen u h).elim

theorem Mask.path (p : Mask π L q d e) (u : Uses (tree π L) d q G.slot)
    (yes : clean π L G d G.slot.val) : Agree (tree π L) d e G.slot :=
  tree_agree π L (fun _ h ↦ p.safe u (yes.smaller h)) le_rfl

theorem Mask.win (p : Mask π L q d e) (u : Uses (tree π L) d q G.slot)
    (hit : win π L G d) : win π L G e := by
  have same := p.safe u hit.2
  have h := p.path u (hit.2.smaller G.slot.isLt.le)
  exact ⟨same ▸ hit.1,(clean_transfer h same).mp hit.2⟩

theorem chosen :
    choose π L G d = some b ↔ b = G.slot ∧
    G.live (prefixAt π L d G.slot.val).value ∧ clean π L G d G.slot.val := by
  unfold choose
  split
  · rename_i ok
    rw [Option.some.injEq, and_iff_left ok, eq_comm]
  rename_i no
  simp only [no,and_false,reduceCtorEq]

variable (π L G)

theorem protected_slot :
    Protected (tree π L) (hidden π L) (choose π L G) (score π L G) := by
  intro q d e b change u hit
  change Mask π L q d e at change
  obtain ⟨rfl,live,yes⟩ := chosen.mp hit
  have h := change.path u yes
  have eq := change.safe u yes
  refine ⟨chosen.mpr ⟨rfl,eq ▸ live,(clean_transfer h eq).mp yes⟩,h,?_⟩
  have iff : win π L G d ↔ win π L G e :=
    ⟨change.win u,change.rev.win (u.move (ordered π L) h)⟩
  simp only [score,iff]

theorem public_slot :
    Public (visible π L) (choose π L G) (score π L G) where
  path := by
    intro q d e v
    change Invisible π L q d e at v
    have agree := tree_agree π L (fun n _ ↦ v.full n) (le_refl G.slot.val)
    have iff := clean_transfer (G := G) agree (v.full G.slot.val)
    simp only [choose,v.full,iff]
  score := by
    intro q d e j v _ _
    change Invisible π L q d e at v
    have agree := tree_agree π L (fun n _ ↦ v.full n) (le_refl G.slot.val)
    have iff := clean_transfer (G := G) agree (v.full B)
    simp only [score,win,v.full,iff]

end BeeKEMVariants.Dynamic.Controller
end
