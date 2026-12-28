module

public import Proofs.BeeKEMVariants.D1.Controller.Gate

/-! Three concrete interventions, for a hidden member key, a fully masked
internal key, and a single externally supplied temporary public key and box. -/

@[expose] public section

namespace BeeKEMVariants.Dynamic.Controller
open Replay

variable {B : ℕ} {P S W A : Type} (π : Primitive P S W) (L : Program B P S W A)
  (d : Lane B P S W) (b : Fin B) (x : Coins B (Material P S W))
  (s : Rule)

def links (r : Bool) := (tree π L).edge r b d

theorem emit_start :
    emit π (L.role b) (links π L d b) b (start d b s x) =
      packet π (L.role b) (links π L d b) (fun i ↦ (d i).1.pair.1) (x b) s := by
  unfold emit
  rw [newest]
  apply packet_eq π rfl
  intro r a valid
  have lt : a < b := valid.elim (fun h ↦ (ordered π L).1 _ _ _ _ h)
    (fun h ↦ (ordered π L).2 _ _ _ _ h)
  rw [keep b d s x lt]

theorem same_output {y : Coins B (Material P S W)} {t : Rule}
    (future : ∀ i > b, x i = y i) (pk : (x b).pair.1 = (y b).pair.1)
    (word : L.role b = .session → (x b).word = (y b).word)
    (live : L.role b = .member → (x b).pair.2 = (y b).pair.2)
    (out : packet π (L.role b) (links π L d b) (fun i ↦ (d i).1.pair.1) (x b) s =
      packet π (L.role b) (links π L d b) (fun i ↦ (d i).1.pair.1) (y b) t) :
    Invisible π L b (start d b s x) (start d b t y) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    rcases lt_or_gt_of_ne hi with h | h
    · rw [keep b d s x h,keep b d t y h]
    rw [reset b d s x h,reset b d t y h,future i h]
  · simpa only [newest] using pk
  · simp only [newest]
    exact word
  · unfold PacketEqual
    rw [kept π L b s x]
    exact (emit_start π L d b x s).trans (out.trans (emit_start π L d b y t).symm)
  simp only [newest]
  exact live

theorem irrelevant (r : Bool) (skip : (tree π L).edge r b d = .skip) :
    (visible π L).atSlot b (start d b (low r) x) (start d b (high r) x) :=
  same_output π L d b x _ (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    (packet_skip π (edge := links π L d b) skip)

theorem anchor (key : S) (role : L.role b = .parent) :
    (visible π L).atSlot b (start d b 2 x)
      (start d b 2 (Function.update x b (changeKey (x b) key))) := by
  apply same_output
  · intro i hi
    exact (Function.update_of_ne hi.ne' _ _).symm
  · simp [changeKey]
  · simp [role]
  · simp [role]
  rw [Function.update_self]
  exact packet_full π key

theorem fill_member (key : S) (role : L.role b = .member) :
    (hidden π L).rel b (plain x) (plain (Function.update x b (changeKey (x b) key))) := by
  refine Mask.mk ?_ ?_ ?_ ?_
  · intro i hi
    simp [plain,hi]
  · simp [plain,changeKey]
  · simp [role]
  unfold PacketEqual
  dsimp only
  unfold emit
  refine packet_eq π ?_ ?_
  · simp [plain,changeKey]
  intro i a valid
  simp [Program.edge,pointer,role] at valid

theorem replace_at (r : Bool) (stage : s = low r ∨ s = high r)
    (z : P × W)
    (used : ∀ a, (tree π L).edge r b d = .leaf a ∨ (tree π L).edge r b d = .fork a →
      cipher π (L.role b) r (d a).1.pair.1 (x b) s = z) :
    (visible π L).atSlot b (start d b s x)
      (start d b (low r) (Function.update x b (replaceBox (x b) r z))) := by
  apply same_output
  · intro i hi
    exact (Function.update_of_ne hi.ne' _ _).symm
  · simp [replaceBox]
  · simp [replaceBox]
  · simp [replaceBox]
  rw [Function.update_self]
  exact packet_patch π stage used

end BeeKEMVariants.Dynamic.Controller
