module

public import Proofs.BeeKEM.Security.CommonPackSyntaxWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

open IdealSecret

variable {U R X : Type}

def Branch.Control (X R : Type) : Branch U → Type
  | .stop _ => Unit
  | .ask _ d bs => (X → R → Fin d × X) × (∀ i, (bs i).Control X R)

def Form.Control (S : Form U) (X R : Type) :=
  (X → R → Fin S.size × X) × (∀ i, (S.start i).Control X R)

variable (filterReply : Request U → R → R)

def Branch.play : (b : Branch U) → b.Control X R → X → Strategy U R
  | .stop z, _, _ => .stop z
  | .ask r _ bs, h, x => .ask r fun y ↦
      let z := h.1 x (filterReply r y)
      (bs z.1).play (h.2 z.1) z.2

def Form.play (S : Form U) (h : S.Control X R) (x : X) : Game.Player U R :=
  fun hello ↦
    let z := h.1 x hello
    (S.start z.1).play filterReply (h.2 z.1) z.2

theorem Branch.allows_play (b : Branch U) (h : b.Control X R) (x : X) :
    b.Allows (b.play filterReply h x) := by
  induction b generalizing x with
  | stop => rfl
  | ask r d bs ih =>
    refine ⟨rfl,fun y ↦ ?_⟩
    let z := h.1 x (filterReply r y)
    exact ⟨z.1,ih z.1 _ z.2⟩

theorem Form.allows_play (S : Form U) (h : S.Control X R) (x : X) :
    S.Allows (S.play filterReply h x) :=
  fun y ↦ ⟨(h.1 x y).1,Branch.allows_play _ _ _ _⟩

variable {P : Suite} {m n : Nat}

abbrev Input (P : Suite) (m n : Nat) := Response (User m) P n

def trim (use : Access m) : Request (User m) → Input P m n → Input P m n
  | .challenge u c, .inr (some z) =>
    if use u c then .inr (some z) else .inr (some fun _ ↦ false)
  | _, a => a

variable (use : Access m)

theorem Branch.reads_play (b : Branch (User m)) (h : b.Control X (Input P m n)) (x : X) :
    Public.ReadsOnly (fun a c ↦ use a c = true) (b.play (trim use) h x) := by
  induction b generalizing x with
  | stop => trivial
  | ask r d bs ih =>
    rw [play,Public.ReadsOnly]
    refine ⟨?_,fun y ↦ ih _ _ _⟩
    rintro a c rfl skip z w
    have eq : trim (P := P) use (.challenge a c) (.inr (some z)) =
        trim (P := P) use (.challenge a c) (.inr (some w)) := by
      rw [trim,trim,ite_eq_right skip,ite_eq_right skip]
    exact congrArg (fun y ↦ (bs (h.1 x y).1).play (trim use)
      (h.2 (h.1 x y).1) (h.1 x y).2) eq

theorem Form.reads_play (S : Form (User m)) (h : S.Control X (Input P m n)) (x : X) :
    Public.Reads (fun a c ↦ use a c = true) (S.play (trim use) h x) :=
  fun _ ↦ Branch.reads_play _ _ _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
