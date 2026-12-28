module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Influence

open Live Live.Wide Live.Wide.Select Levels
open Census (Board Voters Line Prompt Asks)
open Batch.Path (diff)

variable {U : Type} [DecidableEq U] {P : Suite} {n r : Nat}

private theorem follows_insert (B : Board U P n) (fill : P.SK) (J : Finset Nat)
    (x : Nat) (b g : Bool) (s : Public.State U P) (j d : Nat)
    (a : Strategy U (Prompt U P n)) (l : Line U) (h : ∀ i, Asks i l → d+i ≠ x) :
    Paths.Follows (Redact.adapt fill (Polar.mask U B.window (insert x J)) d a)
      (B.script b s j l) g ↔
    Paths.Follows (Redact.adapt fill (Polar.mask U B.window J) d a)
      (B.script b s j l) g := by
  induction l generalizing s j d a with
  | nil => cases a <;> rfl
  | cons req l ih =>
    have tail (i : Nat) (ask : Asks i l) : d+1+i ≠ x := by
      obtain ⟨pre,post,u,rfl,rfl⟩ := ask
      have prior := h (pre.length+1) ⟨req::pre,post,u,rfl,rfl⟩
      omega
    have same (y : Prompt U P n) :
        Redact.deliver fill (Polar.mask U B.window (insert x J)) d req y =
        Redact.deliver fill (Polar.mask U B.window J) d req y := by
      cases req with
      | compromise u =>
        have ne : d ≠ x := h 0 ⟨[],l,u,rfl,rfl⟩
        rcases y with (_|_|_|_|_|⟨v⟩) | _ <;>
          simp [Redact.deliver,Polar.mask,ne]
      | _ => rfl
    cases a with
    | stop => rfl
    | ask v next =>
      simp only [Board.script,Redact.adapt,Paths.Follows]
      apply and_congr_right
      rintro rfl
      rw [same]
      exact ih _ _ _ _ tail

theorem only_asks (B : Census.Board U P n) (A : Census.Voters U P n r) (fill : P.SK)
    (l : Census.Line U) (R : Finset Nat) {x : Nat} (mem : x ∈ support (margin B A fill l) R) :
    Census.Asks x l := by
  classical
  obtain ⟨J,_,changed⟩ := (Finset.mem_filter.mp mem).2
  by_contra absent
  apply changed
  refine congrArg diff (funext fun b ↦ ?_)
  have same : B.votes (chosen fill B.window A (insert x J)) b l =
      B.votes (chosen fill B.window A J) b l := by
    unfold Board.votes Paths.count
    refine congrArg Finset.card (Finset.filter_congr fun a _ ↦ ?_)
    apply follows_insert B fill J x b true (none,∅) 0 0 (A a) l
    intro i ask eq
    rw [Nat.zero_add] at eq
    exact absent (eq ▸ ask)
  rw [Board.freq,Board.freq,same]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Influence
