module

public import Proofs.BeeKEM.Security.LiveAuthorSum

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge MeasureTheory

variable {U Ω R T : Type} {P : Suite} {n i q k : Nat} {u v : U}

def Directs (u : U) : Request U → Prop
  | .challenge v _ => v = u
  | _ => True

def Directed (u : U) : Strategy U R → Prop
  | .stop _ => True
  | .ask r next => Directs u r ∧ ∀ y, Directed u (next y)

def Sole (u : U) (A : Game.Player U R) : Prop := ∀ hello, Directed u (A hello)

namespace Public.Program

def Asks (u : U) : Program U P n T → Prop
  | .stop _ => True
  | .ask p _ go => p.author = u ∧ ∀ y, Asks u (go y)
  | .reveal _ go => ∀ y, Asks u (go y)

theorem Asks.locate_author {p : Root U P} {tree : Program U P n T}
    (ok : tree.Asks u) {out : ∀ p : Root U P, p.op - 1 ≠ i → Bits n}
    {t : Nat → Bits n} (hit : tree.locate i out t = some p) : p.author = u := by
  induction tree with
  | stop => contradiction
  | reveal r _ ih =>
    rw [locate] at hit
    split at hit
    · contradiction
    · exact ih _ (ok _) hit
  | ask r _ _ ih =>
    rw [locate] at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      exact ok.1
    · exact ih _ (ok.2 _) hit

theorem reading_asks (r : Request U) (j : Nat) (a : Frame U P)
    (go : Controller.Reply n (Reply U P) → Program U P n T)
    (now : ∀ x c p, r = .challenge x c → a.reply = .inr (some p) → p.author = u)
    (later : ∀ y, (go y).Asks u) : (reading r j a go).Asks u := by
  unfold reading
  split
  · exact later _
  · exact later _
  · rename_i p eq
    cases r with
    | challenge x c => exact ⟨now x c p rfl eq, fun _ ↦ later _⟩
    | _ => exact fun _ ↦ later _

end Public.Program

variable [DecidableEq U]
    {A : Game.Player U (Controller.Reply n (Reply U P))}

theorem Public.Inputs.script_asks (I : Public.Inputs U P) (k : Nat) (s : Public.State U P)
    (j : Nat) (save : Transcript U → T) {a : Strategy U (Controller.Reply n (Reply U P))}
    (ok : Directed u a) : (I.script k s j save a).Asks u := by
  induction a generalizing s j save with
  | stop => trivial
  | ask r _ ih =>
    rw [script]
    apply Program.reading_asks
    · rintro x c p rfl eq
      exact (address (s := s) (u := x) (c := c) (Sum.inr.inj eq)).1.trans ok.1
    · exact fun y ↦ ih y _ _ _ (ok.2 y)

theorem Public.Inputs.tree_asks (I : Public.Inputs U P) (k : Nat) (ok : Sole u A) :
    (I.tree A k).Asks u := I.script_asks k (none, ∅) 0 id (ok _)

namespace Data

variable (D : Data U Ω P n) (k : Nat)

theorem sole_author (ok : Sole u A) {x : Ω} {t : Nat → Bits n}
    (hit : D.targetAuthor A k i x t = some v) : v = u := by
  obtain ⟨_, hp, owner, _⟩ := D.targetAuthor_spec A k hit
  exact owner.symm.trans (((D.publicInputs x).tree_asks k ok).locate_author hp)

theorem authorEvent_other (ok : Sole u A) (ne : v ≠ u) (i : Nat) (b : Bool) :
    D.authorEvent A k i v b = ∅ :=
  D.authorEvent_empty A k (fun _ _ hit ↦ ne (D.sole_author k ok hit)) b

theorem authorEvent_sole (ok : Sole u A) (i : Nat) (b : Bool) :
    Position.event (D.controller.tree A k) (Game.Accept k true) i b = D.authorEvent A k i u b := by
  ext x
  refine ⟨fun yes ↦ ?_, fun yes ↦ yes.2⟩
  obtain ⟨_, h, _⟩ := D.authorEvent_unique A k yes
  exact (D.sole_author k ok h.1) ▸ h

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem ki_sole (ok : Sole u A) (queries : Game.QueryBound A q) :
    D.controller.source.game.ki (law μ (uniform n)) A k =
      |∑ i : Fin q, ((law μ (uniform n)).real (D.authorEvent A k i.val u true) -
        (law μ (uniform n)).real (D.authorEvent A k i.val u false))| := by
  rw [D.numbered.ki_sum k μ queries, ← Fin.sum_univ_eq_sum_range]
  simp only [D.authorEvent_sole k ok]

theorem ki_le_sole (ok : Sole u A) (queries : Game.QueryBound A q) :
    D.controller.source.game.ki (law μ (uniform n)) A k ≤
      ∑ i : Fin q, |(law μ (uniform n)).real (D.authorEvent A k i.val u true) -
        (law μ (uniform n)).real (D.authorEvent A k i.val u false)| := by
  rw [D.ki_sole k μ ok queries]
  exact Finset.abs_sum_le_sum_abs _ _

end Data
end Proofs.BeeKEM.Security.Live
