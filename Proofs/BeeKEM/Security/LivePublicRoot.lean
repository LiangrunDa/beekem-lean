module

public import Proofs.BeeKEM.Security.LivePublicMask

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U Ω : Type} {P : Suite} {n : Nat} {T : Type}

namespace Public.Program

def All (ok : Root U P → Prop) : Program U P n T → Prop
  | .stop _ => True
  | .ask p _ go | .reveal p go => ok p ∧ ∀ z, All ok (go z)

def locate (i : Nat) (out : ∀ p : Root U P, p.op - 1 ≠ i → Bits n)
    (t : Nat → Bits n) : Program U P n T → Option (Root U P)
  | .stop _ => none
  | .reveal p go =>
    if h : p.op - 1 = i then none else locate i out t (go (out p h))
  | .ask p _ go =>
    if h : p.op - 1 = i then some p
    else locate i out t (go (if p.op - 1 < i then t (p.op - 1) else out p h))

variable (tree : Program U P n T)

theorem locate_value (i : Nat) (out : Root U P → Bits n) (t : Nat → Bits n) :
    (tree.fill out).value i t = (tree.locate i (fun p _ ↦ out p) t).map out := by
  induction tree with
  | stop => rfl
  | reveal p _ ih | ask p _ _ ih =>
    simp only [ReadTree.value, fill, ReadTree.probe, locate]
    by_cases eq : p.op - 1 = i
    · simp [eq]
    · rw [ite_eq_right eq, dite_eq_right eq]
      exact ih _

theorem locate_spec {i : Nat} {out : ∀ p : Root U P, p.op - 1 ≠ i → Bits n}
    {t : Nat → Bits n} {p : Root U P} {ok : Root U P → Prop}
    (valid : tree.All ok) (hit : tree.locate i out t = some p) :
    p.op - 1 = i ∧ ok p := by
  induction tree with
  | stop => contradiction
  | reveal r _ ih =>
    rw [locate] at hit
    split at hit
    · contradiction
    · exact ih _ (valid.2 _) hit
  | ask r _ _ ih =>
    rw [locate] at hit
    split at hit
    · rename_i eq
      obtain rfl := Option.some.inj hit
      exact ⟨eq, valid.1⟩
    · exact ih _ (valid.2 _) hit

theorem reading_all (r : Request U) (j : Nat) (a : Frame U P)
    (go : Controller.Reply n (Reply U P) → Program U P n T)
    {ok : Root U P → Prop} (now : ∀ p, a.reply = .inr (some p) → ok p)
    (later : ∀ z, (go z).All ok) : (reading r j a go).All ok := by
  unfold reading
  split
  · exact later _
  · exact later _
  · rename_i p eq
    cases r <;> exact ⟨now p eq, fun _ ↦ later _⟩

end Public.Program

namespace Data

variable [DecidableEq U] (D : Data U Ω P n) (ω : Ω)

def Hit (p : Public.Root U P) : Prop :=
  ∃ (s : Controller.State U (State U Ω P)) (c : Nat),
    Relation.ReflTransGen D.controller.Step (⟨ω, none⟩, ∅) s ∧ s.1.seed = ω ∧
    0 < p.op ∧ s.1.index p.author c = some p.op ∧ p.op ∈ (D.sample s.1).seen ∧
    (D.sample s.1).ops p.op = .update p.author (D.tape ω p.author p.op) ∧
    p.tree = (D.sample s.1).net.materialize ((D.sample s.1).net.dag.past p.op) ∧
    D.controller.read s p.author c = some (D.rootOutput ω p)

variable (s : Controller.State U (State U Ω P)) (k : Nat)

theorem hit (reach : Relation.ReflTransGen D.controller.Step (⟨ω, none⟩, ∅) s)
    {u : U} {c : Nat} {p : Public.Root U P} (pr : Public.read (project s) u c = some p) :
    D.Hit ω p := by
  have progress := later_progress reach
  have seed : s.1.seed = ω := progress.seed
  have src := progress.sourced (D.empty_sourced ω)
  have got : D.controller.read s u c = some (D.rootOutput ω p) := by
    rw [← D.read_project s src, pr, seed, Option.map_some]
  obtain ⟨r, hr, owner, op, seen, tree, _⟩ := D.root_hit s src got
  obtain rfl : p = r := Option.some.inj (pr.symm.trans hr)
  obtain ⟨_, i, τ, idx, _, up, _⟩ := Controller.read_iff.mp got
  have eq : p.op = i := by simpa [Controller.fetch, idx] using op
  subst i
  have tape := src.action p.op seen
  change (D.sample s.1).ops p.op = .update u τ at up
  rw [up, seed] at tape
  change τ = D.tape ω u p.op at tape
  subst u
  exact ⟨s, c, reach, seed, (D.present s.1 p.op seen).1, idx, seen, by rw [up, tape], tree, got⟩

theorem frame_hit (reach : Relation.ReflTransGen D.controller.Step (⟨ω, none⟩, ∅) s)
    (r : Request U) (p : Public.Root U P)
    (hr : ((D.publicInputs ω).plain k (project s) r).reply = .inr (some p)) :
    D.Hit ω p := by
  cases r with
  | challenge u c | reveal u c =>
    exact D.hit ω s reach (u := u) (c := c) (Sum.inr.inj hr)
  | _ => contradiction

theorem plain_step (r : Request U) : D.controller.Step s (D.controller.plain k ω s r).state := by
  refine ⟨k, (ω, fun _ _ ↦ false), 0, r, true, ?_⟩
  cases r <;> rfl

theorem script_hits (reach : Relation.ReflTransGen D.controller.Step (⟨ω, none⟩, ∅) s)
    (j : Nat) (save : Transcript U → T) (a : Strategy U (Controller.Reply n (Reply U P))) :
    ((D.publicInputs ω).script k (project s) j save a).All (D.Hit ω) := by
  induction a generalizing s j save with
  | stop => trivial
  | ask r next ih =>
    have progress := later_progress reach
    have seed : s.1.seed = ω := progress.seed
    have src := progress.sourced (D.empty_sourced ω)
    have eq := D.plain_state s k r src
    rw [seed] at eq
    rw [Public.Inputs.script]
    apply Public.Program.reading_all _ _ _ _ (D.frame_hit ω s k reach r)
    intro z
    rw [eq]
    exact ih z _ (reach.tail (D.plain_step ω s k r)) _ _

variable (A : Game.Player U (Controller.Reply n (Reply U P))) (i : Nat) (t : Nat → Bits n)

theorem tree_hits : ((D.publicInputs ω).tree A k).All (D.Hit ω) :=
  D.script_hits ω (⟨ω, none⟩, ∅) k .refl 0 id (A (.inl (.ready (D.initial ω))))

def targetRoot : Option (Public.Root U P) :=
  ((D.publicInputs ω).tree A k).locate i (fun p _ ↦ D.rootOutput ω p) t

theorem target_value :
    (D.controller.tree A k ω).value i t = (D.targetRoot ω k A i t).map (D.rootOutput ω) := by
  rw [← D.public_value ω k A i t, Public.Program.locate_value]
  rfl

theorem target_spec {p : Public.Root U P} (h : D.targetRoot ω k A i t = some p) :
    p.op = i + 1 ∧ D.Hit ω p ∧
      (D.controller.tree A k ω).value i t = some (D.rootOutput ω p) := by
  obtain ⟨eq, hit⟩ := Public.Program.locate_spec _ (D.tree_hits ω k A) h
  have pos : 0 < p.op := by
    obtain ⟨_, _, _, _, hpos, _⟩ := hit
    exact hpos
  exact ⟨by omega, hit, by rw [D.target_value, h, Option.map_some]⟩

theorem value_hit {z : Bits n} (h : (D.controller.tree A k ω).value i t = some z) :
    ∃ p, D.targetRoot ω k A i t = some p ∧ p.op = i + 1 ∧ D.Hit ω p ∧ D.rootOutput ω p = z := by
  rw [D.target_value] at h
  obtain ⟨p, hp, eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨op, hit, _⟩ := D.target_spec ω k A i t hp
  exact ⟨p, hp, op, hit, eq⟩

end Data
end Proofs.BeeKEM.Security.Live
