module

public import Proofs.BeeKEM.Security.SelectLevelsChances

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Links

variable {E : Evidence m q h} {M : Profile m q} {C : Criterion m q h}
    {a b : Address m q h} {i : Slot q} {s : Finset (Address m q h)}

def rank : Address m q h → Nat
  | .inr (.inr (j,_)) => j.val+1
  | _ => 0

def permit (E : Evidence m q h) : Address m q h → Prop
  | .inl x => E.initial x = true
  | .inr (.inl _) => True
  | .inr (.inr (j,_)) => E.row j = true

def localTest (M : Profile m q) : Address m q h → Evidence m q h → Prop
  | .inl x => fun E ↦ E.initial x = true
  | .inr (.inl _) => fun _ ↦ True
  | .inr (.inr (j,l)) => fun E ↦ E.Allows j M (l.val+1)

def demand (E : Evidence m q h) : Address m q h → Finset (Address m q h) → Prop
  | .inr (.inr (j,l)),s => ∃ d < l.val, ∃ ps, (E.inputs j)[d]? = some ps ∧ s ∈ ps
  | _,_ => False

def prior (a b : Address m q h) := rank b < rank a

theorem prior_iff {l : Fin h} : prior (focus i l) b ↔ old i b := by
  rcases b with x|yl|⟨j,d⟩ <;> simp [prior,rank,focus,old]

theorem test_iff :
    localTest M a E ↔ permit E a ∧
      ∀ s, demand E a s → ∃ b ∈ s, prior a b ∧ M.mark b = true := by
  rcases a with x|yl|⟨j,l⟩
  · simp [localTest,permit,demand]
  · simp [localTest,permit,demand]
  change E.Allows j M (l.val+1) ↔ permit E (focus j l) ∧ _
  constructor
  · intro ok
    refine ⟨ok.1 (Nat.succ_pos _),?_⟩
    rintro s ⟨d,lt,ps,get,mem⟩
    obtain ⟨b,hb,early,mark⟩ := ok.2 _ _ get (Nat.succ_lt_succ lt) _ mem
    exact ⟨b,hb,prior_iff.mpr early,mark⟩
  rintro ⟨yes,ok⟩
  refine ⟨fun _ ↦ yes,?_⟩
  intro d ps get lt s mem
  obtain ⟨b,hb,early,mark⟩ := ok s ⟨d,Nat.lt_of_succ_lt_succ lt,ps,get,mem⟩
  exact ⟨b,hb,prior_iff.mp early,mark⟩

theorem greedy_mark :
    C.greedy.mark a = true ↔ C.accepts (localTest C.greedy a) := by
  rcases a with x|yl|⟨j,l⟩
  · change C.greedy.initial x = true ↔ _
    rw [show C.greedy.initial = C.start from (C.invariant le_rfl).init,C.start_iff]
    rfl
  · exact iff_of_true rfl (C.yes _ fun _ ↦ trivial)
  · change decide (l.val < C.greedy.keep j) = true ↔ _
    rw [decide_eq_true_eq]
    exact C.greedy_iff (j := j) l.isLt

def root (hh : 0 < h) (i : Slot q) : Address m q h := focus i ⟨h-1,by omega⟩

theorem root_mark (hh : 0 < h) :
    M.mark (root (m := m) hh i) = true ↔ h ≤ M.keep i := by
  simp only [root,focus,Profile.mark,decide_eq_true_eq]
  omega

def stop (E : Evidence m q h) (a : Address m q h) : Prop :=
  ¬ permit E a ∨ ∃ s, demand E a s ∧ ∀ b ∈ s, ¬ prior a b

def edge (strict : Bool) (E : Evidence m q h) (a b : Address m q h) : Prop :=
  prior a b ∧ ∃ s, demand E a s ∧ b ∈ s ∧ (strict = true → ∀ c ∈ s, prior a c → c = b)

theorem stop_blocks (bad : stop E a) : ¬ localTest M a E := by
  intro valid
  obtain ⟨yes,ok⟩ := test_iff.mp valid
  obtain ⟨s,mem,no⟩ := bad.resolve_left (not_not.mpr yes)
  obtain ⟨b,inside,early,_⟩ := ok s mem
  exact no b inside early

theorem forced (link : edge true E a b) (ok : localTest M a E) : M.mark b = true := by
  obtain ⟨_,s,mem,_,only⟩ := link
  obtain ⟨c,inside,earlier,mark⟩ := (test_iff.mp ok).2 s mem
  rwa [only rfl c inside earlier] at mark

theorem fail_step (bad : ¬ localTest M a E) :
    stop E a ∨ ∃ b, edge false E a b ∧ M.mark b ≠ true := by
  by_cases no : stop E a
  · exact .inl no
  right
  unfold stop at no
  push Not at no
  rw [test_iff] at bad
  have miss := (not_and.mp bad) no.1
  push Not at miss
  obtain ⟨s,mem,absent⟩ := miss
  obtain ⟨b,inside,early⟩ := no.2 s mem
  exact ⟨b,⟨early,s,mem,inside,by simp⟩,by simpa using absent b inside early⟩

end Links

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
