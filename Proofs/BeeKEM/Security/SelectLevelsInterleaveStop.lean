module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveDrop

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links TracePlan
open Lineage (altitude)
open Replay.Mixed (Seed encode)

variable {a b c : Address m q h} {hh : 0 < h} {k l : Nat} {i j : Slot q}
    {t : Transcript (User m)} {C D : Set (Evidence m q h)} {E : Evidence m q h}
    {M : Profile m q} {p : Names.Region m}

theorem sources (run : Replay.RealLog q hh k t) {s : Finset (Address m q h)}
    (want : Links.demand (Evidence.byLog q h l t) a s) :
    ∃ b ∈ s, Links.prior a b := by
  have req : Links.demand (Evidence.byLog q h 0 t) a s := by
    rcases a with _|_|⟨j,u⟩ <;> exact want
  let c : Seed m q h := (fun _ ↦ true,fun _ ↦ ⟨h,Nat.lt_succ_self h⟩)
  have grade : Retention.Graded c := ⟨fun _ _ _ ↦ rfl,fun _ _ _ ↦ Nat.le_succ _⟩
  have marked : (Retention.asProfile c).mark a = true := by
    rcases a with _|_|⟨j,u⟩
    · rfl
    · rfl
    exact decide_eq_true u.isLt
  obtain ⟨b,mem,lt,_⟩ := (test_iff.mp (test_of_mark (grade.valid run) marked)).2 s req
  exact ⟨b,mem,lt⟩

theorem stop_iff (run : Replay.RealLog q hh k t) :
    Links.stop (Evidence.byLog q h l t) a ↔ ¬permit (Evidence.byLog q h l t) a := by
  refine ⟨fun bad ↦ bad.resolve_right ?_,.inl⟩
  rintro ⟨_,want,no⟩
  obtain ⟨b,mem,lt⟩ := sources run want
  exact no b mem lt

def Regular (E : Evidence m q h) :=
  (∀ a b, edge false E a b → edge true E a b) ∧
  (∀ a b, edge false E a b → altitude b < altitude a) ∧
  (∀ a, Links.stop E a → ¬permit E a)

theorem regular (run : Replay.RealLog q hh k t) : Regular (Evidence.byLog q h l t) :=
  ⟨fun _ _ ↦ Evidence.byLog_unique,fun _ _ ↦ drops run,fun _ ↦ (stop_iff run).mp⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave
