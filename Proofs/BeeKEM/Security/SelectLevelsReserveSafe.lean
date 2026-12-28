module

public import Proofs.BeeKEM.Security.SelectLevelsReserveMore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

variable {a b : List (Query (User m))} {g : DAG} {c e o : Nat}
    {x : User m} {α : Type} [Policy (User m) α] {d : α}

theorem More.permit (ok : More d g a b) (yes : Permitted g b c x o) :
    Permitted g a c x o := by
  have chain {f : Fin 1 → Nat} (t : UpdateChain g b x f) : UpdateChain g a x f :=
    ⟨fun j ↦ (ok.update x _).mpr (t.present j),t.ordered⟩
  rcases yes with ⟨p,f,t,h⟩|⟨r,t,h⟩|⟨p,f,t,h⟩
  · exact .inl ⟨p,f,chain t,h⟩
  · exact .inr (.inl ⟨r,(ok.update x r).mpr t,h⟩)
  · exact .inr (.inr ⟨p,f,chain t,h⟩)

theorem More.safe_of (ok : More d g a b) (log : Timing.EntryLog g b) (old : BeePred g k b)
    (pos : 0 < k) (all : ∀ x j i, Query.challenge x j i ∈ b → Protects d g b i) :
    BeePred g 1 a := by
  intro u n i hc y s hs o seen
  apply ok.permit
  have mem : o ∈ ctou g b s := by
    simpa only [ctou,Set.mem_ofPred_eq,LatestAt,IsUpdate,ok.update] using seen
  have ask := ok.challenge u n i hc
  rcases ok.leak y s hs with leak|⟨e,⟨positive,free⟩,up,rfl⟩
  · exact old.shorten Nat.zero_lt_one pos u n i ask y s leak o mem
  have ne : e ≠ tip g b i y := fun eq ↦ free (all _ _ _ ask y e positive eq)
  exact (immediate_iff log positive ((ok.update y e).mp up)).mpr ne o mem

theorem More.safe {d : User m → Nat} (ok : More d g a b) (log : Timing.EntryLog g b) (old : BeePred g k b)
    (pos : 0 < k) (all : ∀ x j i, Query.challenge x j i ∈ b → tip g b i = d) :
    BeePred g 1 a := by
  apply ok.safe_of log old pos
  intro u n i mem
  rw [← all _ _ _ mem]
  exact protects_tip _ _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
