module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide
open HeldOut (Trace)
open IdealSecret SingleChallenge
open Cost (Tick)
open Growing.All (People second guests)
open LocalCycles.Meter

namespace Roster

variable {m n k q p d r : Nat} {P : Suite} {Ω : Type}

open MeasureTheory
open LocalCycles (names choices)

def switches (m : Nat) (path : Fin d → Bool) : List (People m) :=
  0 :: second m :: 0 :: second m ::
    List.ofFn fun i : Fin d ↦ if path i then second m else 0

theorem size (m : Nat) (path : Fin d → Bool) : (switches m path).length = d+4 := by
  simp [switches]

theorem injective (m d : Nat) : Function.Injective (switches (d := d) m) := by
  intro x y eq
  simp only [switches,List.cons.injEq,true_and,List.ofFn_inj] at eq
  funext i
  have h := congrFun eq i
  cases hx : x i <;> cases hy : y i <;> first | rfl | simp [hx,hy,second] at h

theorem count (m d : Nat) : (Set.range (switches (d := d) m)).ncard = 2^d := by
  rw [Set.ncard_range_of_injective (injective m d)]
  simp [Nat.card_eq_fintype_card]

theorem users (path : Fin d → Bool) {a : People m} (h : a ∈ switches m path) :
    a = 0 ∨ a = second m := by
  simp only [switches,List.mem_cons] at h
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr h
  · exact .inl h
  · exact .inr h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  split <;> simp

theorem picks (j : User m) (r d n : Nat) {a : People m} (h : a = 0 ∨ a = second m) :
    ((team j r d).pick (n+1) (Binary.label (n+1) a)).val = a := by
  have ne : Binary.label (n+1) (0 : People m) ≠ Binary.label (n+1) (second m) := by
    intro eq
    have no := congrFun eq 0
    simp [Binary.label,second] at no
  rcases h with rfl | rfl <;>
    simp only [Team.pick,team,Binary.picker,Binary.select,Binary.lookup,Binary.same_all,
      ne,ite_true,ite_false,Option.map_some,Option.getD_some]

variable {V : Type} (mark : Ω → V) (choose : V → SelectSize P m)
    (D : Data (People m) Ω P (n+1)) (f : Transform Ω (n+1)) (k r d : Nat)

def actors (n m r d : Nat) (choose : V → SelectSize P m) (v : V) : Wide.Player P (n+1) (m+1) :=
  (ballot P n m r d (choose v)).dispatch.player

def run (ω : Coins Ω (Bits (n+1))) :=
  ((D.derived f).tagged mark).game.run (Tag.compile (actors n m r d choose)) k (fun _ ↦ false) ω

theorem witnessed (wait : 0 < k ∧ k ≤ r) (path : Fin d → Bool) (x : Ω)
    {ys : Nat → Bits (n+1)} (got : ys ∈ replies n (switches m path)) :
    Evidence k (switches m path) (run mark choose D f k r (d+4) (x,ys)) := by
  let j := (choose (mark x) (D.initial x)).value
  let b := ballot P n m r (d+4) (choose (mark x))
  let t := team j r (d+4)
  let work := switches m path
  change ys ∈ replies n work at got
  have len : t.rounds = work.length := (size m path).symm
  have cmp : choices (t.pick (n+1)) ys 0 t.rounds = work := by
    unfold LocalCycles.choices
    rw [len]
    refine ((List.ofFn_inj (g := work.get)).mpr ?_).trans (List.ofFn_get work)
    funext i
    have atI := got i.val (Finset.mem_range.mpr (Nat.lt_succ_of_lt i.isLt))
    have eq : ys i = Binary.label (n+1) (work.get i) := by
      simpa only [ballotAt,dite_eq_left i.isLt,Fin.eta,Set.mem_singleton_iff] using atI
    rw [Nat.zero_add,eq]
    exact picks j r (d+4) n (users path (List.get_mem work i))
  rw [run,Source.compiled_run]
  change Evidence k work (b.play D f k x ys)
  apply (b.evidence_iff D f).mpr
  refine ⟨(b.reached D f k x ys).1.names_eq.trans cmp,
    (b.accepted_iff D f k x ys).mpr ⟨.inr wait,?_⟩⟩
  change ys t.rounds 0 = true
  rw [len]
  simpa only [ballotAt,dite_eq_right (lt_irrefl _),Set.mem_ofPred_eq] using
    got work.length (Finset.mem_range.mpr (Nat.lt_succ_self _))

def recorded (path : Fin d → Bool) : Set (Coins Ω (Bits (n+1))) :=
  {ω | let T := run mark choose D f k r (d+4) ω
    Game.Accept k true T ∧ names T = switches m path ∧
    challengeCount T.log = d+5 ∧ ConcurrentPair T 0 (second m)}

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem lower (wait : 0 < k ∧ k ≤ r) (path : Fin d → Bool) :
    (1 / 2^(n+1))^(d+4) * (1/2) ≤
      (law μ (uniform (n+1))).real (recorded mark choose D f k r d path) := by
  have sub : (Set.univ : Set Ω) ×ˢ replies n (switches m path) ⊆
      recorded mark choose D f k r d path := by
    rintro ⟨x,ys⟩ ⟨_,hit⟩
    have h := witnessed mark choose D f k r d wait path x hit
    exact ⟨h.success,h.steps,by rw [h.count,size],
      h.pair _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
        (by simp [second])⟩
  have bound := measureReal_mono (μ := law μ (uniform (n+1))) sub
  simpa [law_replies,size] using bound

theorem positive (wait : 0 < k ∧ k ≤ r) (path : Fin d → Bool) :
    0 < (law μ (uniform (n+1))).real (recorded mark choose D f k r d path) :=
  lt_of_lt_of_le (by positivity) (lower mark choose D f k r d μ wait path)

theorem tagged_curve :
    ((D.derived f).tagged mark).game.outputProb (law μ (uniform (n+1)))
      (Tag.compile (actors n m r d choose)) k true (fun _ ↦ false) = Binary.ideal k r d := by
  let defaultSize : SelectSize P m := fun _ ↦ ⟨0,1⟩
  rw [←curve defaultSize D f k r d μ,Game.outputProb,Game.outputProb]
  apply congrArg
  ext ⟨x,ys⟩
  rw [Set.mem_ofPred,Set.mem_ofPred,Source.compiled_run]
  exact ((ballot P n m r d (choose (mark x))).accepted_iff D f k x ys).trans
    ((ballot P n m r d defaultSize).accepted_iff D f k x ys).symm

end Roster

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
