module

public import Proofs.BeeKEM.Security.PhaseRepeatedWalk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

def blockLog (a : U) (d r : Nat) (s : View) :=
  turns a d r ++ [.compromise a s] ++ receipt a (d+r) (d+r)

theorem turns_count (a : U) (d r : Nat) : challengeCount (turns a d r) = 0 := by
  apply List.countP_eq_zero.mpr
  intro y mem
  obtain ⟨_,_,rfl⟩ := turns_only _ _ _ mem
  exact Bool.false_ne_true

theorem block_count (a : U) (d r : Nat) (s : View) : challengeCount (blockLog a d r s) = 1 := by
  have zero := turns_count a d r
  simp only [challengeCount,blockLog,List.countP_append] at zero ⊢
  rw [zero]
  rfl

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits (n+1)) (t : Nat → Bits (n+1)) (w : Nat → Bool)
variable {d : Nat} {v : View} {us : List U} {seen : Finset (U × Nat)}
    {g : Public.Group U P}

structure Running (a : U) (v : View) (us : List U) (d : Nat)
    (g : Public.Group U P) (seen : Finset (U × Nat)) : Prop where
  fixed : Fixed v us g
  mem : a ∈ us
  rank : g.rank = d
  count : g.count a + 1 = d
  fresh : ∀ c, d ≤ c → (a,c) ∉ seen

theorem initial (good : (a :: b :: xs).Nodup) :
    ∃ v g, Run I k (none, ∅) (firstPhase a b xs)
      (some g, used a b (xs.length+4)) (firstLog a b xs) ∧
      Growing.Joined a b xs v (xs.length+4) g ∧
      Running a v (a :: b :: xs) (xs.length+6) g (used a b (xs.length+4)) := by
  obtain ⟨v,g,run,h,cnt⟩ := after_first I k good
  refine ⟨v,g,run,h,h.toFixed,List.mem_cons_self,h.next,cnt.trans h.next,?_⟩
  intro c le
  simp only [used, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

variable (ok : Running a v us d g seen)
include ok

theorem advance (r : Nat) :
    Running a v us (d+r) (rotate I g a r) seen := by
  refine ⟨rotate.fixed I ok.fixed ok.mem r,ok.mem,?_,?_,?_⟩
  · rw [rotate.rank,ok.rank]
  · rw [rotate_count,← ok.count]
    omega
  · exact fun c le ↦ ok.fresh c (le_trans (Nat.le_add_right _ _) le)

theorem next (r : Nat) :
    Running a v us (d+r+1) (rotate I g a (r+1)) (insert (a,d+r) seen) := by
  have ready := advance I ok (r+1)
  refine ⟨ready.fixed,ok.mem,ready.rank,ready.count,?_⟩
  intro c le mem
  rcases Finset.mem_insert.mp mem with eq | old
  · have := congrArg Prod.snd eq
    exact le.not_gt (show c < d+r+1 from Nat.lt_succ_of_le this.le)
  exact ready.fresh c le old

theorem preparation (r : Nat) :
    let h := rotate I g a r
    Run I k (some g, seen) (steps a r ++ [.compromise a])
      (some h, seen) (turns a d r ++ [.compromise a (h.inbox a)]) := by
  have first := rotate.run I k seen ok.fixed ok.mem r
  rw [ok.rank] at first
  exact first.append (Run.one rfl rfl)

theorem run_block (r : Nat) :
    Run I k (some g, seen) (block a d r)
      (some (rotate I g a (r+1)), insert (a,d+r) seen)
      (blockLog a d r ((rotate I g a r).inbox a)) := by
  have h := advance I ok r
  have fresh := query I k seen (h.fixed.member h.mem) h.count (h.fresh _ le_rfl)
  rw [h.rank] at fresh
  exact (preparation I k ok r).append fresh

theorem flag_request (j : Nat) :
    flag I k out t w (some g,seen) j (request a d) false =
      (if w j then out (Round.address g a) else t j) 0 := by
  have move : (I.plain k (some g,seen) (.update a)).state = (some (Round.post I g a),seen) :=
    (update I k seen (ok.fixed.member ok.mem)).state
  have value : (Round.post I g a).root a d = some (Round.address g a) := by
    rw [← ok.count, Round.lookup]
  simp only [flag,request,responses,move]
  simp only [Public.responseAt,Public.Inputs.plain,Public.fetch,
    Public.read,ok.fresh _ le_rfl,↓reduceIte,Option.bind_some,value,Sum.map_inl,Sum.map_inr,
    Option.map_some, List.foldl_cons,List.foldl_nil,mix,digit,Bool.false_xor,Request.cost,
    Nat.add_zero]
  rfl

theorem flag_block (j r : Nat) :
    flag I k out t w (some g,seen) j (block a d r) false =
      (if w j then out (Round.address (rotate I g a r) a) else t j) 0 := by
  have before := preparation I k ok r
  have size : challengeCount (turns a d r ++ [.compromise a ((rotate I g a r).inbox a)]) = 0 := by
    have zero := turns_count a d r
    simp only [challengeCount,List.countP_append] at zero ⊢
    rw [zero]
    rfl
  have quiet : ∀ y ∈ steps a r ++ [.compromise a], Quiet y := by
    simp only [steps, List.mem_append, List.mem_replicate, List.mem_singleton]
    rintro _ (⟨_,rfl⟩ | rfl) <;> trivial
  rw [block,flag_append,before.state,before.log,size,Nat.add_zero,
    flag_quiet _ _ _ _ _ _ _ _ _ quiet]
  exact flag_request I k out t w (advance I ok r) j

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
