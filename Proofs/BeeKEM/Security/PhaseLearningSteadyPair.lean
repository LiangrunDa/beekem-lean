module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyState

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open IdealSecret Wide.Select.Common.Pack

namespace Journey

variable {U Ω S R : Type} {P : Suite} {n d e : Nat}
    {t v : Transcript U} {pre : List (Query U)} {r : Request U} {a : Security.Answer S R}

structure CommonPast (d e : Nat) (t v : Transcript U) (pre : List (Query U)) : Prop where
  nonempty : d ≤ e
  quiet : challengeCount pre = 0
  early : ∀ z ∈ pre, issued z < e
  prior : ∀ i, d ≤ i → i < e → ∃ z ∈ pre, issued z = i
  fixed : ∀ i, d ≤ i → i < e → t.dag.past i = v.dag.past i

def Paired (d : Nat) (t v : Transcript U) : Prop :=
  (t = v ∧ challengeCount t.log = 0) ∨
  ∃ e pre u c i left right, CommonPast d e t v pre ∧ i < e ∧
    t.log = pre ++ .challenge u c i :: left ∧ v.log = pre ++ .challenge u c i :: right

theorem Paired.symm (h : Paired d t v) : Paired d v t := by
  rcases h with ⟨rfl,z⟩ | ⟨b,qs,u,c,i,l,g,p,lt,fee,gee⟩
  · exact .inl ⟨rfl,z⟩
  · exact .inr ⟨b,qs,u,c,i,g,l,⟨p.nonempty,p.quiet,p.early,p.prior,
      fun j lo hi ↦ (p.fixed j lo hi).symm⟩,lt,gee,fee⟩

theorem Paired.prepend (h : Paired e t v) (pos : 0 < d) (ordinary : r.cost = 0)
    (step : issued (r.record a) = 0 ∧ e = d ∨ issued (r.record a) = d ∧ e = d+1)
    (now : 0 < issued (r.record a) →
      t.dag.past (issued (r.record a)) = v.dag.past (issued (r.record a))) :
    Paired d (t.record r a) (v.record r a) := by
  rcases h with ⟨rfl,z⟩ | ⟨b,qs,u,c,i,l,g,p,lt,fee,gee⟩
  · exact .inl ⟨rfl,by rw [Transcript.count,ordinary,z]⟩
  have db := p.nonempty
  refine .inr ⟨b,r.record a :: qs,u,c,i,l,g,⟨by omega,?_,?_,?_,?_⟩,lt,?_,?_⟩
  · exact (Transcript.count {t with log := qs} r a).trans (by rw [ordinary,p.quiet])
  · intro z mem
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    exact p.early z later
  · intro j lo hi
    by_cases first : j < e
    · exact ⟨_,List.mem_cons_self,by omega⟩
    obtain ⟨z,mem,num⟩ := p.prior j (by omega) hi
    exact ⟨z,List.mem_cons_of_mem _ mem,num⟩
  · intro j lo hi
    by_cases first : j < e
    · have num : j = issued (r.record a) := by omega
      subst j
      exact now (pos.trans_le lo)
    exact p.fixed j (by omega) hi
  · exact congrArg (r.record a :: ·) fee
  · exact congrArg (r.record a :: ·) gee

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (w : Nat → Bool) (y z : Nat → Bits n)

theorem paired (s : Public.State U P) (j : Nat) (p : Play U P n) :
    Paired (Public.boundary s.1) (finish I k out w y s j p) (finish I k out w z s j p) := by
  induction p generalizing s j with
  | stop => exact .inl ⟨rfl,rfl⟩
  | ask r next ih =>
    rw [finish,finish]
    dsimp only
    by_cases h : r.cost = 0
    · have same : Public.responseAt out y w j r (I.plain k s r) =
          Public.responseAt out z w j r (I.plain k s r) := by
        cases r <;> first | rfl | contradiction
      rw [same]
      refine (ih _ (I.plain k s r).state (j+r.cost)).prepend (pos s) h (issued_plain I k s r) ?_
      intro sent
      have mem := (preserves I k s r).2 sent
      exact (retained I k out w y _ _ _ _ mem).trans (retained I k out w z _ _ _ _ mem).symm
    cases r with
    | challenge u c =>
      refine .inr ⟨Public.boundary s.1,[],u,c,(Public.fetch s u c).op,_,_,?_,before s u c,rfl,rfl⟩
      exact ⟨le_rfl,rfl,fun _ h ↦ (List.not_mem_nil h).elim,
        fun _ lo hi ↦ (hi.not_ge lo).elim,fun _ lo hi ↦ (hi.not_ge lo).elim⟩
    | _ => exact (h rfl).elim

theorem paired_derived (D : Data U Ω P n) (f : Transform Ω n) (x : Ω) (A : Player U P n) :
    Paired 1 (Public.visible ((D.derived f).game.run A k w (x,y)))
      (Public.visible ((D.derived f).game.run A k w (x,z))) := by
  rw [derived,derived]
  exact paired _ _ _ _ _ _ _ _ _

end Journey

end Proofs.BeeKEM.Security.Live.Phase.Learning
