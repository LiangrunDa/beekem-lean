module

public import Proofs.BeeKEM.Security.CommonPackRotationSpan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation

open IdealSecret

variable {U : Type} {g : DAG} {a x : U} {xs : List U} {jobs : List (Turn U)}
    {r : Row U} {p d k o j i n : Nat}

theorem SerialAt.before (h : SerialAt g n) (pos : 1 ≤ j) (lt : j < i) (hi : i < n) :
    j ∈ g.past i := by
  rw [h i (pos.trans lt.le) hi]
  exact Finset.mem_Ico.mpr ⟨pos,lt⟩

theorem SerialAt.upto (h : SerialAt g n) (pos : 1 ≤ j) (le : j ≤ i) (hi : i < n) :
    j ∈ g.atEvent i := by
  rcases le.eq_or_lt with rfl | lt
  · exact Finset.mem_insert_self _ _
  exact Finset.mem_insert_of_mem (h.before pos lt hi)

theorem SerialAt.latest (h : SerialAt g n) {qs : List (Query U)}
    (hi : i < n) (up : IsUpdate qs i) (mem : o ∈ ctou g qs (past (i+1))) : o = i := by
  obtain ⟨b,⟨seen,top⟩,held,_,_,last⟩ := mem
  obtain ⟨pos,le⟩ := Finset.mem_Ico.mp seen
  have here : i ∈ past (i+1) := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have eq : b = i := by
    by_contra diff
    exact top i here (h.before pos (by omega) hi)
  subst b
  obtain ⟨first,bound⟩ := Finset.mem_Ico.mp held
  by_contra diff
  exact last i here (Finset.mem_insert_self _ _) up (h.before first (by omega) hi)

def Enough (k : Nat) (jobs : List (Turn U)) : Prop := ∀ u ∈ jobs, k ≤ u.2

variable [DecidableEq U]

local notation "startId" => xs.length+1
local notation "limit" => startId + List.length (rows a jobs)
local notation "log" => trace a xs jobs

theorem Span.forward (span : Span (rows a jobs) startId p (x,d)) (line : SerialAt g limit)
    (pos : 0 < k) (enough : k ≤ d) (lo : 1 ≤ j) (before : j ≤ p) :
    FSU g k log j x (p+d) := by
  have endLt : p+d+1 < limit := span.stop.bounds.2
  let f (i : Fin k) := p+i.val+1
  have inside (i : Fin k) : Here (rows a jobs) startId (f i) ⟨x,.ordinary⟩ := by
    apply span.inside <;> dsimp [f] <;> omega
  refine ⟨pos,f,⟨fun i ↦ (inside i).update,?_⟩,?_,?_⟩
  · intro i l lt
    exact line.before (Nat.succ_pos _) (by dsimp [f]; omega) (inside l).bounds.2
  · exact line.before lo (by dsimp [f]; omega) (inside _).bounds.2
  exact line.upto (Nat.succ_pos _) (by dsimp [f]; omega) (by omega)

theorem Span.separation (span : Span (rows a jobs) startId p (x,d)) (line : SerialAt g limit)
    (pos : 0 < k) (enough : k ≤ d)
    (mem : o ∈ ctou g log (past (p+d+1))) (hit : Here (rows a jobs) startId j r)
    (yes : r.asked = true) : FSU g k log j x o ∨ PCS g log j x o := by
  have endLt : p+d+1 < limit := span.stop.bounds.2
  have tail : Query.update x (p+d) ∈ log :=
    (span.inside (p+d) (by omega) le_rfl).update
  have eq := line.latest (by omega : p+d < limit) ⟨_,tail⟩ mem
  subst o
  rcases lt_or_ge j (p+d+1) with early | late
  · have lo : 1 ≤ j := (Nat.succ_pos _).trans_le hit.bounds.1
    exact .inl (span.forward line pos enough lo (span.separate hit yes early))
  exact .inr ⟨_,span.stop.update,line.before (by omega) (by omega) endLt,
    line.upto (Nat.succ_pos _) late hit.bounds.2⟩

theorem safe (line : SerialAt g limit) (pos : 0 < k) (enough : Enough k jobs) :
    BeePred g k log := by
  intro u c event ask b s leak o mem
  obtain ⟨j,restore,rfl⟩ := compromised leak
  obtain ⟨p,d,job,span,rfl⟩ := restore.span
  obtain ⟨r,hit,yes⟩ := challenged ask
  exact (span.separation line pos (enough _ job) mem hit yes).imp_right Or.inl

variable {Ω : Type} {P : Suite} (D : Data U Ω P n) (f : Transform Ω n) (x₀ : Ω)
    (y : Nat → Bits n) (w : Nat → Bool) (good : (a :: xs).Nodup)
    (ok : Listed (a :: xs) jobs) (pos : 0 < k) (enough : Enough k jobs)

include good ok pos enough in
theorem scored :
    let t := (D.derived f).game.run (player a xs jobs (fun _ ↦ true)) k w (x₀,y)
    Game.Accept k true t ∧ ∀ i r, Here (rows a jobs) startId i r → r.asked = true →
      Screen.Accept k (i-1) t := by
  intro t
  obtain ⟨h,yes⟩ := derived k D f x₀ y w good ok (fun _ ↦ true)
  have win : Game.Accept k true t :=
    ⟨h.log.symm ▸ safe h.order pos enough,yes⟩
  refine ⟨win,fun i r hit asked ↦ ⟨win,?_⟩⟩
  have lo := hit.bounds.1
  obtain ⟨c,seen⟩ := hit.challenge asked
  change (∃ u c, Query.challenge u c (i-1+1) ∈ t.log) ∧ IsUpdate t.log (i-1+1)
  rw [show i-1+1 = i by omega,show t.log = _ from h.log]
  exact ⟨⟨r.author,c,seen⟩,r.author,hit.update⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation
