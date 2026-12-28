module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedOccurrence

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable {D : Data U Ω P n} {f : Transform Ω n} {k c : Nat}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Veil.Player U P n}
    {v u : Frame U Ω P n} {pre tail : List (Frame U Ω P n)}
    {x : U} {p : P.PK}

theorem archived (g : Group U P) (mem : p ∈ g.whole.net.archive (g.inbox x) x (.last k)) :
    (x = g.whole.net.creator ∧ p = g.whole.net.initial) ∨
      ∃ i ∈ g.inbox x, (g.whole.net.msg i).fresh = some (x,p) := by
  obtain ⟨j,hj,eq⟩ := List.mem_filterMap.mp mem
  have has := (Finset.mem_filter.mp (issued_of_kept hj)).1
  cases j with
  | zero =>
    rw [Network.personal] at eq
    split at eq
    · exact .inl ⟨by assumption,(Option.some.inj eq).symm⟩
    contradiction
  | succ i =>
    have seen : i ∈ g.inbox x := by simpa using has
    rw [Network.personal] at eq
    obtain ⟨⟨y,t⟩,hit,same⟩ := Option.bind_eq_some_iff.mp eq
    change (if y = x then some t else none) = some p at same
    split at same
    next h =>
      obtain rfl := Option.some.inj same
      exact .inr ⟨i,seen,h ▸ hit⟩
    contradiction

def Personal (D : Data U Ω P n) (s : Live.State U Ω P) (x : U) (p : P.PK) :=
  p = D.initial s.seed x ∨ ∃ i ∈ (D.sample s).seen, i ∈ s.inbox x ∧
    ((D.sample s).net.msg i).fresh = some (x,p)

theorem personal {s : Live.State U Ω P} (src : D.Sourced s)
    (mem : p ∈ (D.snapshot s k x).held.map Prod.fst) : Personal D s x p := by
  have pending (h : p ∈ (D.pending s.seed k x).map Prod.fst) : p = D.initial s.seed x := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain rfl := List.mem_singleton.mp (List.mem_of_mem_take hv)
    rfl
  change p ∈ (D.personalKeys s k x).map Prod.fst at mem
  rw [Data.personalKeys] at mem
  split at mem
  · exact .inl (pending mem)
  next g hg =>
    split at mem
    · exact .inl (pending mem)
    have keep : p ∈ g.whole.net.archive (g.inbox x) x (.last k) := by
      simpa [Network.wallet,List.map_map,Function.comp_def] using mem
    rcases archived g keep with ⟨h,pk⟩|⟨i,seen,key⟩
    · have init := src.initial
      rw [Data.sample,hg] at init
      exact .inl (pk.trans (by rw [h]; exact init))
    unfold Personal
    rw [Data.sample,Live.State.inbox,hg]
    exact .inr ⟨i,g.sub _ seen,seen,key⟩

theorem offered_personal
    (part : journal (D.derived f).game k ω w A = pre ++ v :: tail)
    (req : v.request = .compromise x)
    (mem : p ∈ FirstKey.offered v.request v.answer.reply) :
    Personal D v.before.1.1 x p := by
  have present : v ∈ journal (D.derived f).game k ω w A :=
    part.symm ▸ List.mem_append_right _ List.mem_cons_self
  unfold journal at present
  dsimp only at present
  rw [frame_eq present,req] at mem
  exact personal ((prefix_state part).progress.sourced (D.empty_sourced _)) mem

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
