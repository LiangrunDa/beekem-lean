module

public import Proofs.BeeKEM.Security.SelectLevelsLeast
public import Proofs.BeeKEM.Security.GeneralWalletReady

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Lineage

open Origin

variable {x : Draw P m q h} {v : BeeKEM.Sample (User m) P} {hh : 0 < h}
    {u : User m} {τ : Tape P} {c : Nat} {a : Address m q h} {i : Slot q}
    (ok : Allocated hh x v) (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)

variable {qs : List (Query (User m))} {k : Nat} {b : User m} {r : Option Nat}

def Separate (v : BeeKEM.Sample (User m) P) (c : Nat)
    (qs : List (Query (User m))) (k : Nat) : Prop :=
  ∀ b s, Query.compromise b s ∈ qs → ∀ r,
    Archive.Retained v.net s b k r → ¬ Archive.AncestorEntry v c b r

def Possible (x : Draw P m q h) (v : BeeKEM.Sample (User m) P)
    (c : Nat) (qs : List (Query (User m))) (k : Nat) : Prop :=
  ∃ M : Profile m q, h ≤ M.keep (Repeated.slot q c) ∧ M.Sources x v ∧ M.leaves.OutsideWallet qs k

theorem used {s : View} (sub : s ⊆ v.seen) (held : Archive.Retained v.net s b k r) :
    Archive.Used v b r := by
  rcases held with ⟨rfl,_,_⟩ | ⟨j,keep,rfl⟩
  · trivial
  exact used_of_issued (issued_subset _ _ sub (issued_of_kept keep))

include ok mem sent

theorem issuer_iff (seen : Archive.Used v b r) :
    (plan q hh v c).leaves.issuer b r = true ↔ Archive.AncestorEntry v c b r := by
  rw [← reserved_personal hh ok.bound mem sent seen]
  constructor
  · cases r with
    | none =>
      classical
      simp [plan,Mask.issuer,Profile.leaves,personal]
    | some op =>
      exact fun on ↦ marked_zero ok mem sent (of_decide_eq_true on)
  intro on
  have eq := marks on
  cases r <;> exact eq

variable (log : Roster.Aligned v v.net.dag qs)
    (views : ∀ b s, Query.compromise b s ∈ qs → s ⊆ v.seen ∧ v.net.dag.Closed s)

include log views

theorem wallet_iff :
    (plan q hh v c).leaves.OutsideWallet qs k ↔ Separate v c qs k := by
  rw [outsideWallet_iff log ok.bound views]
  constructor
  · intro okWallet b s leak r held edge
    have yes := (issuer_iff ok mem sent (used (views b s leak).1 held)).mpr edge
    exact Bool.false_ne_true ((okWallet b s leak r held).symm.trans yes)
  intro sep b s leak r held
  exact Bool.eq_false_iff.mpr fun yes ↦ sep b s leak r held
    ((issuer_iff ok mem sent (used (views b s leak).1 held)).mp yes)

theorem possible (sep : Separate v c qs k) : Possible x v c qs k :=
  ⟨plan q hh v c, (top q hh v c).ge, sources ok mem sent,
    (wallet_iff ok mem sent log views).mpr sep⟩

theorem possible_iff (inj : Function.Injective (table x)) :
    Possible x v c qs k ↔ Separate v c qs k := by
  refine ⟨?_,possible ok mem sent log views⟩
  rintro ⟨M,deep,src,free⟩
  exact (wallet_iff ok mem sent log views).mp
    (wallet ok mem sent src (.of_injective inj) deep free)

end Lineage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
