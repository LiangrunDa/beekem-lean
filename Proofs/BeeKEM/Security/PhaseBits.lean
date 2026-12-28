module

public import Proofs.BeeKEM.Security.PhasePlayer
public import Proofs.BeeKEM.Security.LivePublicBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open IdealSecret

variable {U : Type} {P : Suite} {n k lo hi d j Q : Nat}
    {a : Play U P n} {A : Player U P n}

def Each (d : Nat) : Play U P n → Prop
  | .stop _ => True
  | .ask r next =>
    (∀ u c z, r = .challenge u c →
      ∃ s : Finset (Fin n), s.card ≤ d ∧
        ∀ w : Bits n, (∀ i ∈ s, w i = z i) →
          next (.inr (some w)) = next (.inr (some z))) ∧
    ∀ y, Each d (next y)

def ReadsEach (A : Player U P n) (d : Nat) : Prop := ∀ y, Each d (A y)

def WindowCost (lo hi : Nat) : Play U P n → Nat → Nat → Prop
  | .stop _, _, _ => True
  | .ask r next, j, d => ∀ y, ∃ b ≤ d,
    (∀ u c z, r = .challenge u c → y = .inr (some z) → lo ≤ j → j < hi →
      ∃ s : Finset (Fin n), s.card + b ≤ d ∧
        ∀ w : Bits n, (∀ i ∈ s, w i = z i) →
          next (.inr (some w)) = next (.inr (some z))) ∧
    WindowCost lo hi (next y) (j+r.cost) b

def ReadsWindow (A : Player U P n) (lo hi d : Nat) : Prop :=
  ∀ y, WindowCost lo hi (A y) 0 d

theorem WindowCost.of_total (lo hi j : Nat) (ok : Public.BitCost a d) :
    WindowCost lo hi a j d := by
  induction a generalizing d j with
  | stop => trivial
  | ask r next ih =>
    intro y
    obtain ⟨b,le,read,more⟩ := ok y
    exact ⟨b,le,fun u c z eq same _ _ ↦ read u c z eq same,ih _ _ more⟩

theorem ReadsWindow.of_total (lo hi : Nat) (ok : Public.ReadsBits A d) :
    ReadsWindow A lo hi d := fun y ↦ WindowCost.of_total lo hi 0 (ok y)

theorem Each.window (ok : Each d a) (lo hi j : Nat) :
    WindowCost lo hi a j ((hi-max lo j)*d) := by
  induction a generalizing j with
  | stop => trivial
  | ask r next ih =>
    intro y
    refine ⟨(hi-max lo (j+r.cost))*d, Nat.mul_le_mul_right _ (by omega), ?_,
      ih _ (ok.2 y) _⟩
    intro u c z eq _ low high
    obtain ⟨s,le,read⟩ := ok.1 u c z eq
    refine ⟨s,?_,read⟩
    subst r
    have split : hi-max lo j = (hi-max lo (j+(Request.challenge u c).cost))+1 := by
      simp only [Request.cost]
      omega
    rw [split, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add_left le _

theorem ReadsEach.between (ok : ReadsEach A d) (lo hi : Nat) :
    ReadsWindow A lo hi ((hi-lo)*d) := by
  intro y
  simpa only [Nat.max_zero] using (ok y).window lo hi 0

theorem Each.total (ok : Each d a) (bound : a.Within Q) : Public.BitCost a (Q*d) := by
  induction a generalizing Q with
  | stop => trivial
  | ask r next ih =>
    cases Q with
    | zero => contradiction
    | succ Q =>
      intro y
      refine ⟨Q*d,Nat.mul_le_mul_right _ (Nat.le_succ _),?_,ih y (ok.2 y) (bound y)⟩
      intro u c z eq _
      obtain ⟨s,le,read⟩ := ok.1 u c z eq
      exact ⟨s,by rw [Nat.succ_mul,Nat.add_comm]; exact Nat.add_le_add_left le _,read⟩

theorem ReadsEach.total (ok : ReadsEach A d) (bound : Game.QueryBound A Q) :
    Public.ReadsBits A (Q*d) := fun y ↦ (ok y).total (bound y)

theorem Each.all (a : Play U P n) : Each n a := by
  induction a with
  | stop => trivial
  | ask r next ih =>
    refine ⟨fun _ _ z _ ↦ ⟨Finset.univ,by simp,fun w same ↦ ?_⟩,ih⟩
    have eq : w = z := funext fun i ↦ same i (Finset.mem_univ _)
    rw [eq]

theorem ReadsEach.all (A : Player U P n) : ReadsEach A n := fun y ↦ Each.all (A y)

theorem forwarded {r : Request U} {u : U} {c : Nat} (yes : send lo hi j r = .challenge u c) :
    r = .challenge u c ∧ lo ≤ j ∧ j < hi := by
  cases r <;> simp only [send] at yes
  all_goals try contradiction
  split at yes
  · exact ⟨yes,by assumption⟩
  contradiction

variable [DecidableEq U]

theorem WindowCost.wrap (ok : WindowCost lo hi a j d) (k : Nat) (p : Fin lo → Bits n)
    (g : Seen U P) (qs : List (Query U)) : Public.BitCost (Phase.wrap k hi p g qs j a) d := by
  induction a generalizing j d g qs with
  | stop => rw [Phase.wrap]; trivial
  | ask r next ih =>
    rw [Phase.wrap]
    intro y
    obtain ⟨b,le,read,more⟩ := ok (respond p j r y)
    refine ⟨b,le,?_,ih _ more _ _⟩
    intro u c z sent eq
    obtain ⟨rfl,low,high⟩ := forwarded sent
    subst y
    obtain ⟨s,cost,same⟩ := read u c z rfl (by simp [respond,low.not_gt]) low high
    refine ⟨s,cost,fun w match_ ↦ ?_⟩
    simp only [advance,record,respond,dite_eq_right low.not_gt,same w match_]

theorem ReadsWindow.transfer (ok : ReadsWindow A lo hi d) (k : Nat) (p : Fin lo → Bits n) :
    Public.ReadsBits (player k hi p A) d :=
  fun y ↦ (ok y).wrap k p none []

theorem reads_bits (k hi : Nat) (p : Fin lo → Bits n) (ok : Public.ReadsBits A d) :
    Public.ReadsBits (player k hi p A) d :=
  (ReadsWindow.of_total lo hi ok).transfer k p

theorem ReadsEach.window (ok : ReadsEach A d) (k hi : Nat) (p : Fin lo → Bits n) :
    Public.ReadsBits (player k hi p A) ((hi-lo)*d) :=
  (ok.between lo hi).transfer k p

theorem ReadsEach.single (ok : ReadsEach A d) (k : Nat) (p : Fin lo → Bits n) :
    Public.ReadsBits (player k (lo+1) p A) d := by
  simpa using ok.window k (lo+1) p

end Proofs.BeeKEM.Security.Live.Phase
