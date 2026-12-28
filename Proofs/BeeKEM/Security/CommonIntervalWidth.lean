module

public import Proofs.BeeKEM.Security.CommonIntervalAntichain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord value)

variable {m q k d : Nat} {t : Transcript (User m)} {use : Access m}
  {s : Finset (Coord m q)}

def antichains (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) :
    Finset (Finset (Coord m q)) :=
  (optional q use k t).powerset.filter fun s ↦
    ∀ a ∈ s, ∀ b ∈ s, Needs t a b → a = b

theorem mem_antichains : s ∈ antichains q use k t ↔ Independent use k t s := by
  rw [antichains, Finset.mem_filter, Finset.mem_powerset, Independent]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · exact fun h a ha b hb ne dep ↦ ne (h _ ha _ hb dep)
  · exact fun h _ ha _ hb dep ↦ h.eq ha hb dep

def width (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) : Nat :=
  (antichains q use k t).sup Finset.card

theorem Independent.bound (free : Independent use k t s) : s.card ≤ width q use k t :=
  Finset.le_sup (f := Finset.card) (mem_antichains.mpr free)

theorem exists_max (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) :
    ∃ s : Finset (Coord m q), Independent use k t s ∧ width q use k t = s.card := by
  have nonempty : (antichains q use k t).Nonempty :=
    ⟨∅, mem_antichains.mpr ⟨Finset.empty_subset _, by rw [Finset.coe_empty]; exact IsAntichain.empty⟩⟩
  obtain ⟨s, mem, eq⟩ := Finset.exists_mem_eq_sup _ nonempty Finset.card
  exact ⟨_, mem_antichains.mp mem, eq⟩

theorem card_total (s : Finset (Coord m q)) : s.card + sᶜ.card = (m+1)+(q+1) := by
  rw [Finset.card_add_card_compl]
  exact Fintype.card_congr (Lottery.Retry.wire m q) |>.trans (Fintype.card_fin _)

def requiredBits (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) : Nat :=
  (m+1)+(q+1) - width q use k t

theorem Independent.required_le (free : Independent use k t s) :
    requiredBits q use k t ≤ sᶜ.card := by
  have total := card_total s
  have le := free.bound
  unfold requiredBits
  omega

theorem required_le_positions (pass : clear q use k t = true) :
    requiredBits q use k t ≤ (positions q use k t).card := by
  simpa only [compl_compl] using (least_independent pass).required_le

theorem supports_iff_width :
    (Template.unrestricted m q).Supports k use t d ↔
      clear q use k t = true ∧ requiredBits q use k t ≤ d := by
  rw [Template.supports_iff, ← sparse_iff]
  constructor
  · rintro ⟨s, v, small, ok⟩
    have free : Independent use k t sᶜ :=
      Enough.independent (v := v) (by simpa only [compl_compl] using ok)
    have le := free.required_le
    rw [compl_compl] at le
    exact ⟨clear_iff.mpr ⟨_, ok.valid⟩, le.trans small⟩
  · rintro ⟨pass, few⟩
    obtain ⟨s, free, eq⟩ := exists_max q use k t
    refine ⟨_, _, ?_, free.enough pass⟩
    have total := card_total s
    unfold requiredBits at few
    omega

theorem independent_works (pass : clear q use k t = true) (free : Independent use k t s)
    (few : sᶜ.card ≤ d) : (Template.unrestricted m q).Supports k use t d :=
  supports_iff_width.mpr ⟨pass, free.required_le.trans few⟩

theorem not_scarce_of_width (pass : clear q use k t = true)
    (few : requiredBits q use k t ≤ d) :
    ¬ Sample.scarce (Template.unrestricted m q).menu k use t (2^d) := by
  simpa only [one_mul] using (supports_iff_width.mpr ⟨pass, few⟩).not_scarce

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
