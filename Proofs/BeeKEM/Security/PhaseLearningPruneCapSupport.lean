module

public import Proofs.BeeKEM.Security.PhaseLearningPruneCapExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap

open IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Keyed (Policy)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open MeasureTheory
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q N W h B : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {F : Fields bits m q N W} {err : Amount}

def fields (F : Fields bits m q N W) : Fields bits m q N W :=
  fun z k ↦ F z (cap (q z+1) k)

theorem idempotent (Q k : Nat) : cap Q (cap Q k) = cap Q k :=
  min_eq_left (cap_le Q k)

theorem stable (F : Fields bits m q N W) (z k : Nat) :
    fields F z k = fields F z (cap (q z+1) k) := by
  unfold fields
  rw [idempotent]

def amount (q : Nat → Nat) (err : Amount) : Amount :=
  fun z k ↦ err z (cap (q z+1) k)

theorem rare (q : Nat → Nat) (h : UniformSmall (magnitude err)) :
    UniformSmall (magnitude (amount q err)) := by
  obtain ⟨ε,small,bound⟩ := h
  exact ⟨ε,small,fun z k hk ↦ bound z _ (cap_pos (q z+1) hk)⟩

section Traces

variable {m q W B Q : Nat} {F : Feature m q W} {k : Nat}
    {pool : Set (Trace m)} {x : Trace m}

def short (Q : Nat) (pool : Set (Trace m)) : Set (Trace m) :=
  {v | v ∈ pool ∧ v.log.length ≤ Q}

theorem between_iff {D : Online m q B} {i : Fin B} (len : x.log.length ≤ Q) :
    Between F k D i x ↔ Between F (cap Q k) D i x :=
  ⟨fun h ↦ ⟨h.initial,h.row,(wallet_iff k _ len).mp h.wallet⟩,
    fun h ↦ ⟨h.initial,h.row,(wallet_iff k _ len).mpr h.wallet⟩⟩

theorem feasible (h : Feasible F (cap Q k) B pool) :
    Feasible F k B (short Q pool) := by
  obtain ⟨D,serves⟩ := h
  exact ⟨D,fun _ hx ↦ (serves _ hx.1).imp fun _ hit ↦ (between_iff hx.2).mpr hit⟩

theorem eligible_iff {v : Pair m} (len : ∀ b, (v b).log.length ≤ Q) :
    Joint.Eligible k (short Q pool) v ↔ Joint.Eligible (cap Q k) pool v := by
  constructor
  · exact fun hit b h ↦ (hit b ((accept_cap k true (len b)).mpr h)).1
  exact fun hit b h ↦ ⟨hit b ((accept_cap k true (len b)).mp h),len b⟩

theorem scored_eq {α : Type} (Y : α → Pair m) (k : Nat)
    (len : ∀ i b, (Y i b).log.length ≤ Q) :
    Joint.scored k Y = short Q (Joint.scored (cap Q k) Y) := by
  ext x
  constructor
  · rintro ⟨win,i,b,rfl⟩
    exact ⟨⟨(accept_cap k true (len i b)).mp win,i,b,rfl⟩,len i b⟩
  rintro ⟨⟨win,h⟩,bound⟩
  exact ⟨(accept_cap k true bound).mpr win,h⟩

end Traces

variable (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))

include lim

theorem outputs_eq (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (z k : Nat) (u : Seeds bits q N z) :
    Joint.outputs J hh K e f A z k u = Joint.outputs J hh K e f A z (cap (q z+1) k) u :=
  run_eq (J z) k u (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (lim z)

theorem outputs_length (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (z k : Nat) (u : Seeds bits q N z) (ω) (b : Bool) :
    (Joint.outputs J hh K e f A z k u ω b).log.length ≤ q z+1 :=
  run_length (J z) k u (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (lim z) ω b

theorem full (ok : Full J hh K e f A F B) : Full J hh K e f A (fields F) B := by
  intro z k hk u
  rw [scored_eq _ k (outputs_length lim J hh K e f z k u),outputs_eq lim J hh K e f z k u]
  exact feasible (ok z _ (cap_pos _ hk) u)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem supported (ok : Supported J hh K e S f A F B err) :
    Supported J hh K e S f A (fields F) B (amount q err) := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z (cap (q z+1) k) (cap_pos _ hk)
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,possible,miss⟩ := each u
  refine ⟨_,feasible possible,?_⟩
  simp only [eligible_iff (outputs_length lim J hh K e f z (cap (q z+1) k) u _),
    outputs_eq lim J hh K e f z k u]
  exact miss

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap
