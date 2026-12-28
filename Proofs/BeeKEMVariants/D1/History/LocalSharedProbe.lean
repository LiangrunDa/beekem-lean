module

public import Proofs.BeeKEMVariants.D1.History.LocalSharedTable

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalShared

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

def population (d k : ℕ) := people (2*d) (columns d k)

noncomputable def agenda (d k : ℕ) : Schedule (population d k) :=
  Classical.choose (ordered (population d k))

theorem agenda_monotone (d k : ℕ) : Monotone (agenda d k).common :=
  Classical.choose_spec (ordered (population d k))

def recipient (d k : ℕ) := (population d k).b (reader d k)

noncomputable def build (d k : ℕ) := prep (agenda d k) (table d k)

noncomputable def privateSteps (d k : ℕ) (y : Probe.Bits d) :=
  fetch (agenda d k).addr (recipient d k) (choicesOf y)

noncomputable def lookup (d k : ℕ) (f : Probe.Row d k) (b : Probe.Bits k) :=
  test (agenda d k) (reader d k) (code f b)

noncomputable def state (d k : ℕ) (y : Probe.Bits d) :=
  station (agenda d k) (table d k) (reader d k) (choicesOf y)

def query (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) : Prop :=
  Ledger.delivery (state d k y) ((population d k).a (code f b)) ((agenda d k).num (code f b))
    (recipient d k) = some (number (w := 2*d) (code f b))

theorem actual (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    Realized (agenda d k) (table d k) (reader d k) (choicesOf y) (code f b) :=
  realize (agenda d k) (table d k) (reader d k) (choicesOf y) (code f b) (choice_distinct y) (agenda_monotone d k (top (code f b)))

theorem query_iff (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    query d k y f b ↔ ∀ j, y (f j) = b j := by
  apply (actual d k y f b).delivery.trans
  rw [table_at,labels_iff]

theorem accepts_iff (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    Accepted (Ledger.init (population d k).root)
      (build d k ++ privateSteps d k y ++ [lookup d k f b]) ↔ ∀ j, y (f j) = b j := by
  apply (actual d k y f b).all.trans
  rw [table_at,labels_iff]

theorem decisions (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    Ledger.plan (state d k y) (lookup d k f b) =
      if ∀ j, y (f j) = b j then .receive (recipient d k) (number (w := 2*d) (code f b))
      else .deny := by
  apply (actual d k y f b).plan.trans
  simp only [table_at,labels_iff,recipient]

end BeeKEMVariants.Dynamic.D1LocalShared
