module

public import Proofs.BeeKEMVariants.D1.History.LocalSharedDecide

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalShared

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

variable (d : Schedule p) (X : Input r w) (last : Fin r) (ys : List (Fin w)) (i : Fin r)

def mass (X : Input r w) := ((List.finRange r).map fun i ↦ (X i).card).sum

theorem prep_length : (prep d X).length = 2+6*w+13*r+mass X := by
  rw [prep,List.length_append,List.length_append,d.amount,Schedule.loading,selectRows_length,
    announcements,List.length_map,List.length_finRange]
  simp only [Finset.card_empty,Nat.add_zero,mass]
  omega

theorem script_length : (script d X last ys i).length = 3+6*w+13*r+mass X+ys.length := by
  rw [script,List.length_append,late,List.length_append,prep_length,fetch,List.length_map,
    List.length_singleton]
  omega

structure Realized (d : Schedule p) (X : Input r w) (last : Fin r) (ys : List (Fin w))
    (i : Fin r) : Prop where
  ordered : d.common i ⊆ d.common last
  loaded : Accepted (Ledger.init p.root) (late d X last ys)
  sent : Posted (station d X last ys) p d.old d.common d.num X i (number (w := w) i)
  held : (station d X last ys).hist.inbox (p.b last) = d.common last ∪ ys.toFinset.map d.old
  fresh : number (w := w) i ∉ (station d X last ys).hist.inbox (p.b last)
  permit : Ready (station d X last ys).hist (number (w := w) i) (p.b last) ↔ X i ⊆ ys.toFinset
  delivery : Ledger.delivery (station d X last ys) (p.a i) (d.num i) (p.b last) =
    some (number (w := w) i) ↔ X i ⊆ ys.toFinset
  plan : Ledger.plan (station d X last ys) (test d last i) =
    if X i ⊆ ys.toFinset then .receive (p.b last) (number (w := w) i) else .deny
  all : Accepted (Ledger.init p.root) (script d X last ys i) ↔ X i ⊆ ys.toFinset
  small : ∀ qs, List.IsPrefix qs (script d X last ys i) → Small (execute p qs).hist
  count : (execute p (script d X last ys i)).hist.seen.card = 1+4*w+7*r

theorem realize (once : ys.Nodup) (sub : d.common i ⊆ d.common last) :
    Realized d X last ys i :=
  ⟨sub,late_ok d X last ys once,late_row d X last ys i,late_box d X last ys once,
   absent d X last ys i once,ready d X last ys i once sub,delivery d X last ys i once sub,
   decide_request d X last ys i once sub,accept_iff d X last ys i once sub,
   fun _ pre ↦ all_prefixes d X last ys i once sub pre,post_count d X last ys i once sub⟩

theorem family (w r : ℕ) :
    ∃ d : Schedule (people w (r+1)), Monotone d.common ∧
      ∀ X : Input (r+1) w,
        Accepted (Ledger.init (people w (r+1)).root) (prep d X) ∧
        (formed d X).hist.inbox ((people w (r+1)).b (Fin.last r)) = d.common (Fin.last r) ∧
        ∀ ys : List (Fin w), ys.Nodup → ∀ i, Realized d X (Fin.last r) ys i := by
  obtain ⟨d,mono⟩ := ordered (people w (r+1))
  exact ⟨d,mono,fun X ↦ ⟨prepared_ok d X,old_box d X _,fun ys once i ↦
    realize d X _ ys i once (mono (Fin.le_last i))⟩⟩

end BeeKEMVariants.Dynamic.D1LocalShared
