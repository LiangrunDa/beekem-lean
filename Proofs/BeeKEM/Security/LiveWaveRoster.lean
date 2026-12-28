module

public import Proofs.BeeKEM.Security.LiveWaveBroadcast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave

variable {U : Type} {P : Suite} {n k m q : Nat}

def perform (tail : Tail U P n) : List (Request U) → Tail U P n
  | [] => tail
  | r :: rs => fun h ↦ .ask r fun z ↦ perform tail rs (h ++ [z])

def play (a : U) (xs : List U) (tail : Tail U P n) : Game.Player U (Response U P n) :=
  fun hello ↦ perform tail (setup a xs) [hello]

def Initial : Request U → Prop
  | .create .. | .add .. | .deliver .. => True
  | _ => False

theorem initial_setup (a : U) (xs : List U) : ∀ r ∈ setup a xs, Initial r := by
  have steps : ∀ r ∈ invitations a xs, Initial r := by
    induction xs with
    | nil => simp [invitations]
    | cons x xs ih =>
      intro r hr
      rw [invitations, List.mem_append, List.mem_cons] at hr
      rcases hr with old | rfl | sent
      · exact ih r old
      · trivial
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp sent
        trivial
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · trivial
  · exact steps r hr

theorem perform_within {tail : Tail U P n} (ok : ∀ h, (tail h).Within q)
    (rs : List (Request U)) (hist : List (Response U P n)) :
    (perform tail rs hist).Within (q + rs.length) := by
  induction rs generalizing hist with
  | nil => exact ok _
  | cons r rs ih => exact fun _ ↦ ih _

theorem setup_length (a : U) (xs : List U) :
    (setup a xs).length = 1 + xs.length + (xs.length * (xs.length + 1)) / 2 := by
  induction xs with
  | nil => simp [setup, invitations]
  | cons x xs ih =>
    simp only [setup, List.length_cons] at ih ⊢
    rw [invitations, List.length_append, List.length_cons, sendTo, List.length_map,
      List.length_cons, show (xs.length + 1) * (xs.length + 1 + 1) =
        xs.length * (xs.length + 1) + 2 * (xs.length + 1) by ring]
    omega

section Generic

variable [DecidableEq U] {I : Public.Inputs U P} {s : Public.State U P}
    {a : U} {xs : List U} {tail : Tail U P n}

theorem perform_follows (rs : List (Request U)) (ok : ∀ r ∈ rs, Initial r)
    {roots : Public.Root U P → Prop}
    (post : ∀ h, I.FollowsRoots k roots (feed I k s rs) (tail h)) (hist : List (Response U P n)) :
    I.FollowsRoots k roots s (perform tail rs hist) := by
  induction rs generalizing s hist with
  | nil => exact post hist
  | cons r rs ih =>
    refine ⟨?_, fun _ ↦ ih (fun _ hr ↦ ok _ (List.mem_cons_of_mem _ hr)) post _⟩
    have ht := ok r List.mem_cons_self
    cases r <;> first | contradiction | (cases s.1 <;> trivial)

theorem Joined.ready {g : Public.Group U P} (h : Joined a xs g)
    (all : ∀ u, u ∈ a :: xs) : Ready g.seen xs.length g :=
  ⟨h.size, fun u ↦ (h.sync u (all u)).symm.subset, fun _ hi ne ↦ False.elim (ne hi)⟩

theorem play_multi (I : Public.Inputs U P) (k : Nat) (good : (a :: xs).Nodup)
    (all : ∀ u, u ∈ a :: xs) (ok : Policy tail) :
    I.Multi k (play a xs tail) (fun p ↦ p.tree.depth = Nat.clog 2 (xs.length + 2)) := by
  obtain ⟨g, state, joined⟩ := build I k good
  apply perform_follows (setup a xs) (initial_setup a xs)
  intro h
  rw [state]
  exact Active.follows ⟨g, g.seen, rfl, joined.ready all⟩ I k (ok h)

end Generic

def guests (m : Nat) : List (Fin (m+1)) := ((List.finRange m).map Fin.succ).reverse

theorem nodup (m : Nat) : (0 :: guests m).Nodup := by
  have good := List.nodup_finRange (m+1)
  rw [List.finRange_succ, List.nodup_cons] at good
  simpa only [guests, List.nodup_cons, List.nodup_reverse, List.mem_reverse] using good

theorem everyone (u : Fin (m+1)) : u ∈ 0 :: guests m := by
  have mem := List.mem_finRange u
  rw [List.finRange_succ] at mem
  simpa only [guests, List.mem_cons, List.mem_reverse] using mem

theorem size (m : Nat) : (guests m).length = m := by simp [guests]

theorem positive (m : Nat) : 0 < Nat.clog 2 (m+2) := Nat.clog_pos (by decide) (by omega)

def player (tail : Tail (Fin (m+1)) P n) : Game.Player (Fin (m+1)) (Response (Fin (m+1)) P n) :=
  play 0 (guests m) tail

variable {tail : Tail (Fin (m+1)) P n}

theorem start (I : Public.Inputs (Fin (m+1)) P) (k : Nat) :
    ∃ g, feed I k (none, ∅) (setup 0 (guests m)) = (some g, ∅) ∧
      Joined 0 (guests m) g ∧ Ready g.seen m g := by
  obtain ⟨g, reached, joined⟩ := build I k (nodup m)
  have ready := joined.ready everyone
  rw [size] at ready
  exact ⟨g, reached, joined, ready⟩

theorem multi (I : Public.Inputs (Fin (m+1)) P) (k : Nat) (ok : Policy tail) :
    I.Multi k (player tail) (fun p ↦ p.tree.depth = Nat.clog 2 (m+2)) := by
  simpa only [player, size] using play_multi I k (nodup m) everyone ok

def setupCost (m : Nat) : Nat := 1 + m + (m * (m+1)) / 2

theorem bound (rest : ∀ h, (tail h).Within q) :
    Game.QueryBound (player tail) (q + setupCost m) := by
  intro hello
  have run := perform_within rest (setup 0 (guests m)) [hello]
  rw [setup_length, size] at run
  exact run

end Proofs.BeeKEM.Security.Live.Wave
