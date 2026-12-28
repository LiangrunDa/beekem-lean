module

public import Proofs.BeeKEM.Security.GeneralCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {x : U} {p q r : P.PK}
  {N : Network U P} {ops : Nat → Action U P} {all : View} {t b : Tree U P}

namespace Indexed

theorem up (h : Indexed N all t) (hx : t.key x = some p) :
    ∃ q ∈ t.resolve, Route (broadcasts N all) p q := by
  induction t with
  | leaf a k =>
    simp [Tree.key] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨_, List.mem_singleton_self _, .refl⟩
  | node l r w il ir =>
    have sub : ∃ q ∈ l.resolve ++ r.resolve, Route (broadcasts N all) p q := by
      cases hl : l.key x with
      | none =>
        obtain ⟨q, hq, path⟩ := ir h.right (by simpa [Tree.key, hl] using hx)
        exact ⟨q, List.mem_append_right _ hq, path⟩
      | some a =>
        have eq : a = p := by simpa [Tree.key, hl] using hx
        obtain ⟨q, hq, path⟩ := il h.left (eq ▸ hl)
        exact ⟨q, List.mem_append_left _ hq, path⟩
    match w with
    | [] | _ :: _ :: _ => exact sub
    | [v] =>
      obtain ⟨q, hq, path⟩ := sub
      obtain ⟨hv, _, cover⟩ := h.covered.2.2 v rfl
      exact ⟨_, List.mem_singleton_self _, path.tail ⟨v, hv, cover q hq, rfl⟩⟩
  | _ => contradiction

theorem down (h : Indexed N all t) (hq : q ∈ t.resolve) :
    ∃ x p, t.key x = some p ∧ Route (broadcasts N all) p q := by
  induction t generalizing q with
  | leaf x k =>
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨x, q, by simp [Tree.key], .refl⟩
  | node l r w il ir =>
    have sub {a : P.PK} (ha : a ∈ l.resolve ++ r.resolve) :
        ∃ x p, (l.node r w).key x = some p ∧ Route (broadcasts N all) p a := by
      rcases List.mem_append.mp ha with hl | hr
      · obtain ⟨x, p, hx, path⟩ := il h.left hl
        exact ⟨x, p, by simp [Tree.key, hx], path⟩
      · obtain ⟨x, p, hx, path⟩ := ir h.right hr
        have hl := (h.unique.2.2 x).resolve_right (by simp [hx])
        exact ⟨x, p, by simp [Tree.key, hl, hx], path⟩
    match w with
    | [] | _ :: _ :: _ => exact sub hq
    | [v] =>
      obtain rfl := List.mem_singleton.mp hq
      obtain ⟨hv, ⟨a, ha⟩, cover⟩ := h.covered.2.2 v rfl
      obtain ⟨x, p, hx, path⟩ := sub ha
      exact ⟨x, p, hx, path.tail ⟨v, hv, cover a ha, rfl⟩⟩
  | _ => contradiction

theorem source (h : Indexed N all t) (hq : q ∈ t.resolve) :
    Registered N all q ∨ Internal (broadcasts N all) q := by
  obtain ⟨x, p, hx, path⟩ := h.down hq
  exact route_source (.inl ⟨x, h.owner _ _ hx⟩) path

theorem path_key_of_separated (h : Indexed N all t) (fresh : SeparatedKeys N ops all)
    (cert : Certified (Registered N all) (broadcasts N all) t)
    (hp : HasPersonal N all x p) (hq : q ∈ t.resolve) (path : Route (broadcasts N all) p q) :
    t.key x = some p := by
  have reg : Registered N all p := ⟨x, hp⟩
  rcases cert.trace_back fresh.different h.unique (.inl reg) hq path with ⟨_, y, hy⟩ | ⟨hi, _⟩
  · obtain ⟨a, ha, he⟩ := hp
    obtain ⟨b, hb, hf⟩ := h.owner y p hy
    have eq := fresh.owner x y a b p ha hb he hf
    exact eq.symm ▸ hy
  · exact (fresh.different.separate p reg hi).elim

theorem path_key (h : Indexed N all t) (fresh : Fresh N ops all)
    (cert : Certified (Registered N all) (broadcasts N all) t)
    (hp : HasPersonal N all x p) (hq : q ∈ t.resolve) (path : Route (broadcasts N all) p q) :
    t.key x = some p :=
  path_key_of_separated h fresh.separated cert hp hq path

theorem unique_target_of_separated (h : Indexed N all t) (fresh : SeparatedKeys N ops all)
    (cert : Certified (Registered N all) (broadcasts N all) t)
    (hp : HasPersonal N all x p) (hq : q ∈ t.resolve) (hr : r ∈ t.resolve)
    (pq : Route (broadcasts N all) p q) (pr : Route (broadcasts N all) p r) : q = r := by
  induction t with
  | leaf => exact (List.mem_singleton.mp hq).trans (List.mem_singleton.mp hr).symm
  | node a b w ia ib =>
    have sub (eq : q ∈ a.resolve ++ b.resolve) (er : r ∈ a.resolve ++ b.resolve) : q = r := by
      rcases List.mem_append.mp eq with aq | bq <;> rcases List.mem_append.mp er with ar | br
      · exact ia h.left cert.1 aq ar
      · have ax := h.left.path_key_of_separated fresh cert.1 hp aq pq
        have bx := h.right.path_key_of_separated fresh cert.2.1 hp br pr
        simpa [ax, bx] using h.unique.2.2 x
      · have ax := h.left.path_key_of_separated fresh cert.1 hp ar pr
        have bx := h.right.path_key_of_separated fresh cert.2.1 hp bq pq
        simpa [ax, bx] using h.unique.2.2 x
      · exact ib h.right cert.2.1 bq br
    match w with
    | [] | _ :: _ :: _ => exact sub hq hr
    | [_] => exact (List.mem_singleton.mp hq).trans (List.mem_singleton.mp hr).symm
  | _ => contradiction

theorem unique_target (h : Indexed N all t) (fresh : Fresh N ops all)
    (cert : Certified (Registered N all) (broadcasts N all) t)
    (hp : HasPersonal N all x p) (hq : q ∈ t.resolve) (hr : r ∈ t.resolve)
    (pq : Route (broadcasts N all) p q) (pr : Route (broadcasts N all) p r) : q = r :=
  unique_target_of_separated h fresh.separated cert hp hq hr pq pr

theorem key_of_subset_of_separated (src : Indexed N all b) (dst : Indexed N all t)
    (fresh : SeparatedKeys N ops all) (cert : Certified (Registered N all) (broadcasts N all) b)
    (cover : ∀ q ∈ t.resolve, q ∈ b.resolve) (hx : t.key x = some p) :
    b.key x = some p := by
  obtain ⟨q, hq, path⟩ := dst.up hx
  exact src.path_key_of_separated fresh cert (dst.owner _ _ hx) (cover q hq) path

theorem key_of_subset (src : Indexed N all b) (dst : Indexed N all t)
    (fresh : Fresh N ops all) (cert : Certified (Registered N all) (broadcasts N all) b)
    (cover : ∀ q ∈ t.resolve, q ∈ b.resolve) (hx : t.key x = some p) :
    b.key x = some p :=
  key_of_subset_of_separated src dst fresh.separated cert cover hx

theorem reverse_subset_of_separated (src : Indexed N all b) (dst : Indexed N all t)
    (fresh : SeparatedKeys N ops all) (cert : Certified (Registered N all) (broadcasts N all) b)
    (keep : ∀ x, b.Member x → t.Member x) (cover : ∀ q ∈ t.resolve, q ∈ b.resolve) :
    ∀ q ∈ b.resolve, q ∈ t.resolve := by
  intro q hq
  obtain ⟨x, p, hx, path⟩ := src.down hq
  obtain ⟨z, hz⟩ := keep x ⟨p, hx⟩
  have eq := Option.some.inj (hx.symm.trans (src.key_of_subset_of_separated dst fresh cert cover hz))
  subst z
  obtain ⟨r, hr, reach⟩ := dst.up hz
  have same := src.unique_target_of_separated fresh cert (src.owner _ _ hx) hq (cover _ hr) path reach
  exact same.symm ▸ hr

theorem reverse_subset (src : Indexed N all b) (dst : Indexed N all t)
    (fresh : Fresh N ops all) (cert : Certified (Registered N all) (broadcasts N all) b)
    (keep : ∀ x, b.Member x → t.Member x) (cover : ∀ q ∈ t.resolve, q ∈ b.resolve) :
    ∀ q ∈ b.resolve, q ∈ t.resolve :=
  reverse_subset_of_separated src dst fresh.separated cert keep cover

end Indexed
end Proofs.BeeKEM.Security
