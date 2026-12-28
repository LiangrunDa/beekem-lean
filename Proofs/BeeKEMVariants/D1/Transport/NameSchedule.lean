module

public import Proofs.BeeKEMVariants.D1.Transport.NameMeaning

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName

open Security Boundary

variable {U Sig : Type} {g : History U} {sign : Head.Sign U Sig}
  {cert : U → Archive U Sig} {hs : List (Head.Decode.Header U)}
  {st : Ledger.State U} {y : U} {i : ℕ} {db out : Cache U}
  {ps : Archive U Sig} {rs : List Head.Link} {s : View}

def message : Packet U Sig → Option (Name U)
  | .real h => some h.name
  | .aux _ => none

def visible (xs : List (Packet U Sig)) : List (Name U) := xs.filterMap message

theorem visible_append (xs ys : List (Packet U Sig)) :
    visible (xs ++ ys) = visible xs ++ visible ys := List.filterMap_append

def Attached (db : Cache U) (y : U) (n : ℕ) :=
  ∀ k < n, Known db (.inr (y, k))

theorem Attached.succ {n : ℕ} (old : Attached db y n) (le : Earlier db out)
    (new : Known out (.inr (y, n))) : Attached out y (n + 1) := by
  intro k hk
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | lt
  · exact new
  · exact le.known (old k lt)

variable [DecidableEq U]

def Installed (st : Ledger.State U) (db : Cache U) (s : View) :=
  ∀ i ∈ s, Known db (.inl (address st i))

theorem Installed.later (old : Installed st db s) (le : Earlier db out) : Installed st out s :=
  fun j hj ↦ le.known (old j hj)

theorem references_ready {n : ℕ} (safe : ∀ r ∈ rs, InScope s n r)
    (haveReal : Installed st db s) (haveAux : Attached db y n) :
    ∀ k ∈ (links (address st) rs).map (ptr y), Known db k := by
  intro k hk
  obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hk
  obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
  cases p with
  | real j => exact haveReal j (safe _ inside)
  | note n => exact haveAux n (safe _ inside)

theorem just_one {pool : Packet U Sig → Prop} {p : Packet U Sig}
    (issued : pool p) (ok : Ready db p) : Path pool db [p] (store db p) :=
  .cons issued (receive_iff.mpr ⟨ok, rfl⟩) (.nil _)

theorem attach (hs : List (Head.Decode.Header U)) (valid : Signed sign y s ps)
    (here : ∀ p ∈ ps, p ∈ cert y) (haveReal : Installed st db s) :
    ∃ xs out, Path (Pool st hs cert) db xs out ∧ visible xs = [] ∧
      Attached out y ps.length := by
  induction valid with
  | nil => exact ⟨[], db, .nil _, rfl, by simp [Attached]⟩
  | @cons old body prior many safe ih =>
    let p := signBody sign y old body
    let packet := Packet.aux (note (address st) p)
    have avail : p ∈ cert y := here _ (List.mem_cons_self ..)
    obtain ⟨xs, mid, path, hidden, cached⟩ :=
      ih (fun t ht ↦ here t (List.mem_cons_of_mem _ ht))
    by_cases hit : Known mid (.inr (y, old.length))
    · exact ⟨xs, mid, path, hidden, cached.succ (Earlier.self _) hit⟩
    have ready : Ready mid packet :=
      references_ready safe (haveReal.later path.le) cached
    have go : Path (Pool st hs cert) mid [packet] (store mid packet) :=
      just_one (.aux avail) ready
    refine ⟨xs ++ [packet], _, path.append go, ?_, cached.succ go.le (store_known ..)⟩
    rw [visible_append, hidden]
    rfl

theorem Public.load_one (ok : Public sign st hs cert) (hi : i ∈ st.hist.seen)
    (ready : Installed st db (st.hist.dag.past i)) :
    ∃ xs out, Path (Pool st hs cert) db xs out ∧ visible xs = [address st i] ∧
      Known out (.inl (address st i)) := by
  obtain ⟨h, mem, rfl⟩ := ok.covered i hi
  have src := ok.origins h mem
  obtain ⟨tail, before, eq, valid, inScope, _⟩ := src.old
  have inside : ∀ p ∈ before, p ∈ cert h.author := by
    intro p hp
    rw [eq]
    exact List.mem_append_right _ hp
  obtain ⟨xs, mid, path, hidden, aux⟩ := attach hs valid inside ready
  let packet := Packet.real (Sig := Sig) (header (address st) h)
  have load : Ready mid packet := by
    change ∀ k ∈ (links (address st) h.refs).map (ptr (address st h.number).1), Known mid k
    rw [address_author, src.author]
    exact references_ready inScope (ready.later path.le) aux
  have go : Path (Pool st hs cert) mid [packet] (store mid packet) :=
    just_one (.main mem) load
  refine ⟨xs ++ [packet], _, path.append go, ?_, store_known ..⟩
  rw [visible_append, hidden]
  rfl

theorem Public.load_many (ok : Public sign st hs cert) (ids : List ℕ)
    (all : ∀ i ∈ ids, i ∈ st.hist.seen)
    (order : ids.Pairwise fun a b ↦ b ∉ st.hist.dag.past a)
    (ready : ∀ i ∈ ids, ∀ j ∈ st.hist.dag.past i,
      j ∈ ids ∨ Known db (.inl (address st j))) :
    ∃ xs out, Path (Pool st hs cert) db xs out ∧ visible xs = ids.map (address st) ∧
      Installed st out ids.toFinset := by
  induction ids generalizing db with
  | nil => exact ⟨[], db, .nil _, rfl, by simp [Installed]⟩
  | cons i ids ih =>
    obtain ⟨notPast, pairs⟩ := List.pairwise_cons.mp order
    have first : Installed st db (st.hist.dag.past i) := by
      intro j hj
      refine (ready i (List.mem_cons_self ..) j hj).resolve_left ?_
      intro mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact st.hist.dag.not_past _ hj
      · exact notPast j tail hj
    obtain ⟨xs, mid, a, one, hit⟩ := ok.load_one (all _ (List.mem_cons_self ..)) first
    have rest : ∀ i ∈ ids, ∀ j ∈ st.hist.dag.past i,
        j ∈ ids ∨ Known mid (.inl (address st j)) := by
      intro k hk j hj
      rcases ready k (List.mem_cons_of_mem _ hk) j hj with mem | old
      · rcases List.mem_cons.mp mem with rfl | tail
        · exact .inr hit
        · exact .inl tail
      · exact .inr (a.le.known old)
    obtain ⟨ys, out, b, more, done⟩ :=
      ih (fun k hk ↦ all k (List.mem_cons_of_mem _ hk)) pairs rest
    refine ⟨xs ++ ys, out, a.append b, ?_, ?_⟩
    · rw [visible_append, one, more]
      rfl
    · intro j hj
      rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with rfl | tail
      · exact b.le.known hit
      · exact done j (List.mem_toFinset.mpr tail)

theorem Public.schedule (ok : Public sign st hs cert) {ids : List ℕ}
    (sub : s ⊆ st.hist.seen) (closed : st.hist.dag.Closed s)
    (top : Topo st.hist.dag s ids) :
    ∃ xs out, Path (Pool st hs cert) (fun _ ↦ none) xs out ∧
      visible xs = ids.map (address st) ∧ Installed st out s := by
  have m (j : ℕ) : j ∈ ids ↔ j ∈ s := by rw [← top.listed, List.mem_toFinset]
  obtain ⟨xs, out, path, vis, hit⟩ :=
    ok.load_many (db := fun _ ↦ none) ids (fun i hi ↦ sub ((m i).mp hi)) top.order
      (fun i hi j hj ↦ .inl ((m j).mpr (closed i ((m i).mp hi) hj)))
  rw [top.listed] at hit
  exact ⟨xs, out, path, vis, hit⟩

end Proofs.BeeKEM.Variants.C1.Head.LocalName
