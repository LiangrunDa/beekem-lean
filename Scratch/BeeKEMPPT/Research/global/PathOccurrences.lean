import Scratch.BeeKEMPPT.Research.global.PathOwners
import Scratch.BeeKEMPPT.Research.global.GreedyPool

namespace Proofs.BeeKEM.Security.PathOwners
open Live Live.Wide Live.Wide.Origin
variable {P : Suite} {m q h c : ℕ} {hh : 0 < h}
  {v : BeeKEM.Sample (User m) P} {z : Draw P m q h}
  {a b : User m} {d : Address m q h} {p : P.PK}
  {t : Tree (User m) P}

def PlaceOwner (v : BeeKEM.Sample (User m) P) (c : Nat)
    (a : User m) (d : Address m q h) : Prop :=
  d = Live.Wide.init a ∨ ∃ i ∈ v.net.dag.past c, (v.net.msg i).Rotates a ∧
    ∃ j, d = focus (Repeated.slot q i) j

theorem PlaceOwner.unique (alloc : Allocated hh z v) (mem : c ∈ v.seen)
    (ha : PlaceOwner v c a d) (hb : PlaceOwner v c b d) : a = b := by
  rcases ha with rfl|⟨i,hi,ra,l,rfl⟩ <;> rcases hb with eq|⟨j,hj,rb,k,eq⟩
  · exact Sum.inl.inj eq
  · contradiction
  · contradiction
  obtain rfl := alloc.bound.same (v.closed _ mem hi) (v.closed _ mem hj)
    (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj eq))).1
  cases msg : v.net.msg i <;> simp [msg,Message.Rotates] at ra rb
  exact ra.trans rb.symm

theorem address_of_own (alloc : Allocated hh z v) (mem : c ∈ v.seen)
    (who : Own v.net (v.net.dag.past c) p a) :
    ∃ d : Address m q h, table z d = p ∧ PlaceOwner v c a d := by
  rcases who with ⟨j,hj,e⟩ | ⟨i,hi,rot,k,spec⟩
  · refine ⟨_,(alloc.leaf _ _ _ (issued_subset _ _ (v.closed _ mem) hj) e).symm,?_⟩
    cases ent : Archive.entry v.net j with
    | none => exact .inl rfl
    | some i =>
      obtain rfl := Archive.entry_some ent
      obtain ⟨hi,add|rot⟩ := issued_succ_iff.mp hj
      · cases msg : v.net.msg i <;>
          simp [msg, Message.Adds, Archive.entry, Network.isUpdate] at ent add
      · exact .inr ⟨i,hi,rot,_,rfl⟩
  obtain ⟨d,loc,key⟩ := alloc.lookup (a := .layer i k) (p := p) ⟨v.closed c mem hi,spec⟩
  refine ⟨d,key,.inr ⟨i,hi,rot,?_⟩⟩
  simp only [place] at loc
  split at loc
  · exact ⟨_,(Option.some.inj loc).symm⟩
  contradiction

def Covers (v : BeeKEM.Sample (User m) P) (c : Nat) (z : Draw P m q h)
    (ps : List P.PK) (live : User m → Prop) : Prop :=
  ∃ ds : List (Address m q h), ds.map (table z) = ps ∧ ds.Nodup ∧
    ∀ d ∈ ds, ∃ a, PlaceOwner v c a d ∧ live a

theorem Covers.add (alloc : Allocated hh z v) (mem : c ∈ v.seen)
    {ps qs : List P.PK} {L R T : User m → Prop}
    (l : Covers v c z ps L) (r : Covers v c z qs R)
    (apart : ∀ a, L a → R a → False) (ol : ∀ a, L a → T a) (or : ∀ a, R a → T a) :
    Covers v c z (ps ++ qs) T := by
  obtain ⟨ds,hd,nd,wd⟩ := l
  obtain ⟨es,he,ne,we⟩ := r
  refine ⟨ds ++ es,by rw [List.map_append,hd,he],
    List.pairwise_append.mpr ⟨nd,ne,?_⟩,?_⟩
  · rintro d h1 _ h2 rfl
    obtain ⟨a,oa,ha⟩ := wd d h1
    obtain ⟨b,ob,hb⟩ := we d h2
    obtain rfl := PlaceOwner.unique alloc mem oa ob
    exact apart a ha hb
  · intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨a,oa,ha⟩ := wd d h1
      exact ⟨a,oa,ol a ha⟩
    obtain ⟨a,oa,ha⟩ := we d h2
    exact ⟨a,oa,or a ha⟩

theorem coverRes (alloc : Allocated hh z v) (mem : c ∈ v.seen)
    (idx : Indexed v.net (v.net.dag.past c) t)
    (cur : CurrentVersions v.net (v.net.dag.past c) t) :
    Covers v c z t.resolve (fun x => t.key x ≠ none) := by
  induction t with
  | empty | tomb => exact ⟨[],rfl,.nil,by simp⟩
  | leaf x p =>
    obtain ⟨d,key,src⟩ := address_of_own alloc mem
      (a:=x) (p:=p) (.inl (idx.owner x p (by simp [Tree.key])))
    refine ⟨[d],by simp [key,Tree.resolve],by simp,?_⟩
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨x,src,by simp [Tree.key]⟩
  | node l r w il ir =>
    have both : Covers v c z (l.resolve ++ r.resolve)
        (fun x => (Tree.node l r w).key x ≠ none) := by
      apply Covers.add alloc mem (il idx.left cur.1) (ir idx.right cur.2.1)
      · exact fun x a b => b ((idx.unique.2.2 x).resolve_left a)
      · intro x a
        cases e : l.key x <;> simp [Tree.key,e] at a ⊢
      · intro x b
        cases e : l.key x <;> simp [Tree.key,e,b]
    match w with
    | [] | _ :: _ :: _ => exact both
    | [ver] =>
      obtain ⟨x,hx,own⟩ := inside (Finset.Subset.refl _) idx cur (p:=ver.pk)
        (by simp [Tree.resolve])
      obtain ⟨d,key,src⟩ := address_of_own alloc mem own
      refine ⟨[d],by simp [key,Tree.resolve],by simp,?_⟩
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact ⟨x,src,hx⟩

theorem coverLayers (alloc : Allocated hh z v) (mem : c ∈ v.seen)
    (idx : Indexed v.net (v.net.dag.past c) t)
    (cur : CurrentVersions v.net (v.net.dag.past c) t)
    (u : User m) (js : List Nat) (nd : js.Nodup) :
    Covers v c z (js.flatMap (fun i => (siblingAt t u i).resolve))
      (fun x => ∃ i ∈ js, (siblingAt t u i).key x ≠ none) := by
  induction js with
  | nil => exact ⟨[],rfl,.nil,by simp⟩
  | cons i js ih =>
    obtain ⟨out,rem⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    apply Covers.add alloc mem
      (coverRes alloc mem (sibling_index idx u i) (cur.sibling idx.unique u i).1) (ih rem)
    · rintro x hx ⟨j,hj,key⟩
      have ne : i ≠ j := fun e => out (e.symm ▸ hj)
      exact key ((siblings idx.unique u ne x).resolve_left hx)
    · exact fun x hx => ⟨i,List.mem_cons_self,hx⟩
    · rintro x ⟨j,hj,key⟩
      exact ⟨j,List.mem_cons_of_mem _ hj,key⟩

def OldPool (q h : Nat) (c : Nat) (d : Address m q h) : Prop :=
  (∃ x, d = Live.Wide.init x) ∨
  ∃ i < Repeated.slot q c, ∃ j, d = focus i j

theorem oldAddresses (alloc : Allocated hh z v) (mem : c ∈ v.seen) (u : User m) :
    ∃ ds : List (Address m q h),
      ds.map (table z) = collected (v.net.materialize (v.net.dag.past c)) u ∧
      ds.Nodup ∧ ∀ d ∈ ds, OldPool q h c d := by
  have hh0 : v.net.Honest v.keys v.ops (v.net.dag.past c) :=
    fun i hi => v.honest i (v.closed c mem hi)
  obtain ⟨ds,hit,nd,spec⟩ := coverLayers alloc mem
    (materialize_indexed hh0 (Finset.Subset.refl _))
    (materialize_current hh0 (Finset.Subset.refl _)) u
    (List.range (v.net.materialize (v.net.dag.past c)).depth) List.nodup_range
  refine ⟨ds,hit,nd,?_⟩
  intro d hd
  obtain ⟨x,atX,_⟩ := spec d hd
  rcases atX with key | ⟨i,hi,_,j,loc⟩
  · exact .inl ⟨x,key⟩
  exact .inr ⟨_,alloc.bound.before (v.closed c mem hi) mem (v.net.dag.ranked hi),j,loc⟩

theorem greedyAddresses (alloc : Allocated hh z v) (mem : c ∈ v.seen) (u : User m)
    (pool : List (Address m q h)) (nd : pool.Nodup)
    (covers : ∀ d, OldPool q h c d → d ∈ pool) :
    let ps := collected (v.net.materialize (v.net.dag.past c)) u
    ∃ out, GreedyPool.pick (table z) pool ps = some out ∧
      out.Nodup ∧ out ⊆ pool ∧ out.map (table z) = ps := by
  obtain ⟨ds,hit,good,src⟩ := oldAddresses alloc mem u
  exact GreedyPool.from_witness _ nd good (fun d hd ↦ covers d (src d hd)) hit

def inOld (c : ℕ) : Address m q h → Bool
  | .inl _ => true
  | .inr (.inl _) => false
  | .inr (.inr (i, _)) => decide (i < Repeated.slot q c)

def oldList (m q h c : ℕ) : List (Address m q h) :=
  ((List.finRange (count m q h)).map (code m q h).symm).filter (inOld c)

theorem oldList_nd (m q h c : ℕ) : (oldList m q h c).Nodup :=
  ((List.nodup_finRange _).map (code m q h).symm.injective).filter _

theorem oldList_mem : d ∈ oldList m q h c ↔ OldPool q h c d := by
  have all : d ∈ (List.finRange (count m q h)).map (code m q h).symm :=
    List.mem_map.mpr ⟨code m q h d, List.mem_finRange _, by simp⟩
  rw [oldList, List.mem_filter, and_iff_right all]
  rcases d with x | ⟨i,j⟩ | ⟨i,j⟩ <;>
    simp [OldPool,inOld,Live.Wide.init,focus]

open IdealSecret

variable {n : ℕ} (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Live.Transform (Draw P m q h) n) (κ : ℕ) (z : Draw P m q h)
  (y : ℕ → Bits n) (w : ℕ → Bool) (B : Player P n m)
local notation "Y" => Live.Data.derivedFinal (generate m q h hh K e) f B κ w (z,y)

theorem derivedGreedy (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (mem : c ∈ (Y).seen) (u : User m) :
    let ps := collected ((Y).net.materialize ((Y).net.dag.past c)) u
    ∃ out, GreedyPool.pick (table z) (oldList m q h c) ps = some out ∧
      out.Nodup ∧ out ⊆ oldList m q h c ∧ out.map (table z) = ps :=
  greedyAddresses (Select.allocated_derived hh K e f κ z y w B limit room) mem u
    (oldList m q h c) (oldList_nd ..) (fun _ hd ↦ oldList_mem.mpr hd)

end Proofs.BeeKEM.Security.PathOwners
