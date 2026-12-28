module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackSignal

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Local
open Head.LocalName

def real (v : Word) := pair [true] v
def note (n : ℕ) := pair [] (unaryWord n)
def ref : Ref (Fin M) → Word
  | .inl a => real (Counts.name a)
  | .inr n => note n

def entry : Option (Name (Fin M)) → Word
  | .some a => real (Counts.name a)
  | .none => []

def pack (table : Word) (short : List Word) (n : ℕ) :=
  pair table (pair (encList encBits short) (unaryWord n))

def code (u : Hot.Local (Fin M)) :=
  pack (arr fun x ↦ entry (u.table x)) (u.short.map ref) u.serial

def empty (M : ℕ) := pack (tab M fun _ ↦ []) [] 0

def lookup (u : Word) (x : ℕ) := Fields.get (left u) x
def short (u : Word) := Fields.list (left (right u))
def serial (u : Word) := (right (right u)).length
def removed (s : Word) (x : ℕ) := decide (Fields.get (right (right (right s))) x = [true])
def clear (s : Word) := decide (left (right s) = [true])
def eligible (s : Word) := decide (left (right (right s)) = [true])
def author (s : Word) := (left (left s)).length

def patch (u s : Word) (x : ℕ) :=
  if decide (x = author s) && eligible s then real (left s)
  else if clear s || removed s x then [] else lookup u x

def select (M : ℕ) (u s : Word) (all : Bool) :=
  ((List.range M).filter fun x ↦ (all || removed s x) &&
    !(lookup u x).isEmpty).map (lookup u)

def pending (M : ℕ) (u s : Word) :=
  let basis := if clear s then [] else short u ++ select M u s false
  if eligible s then basis else real (left s) :: basis

def advance (M : ℕ) (u s : Word) :=
  let t := tab M (patch u s)
  let news := pending M u s
  if news.length ≤ 2 then pack t news (serial u) else pack t [note (serial u)] (serial u + 1)

def links (M : ℕ) (u : Word) := select M u [] true ++ short u

theorem empty_eq (M : ℕ) : empty M = code (Hot.start : Hot.Local (Fin M)) := by
  unfold empty code
  rw [tab_eq (v := fun _ : Fin M ↦ []) (by intro; rfl)]
  rfl

variable (u : Hot.Local (Fin M)) (s : Hot.Signal (Fin M)) (x : Fin M)

theorem lookup_eq : lookup (code u) x.val = entry (u.table x) := by
  rw [lookup,code,pack,left_pair,get_arr]

theorem short_eq : short (code u) = u.short.map ref := by
  rw [short,code,pack,right_pair,left_pair,Fields.list,Decoder.decode_enc]

theorem serial_eq : serial (code u) = u.serial := by
  rw [serial,code,pack,right_pair,right_pair,unaryWord_length]

theorem removed_eq : removed (Signal.code s) x.val = decide (x ∈ s.drops) := by
  simp only [removed,Signal.code,right_pair,get_arr,Signal.bit]
  cases decide (x ∈ s.drops) <;> rfl

theorem clear_eq : clear (Signal.code s) = s.clear := by
  simp only [clear,Signal.code,right_pair,left_pair,Signal.bit]
  cases s.clear <;> rfl

theorem eligible_eq : eligible (Signal.code s) = s.eligible := by
  simp only [eligible,Signal.code,right_pair,left_pair,Signal.bit]
  cases s.eligible <;> rfl

theorem author_eq : author (Signal.code s) = s.id.1.val := by
  simp only [author,Signal.code,left_pair,Counts.name,Counts.label,unaryWord_length]

theorem patch_eq : patch (code u) (Signal.code s) x.val = entry (Hot.patch u s x) := by
  rw [patch,author_eq,eligible_eq,clear_eq,removed_eq,lookup_eq]
  simp only [Signal.code,left_pair,Hot.patch,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,Fin.val_inj]
  split_ifs <;> rfl

theorem select_eq (t : Word) (all : Bool) (S : Finset (Fin M))
    (good : ∀ x : Fin M, x ∈ S ↔ (all || removed t x.val) = true ∧ (u.table x).isSome = true) :
    select M (code u) t all = S.sort.map (fun x ↦ entry (u.table x)) := by
  have key (x : Fin M) : (!(lookup (code u) x.val).isEmpty) = (u.table x).isSome := by
    rw [lookup_eq]
    cases u.table x <;> rfl
  have order : (List.range M).filter (fun x ↦ (all || removed t x) &&
      !(lookup (code u) x).isEmpty) = S.sort.map Fin.val := by
    apply List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _)
    · rw [List.pairwise_map]
      exact (Finset.sortedLT_sort _).pairwise
    intro i
    rw [List.mem_filter,List.mem_range,List.mem_map]
    constructor
    · rintro ⟨le,test⟩
      exact ⟨⟨i,le⟩,(Finset.mem_sort _).mpr ((good _).mpr
        ((Bool.and_eq_true _ _).mp (by rw [← key]; exact test))),rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x.isLt,by rw [key,Bool.and_eq_true]; exact (good x).mp ((Finset.mem_sort _).mp hx)⟩
  rw [select,order,List.map_map]
  exact List.map_congr_left (fun i _ ↦ lookup_eq _ i)

theorem moved_eq : select M (code u) (Signal.code s) false = (Hot.moved u s).map ref := by
  let gone := s.drops.filter fun x ↦ (u.table x).isSome
  rw [select_eq u _ _ gone (fun x ↦ by simp [gone,removed_eq]),Hot.moved,List.map_map]
  apply List.map_congr_left
  intro x hx
  have present : (u.table x).isSome := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).2
  cases h : u.table x with
  | none => simp [h] at present
  | some a => simp only [Function.comp_apply,h,Option.getD_some,entry,ref]

theorem pending_eq : pending M (code u) (Signal.code s) = (Hot.pending u s).map ref := by
  rw [pending,clear_eq,eligible_eq,short_eq,moved_eq]
  simp only [Signal.code,left_pair,Hot.pending]
  split_ifs <;> simp only [List.map_nil,List.map_cons,List.map_append,ref]

def token : Hot.Authorize (Fin M) Unit := fun _ _ _ ↦ ()

theorem advance_eq (y : Fin M) :
    advance M (code u) (Signal.code s) = code (Hot.advance token y u s).1 := by
  rw [advance,pending_eq,serial_eq,tab_eq (v := fun x : Fin M ↦ entry (Hot.patch u s x))
    (patch_eq u s)]
  simp only [List.length_map,Hot.advance]
  split <;> rfl

theorem links_eq (f : ℕ → Name (Fin M)) (q : Head.State (Fin M) Unit) :
    links M (code (Hot.project f q)) = (Head.LocalName.links f q.top.wire).map ref := by
  have good (x : Fin M) : x ∈ q.top.keys ↔
      (true || removed [] x.val) = true ∧ ((Hot.project f q).table x).isSome = true := by
    by_cases h : x ∈ q.top.keys <;> simp [Hot.project,Head.Frame.pick,h]
  rw [links,select_eq _ _ _ q.top.keys good,short_eq,Head.Frame.wire,Head.LocalName.links,
    List.map_append,List.map_append]
  apply congrArg (· ++ _)
  rw [Head.Frame.rows,List.map_map,List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,Hot.project,Head.Frame.pick,ite_eq_left ((Finset.mem_sort _).mp hx),
    Option.map_some,entry,link,ref]

end Local

end BeeKEMVariants.Dynamic.Feedback
