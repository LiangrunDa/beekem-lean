module

public import Proofs.BeeKEM.Security.CommonPackSyntaxPacking
public import Proofs.BeeKEM.Security.LiveGrowingStart
public import Proofs.BeeKEM.Security.PhaseWindowRelay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation

open Live.Wave Live.Growing

variable {U : Type}

inductive Kind where
  | opening
  | ordinary
  | restore
  deriving DecidableEq

structure Row (U : Type) where
  author : U
  kind : Kind

abbrev Turn (U : Type) := U × Nat

def page (c : Turn U) : List (Row U) :=
  List.replicate c.2 ⟨c.1,.ordinary⟩ ++ [⟨c.1,.restore⟩]

def rows (a : U) (jobs : List (Turn U)) : List (Row U) :=
  ⟨a,.opening⟩ :: jobs.flatMap page

def past (e : Nat) : View := Finset.Ico 1 e

variable [DecidableEq U]

namespace Row

variable (r : Row U)

def asked : Bool := decide (r.kind ≠ .ordinary)

def leaked : Bool := decide (r.kind = .restore)

def bump (count : U → Nat) (x : U) := if x = r.author then count x + 1 else count x

def request (us : List U) (count : U → Nat) : List (Request U) :=
  let c := count r.author + 1
  (if r.leaked then [.compromise r.author] else []) ++
    ((if r.asked then Growing.request r.author c else [.update r.author]) ++
      sendTo r.author c (us.erase r.author))

def log (us : List U) (count : U → Nat) (e : Nat) : List (Query U) :=
  let c := count r.author + 1
  (if r.leaked then [.compromise r.author (past e)] else []) ++
    ((if r.asked then receipt r.author c e else [.update r.author e]) ++
      deliveries r.author c (us.erase r.author))

def used (spent : Finset (U × Nat)) (count : U → Nat) :=
  if r.asked then insert (r.author,count r.author + 1) spent else spent

end Row

def requests (us : List U) (count : U → Nat) : List (Row U) → List (Request U)
  | [] => []
  | r :: rs => r.request us count ++ requests us (r.bump count) rs

def history (us : List U) (count : U → Nat) (e : Nat) : List (Row U) → List (Query U)
  | [] => []
  | r :: rs => r.log us count e ++ history us (r.bump count) (e+1) rs

def initial (a : U) (n : Nat) (x : U) := if x = a then n+1 else 0

def program (a : U) (guests : List U) (jobs : List (Turn U)) :=
  Wave.setup a guests ++ requests (a :: guests) (initial a guests.length) (rows a jobs)

def invitations (a : U) : List U → List (Query U)
  | [] => [.create a 0]
  | x :: xs => invitations a xs ++ addedLog a x (xs.length+1) (x :: xs)

def trace (a : U) (guests : List U) (jobs : List (Turn U)) :=
  invitations a guests ++ history (a :: guests) (initial a guests.length)
    (guests.length+1) (rows a jobs)

def Listed (us : List U) (jobs : List (Turn U)) := ∀ c ∈ jobs, c.1 ∈ us

omit [DecidableEq U] in
theorem listed_rows {a : U} {xs : List U} {jobs : List (Turn U)} (ok : Listed (a :: xs) jobs)
    (r : Row U) (hr : r ∈ rows a jobs) : r.author ∈ a :: xs := by
  rcases List.mem_cons.mp hr with rfl | h
  · exact List.mem_cons_self
  obtain ⟨c,mem,inside⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp inside with early | late
  · rw [(List.mem_replicate.mp early).2]
    exact ok c mem
  rw [List.mem_singleton.mp late]
  exact ok c mem

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation
