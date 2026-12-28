module

public import Proofs.BeeKEMVariants.D1.Transport.HeadDecode

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName

abbrev Name (U : Type) := U × ℕ
abbrev Ref (U : Type) := Sum (Name U) ℕ

structure Header (U : Type) where
  name : Name U
  refs : List (Ref U)

structure Note (U Sig : Type) where
  signer : U
  seq : ℕ
  body : List (Ref U)
  tag : Sig

variable {U Sig : Type}

def link (f : ℕ → Name U) : Head.Link → Ref U
  | .real i => .inl (f i)
  | .note k => .inr k

def links (f : ℕ → Name U) (rs : List Head.Link) : List (Ref U) :=
  rs.map (link f)

def header (f : ℕ → Name U) (h : Head.Decode.Header U) : Header U :=
  ⟨f h.number, links f h.refs⟩

def note (f : ℕ → Name U) (p : Head.Note U Sig) : Note U Sig :=
  ⟨p.signer, p.seq, links f p.body, p.tag⟩

@[simp] theorem length_links (f : ℕ → Name U) (rs : List Head.Link) :
    (links f rs).length = rs.length := List.length_map (link f)

@[simp] theorem length_header (f : ℕ → Name U) (h : Head.Decode.Header U) :
    (header f h).refs.length = h.refs.length := length_links f h.refs

@[simp] theorem length_note (f : ℕ → Name U) (p : Head.Note U Sig) :
    (note f p).body.length = p.body.length := length_links f p.body

variable [DecidableEq U]

def key (g : History U) (creator : U) (i : ℕ) : Name U :=
  let u := (g.event i).author
  (u, History.countOf g.event (g.dag.past i) creator u + 1)

def byHistory (g : History U) (creator : U) (h : Head.Decode.Header U) : Header U :=
  header (key g creator) h

end Proofs.BeeKEM.Variants.C1.Head.LocalName
