/-
Kinds of administrative penalty, their terms, and to whom a kind is not applied.

A term keeps the unit the text writes: days, hours, months or years. Units are
not converted, so a term is compared with a limit only when both are written
in the same unit.
-/

namespace KupapLimits

inductive Kind where
  | community
  | useful
  | correctional
  | arrest
  | guardhouse
  | driving
  | otherRight
  | hunting
  | positions
deriving Repr, DecidableEq, BEq

inductive TimeUnit where
  | day
  | hour
  | month
  | year
deriving Repr, DecidableEq, BEq

/-- A term a sanction writes. `low = none`: the sanction writes «до …» only. -/
structure Term where
  line : Nat
  kind : Kind
  low : Option Nat
  lowUnit : TimeUnit
  high : Nat
  unit : TimeUnit
  repeated : Bool
  twice : Bool
deriving Repr, DecidableEq

/-- The term is written in unit `u` and lies between `lo` and `hi`. -/
def Term.within (t : Term) (u : TimeUnit) (lo hi : Nat) : Bool :=
  t.unit == u && t.lowUnit == u && decide (t.high ≤ hi) &&
    (match t.low with
     | none => true
     | some l => decide (lo ≤ l))

structure Sanction where
  line : Nat
  fine : Bool
  warning : Bool
  kinds : List Kind
deriving Repr, DecidableEq

/-- The ages the bars of articles 30-1, 31-1 and 32 write. -/
structure Bars where
  womanOver : Nat
  manOver : Nat
  childUnder : Nat
  adultAt : Nat
deriving Repr, DecidableEq

structure Person where
  age : Nat
  female : Bool
  pregnant : Bool
  /-- disability of the first or second group -/
  disabled : Bool
  youngestChild : Option Nat
deriving Repr, DecidableEq

/-- Articles 30-1 part 3 and 31-1 part 3: works are not imposed. -/
def worksBarred (b : Bars) (p : Person) : Bool :=
  p.disabled || p.pregnant || (p.female && decide (b.womanOver < p.age)) ||
    (!p.female && decide (b.manOver < p.age))

/-- Article 32 part 2: arrest is not applied. -/
def arrestBarred (b : Bars) (p : Person) : Bool :=
  p.pregnant || p.disabled || decide (p.age < b.adultAt) ||
    (p.female &&
      (match p.youngestChild with
       | none => false
       | some c => decide (c < b.childUnder)))

/-- A kind may not be applied to the person. Bars of other kinds are not modelled. -/
def barred (b : Bars) : Kind → Person → Bool
  | .community, p => worksBarred b p
  | .useful, p => worksBarred b p
  | .arrest, p => arrestBarred b p
  | .guardhouse, p => p.female
  | _, _ => false

/-- The sanction leaves nothing that may be applied to the person. -/
def nothingApplies (b : Bars) (s : Sanction) (p : Person) : Bool :=
  !s.fine && !s.warning && s.kinds.all (fun k => barred b k p)

/-- A sanction that sets one kind only, and neither a fine nor a warning, leaves nothing
for a person to whom that kind may not be applied. -/
theorem nothing_applies_of_sole_kind (b : Bars) (s : Sanction) (p : Person) (k : Kind)
    (hf : s.fine = false) (hw : s.warning = false) (hk : s.kinds = [k]) (hb : barred b k p = true) :
    nothingApplies b s p = true := by
  simp [nothingApplies, hf, hw, hk, hb]

/-- A sanction that sets a fine always leaves the fine. -/
theorem fine_always_applies (b : Bars) (s : Sanction) (p : Person) (hf : s.fine = true) :
    nothingApplies b s p = false := by
  simp [nothingApplies, hf]

/-- An article, or a run of articles, that a list names; `parts = []` means the whole article. -/
structure Entry where
  lo : Nat
  hi : Nat
  parts : List Nat
deriving Repr, DecidableEq

/-- An article a special part of article 38 names; `parts = []` means the whole article. -/
structure Special where
  part : Nat
  line : Nat
  code : Nat
  parts : List Nat
deriving Repr, DecidableEq

/-- The entry names everything the special part names. -/
def Entry.covers (e : Entry) (s : Special) : Bool :=
  decide (e.lo ≤ s.code) && decide (s.code ≤ e.hi) &&
    (e.parts.isEmpty || (!s.parts.isEmpty && s.parts.all (fun n => e.parts.contains n)))

/-- The entry names something the special part names. -/
def Entry.touches (e : Entry) (s : Special) : Bool :=
  decide (e.lo ≤ s.code) && decide (s.code ≤ e.hi) &&
    (e.parts.isEmpty || s.parts.isEmpty || s.parts.any (fun n => e.parts.contains n))

def listed (l : List Entry) (s : Special) : Bool := l.any (fun e => e.covers s)

def touched (l : List Entry) (s : Special) : Bool := l.any (fun e => e.touches s)

end KupapLimits
