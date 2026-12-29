import Mathlib

/-!
# Long induced cycles of the king graph on square boards

Cells are pairs of integers; two different cells are neighbors if both coordinates differ by at
most 1. The file contains one induced cycle of length 82 on the board of side 13 and one of
length 95 on the board of side 14, the step that surrounds an induced cycle on the board of side
`n` by a new ring of width 2 and so gives an induced cycle on the board of side `n + 4`, and the
lower bounds for the greatest length `a n` of an induced cycle that follow from them.
-/

namespace KingCycles

/-! ### Definitions -/

/-- Two different cells are neighbors if both coordinates differ by at most 1. -/
def King (p q : ℤ × ℤ) : Prop := p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

/-- The board of side `n`: the cells `(x, y)` with `0 ≤ x, y ≤ n - 1`. -/
def board (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (0 : ℤ) ((n : ℤ) - 1) ×ˢ Finset.Icc (0 : ℤ) ((n : ℤ) - 1)

/-- `C` is the set of the cells of an induced cycle on the board of side `n`: its cells can be
numbered by the integers modulo some `L ≥ 3` such that two of them are neighbors if and only if
their numbers are consecutive modulo `L`. -/
def IsInducedCycle (n : ℕ) (C : Finset (ℤ × ℤ)) : Prop :=
  C ⊆ board n ∧ ∃ L : ℕ, 3 ≤ L ∧ ∃ f : ZMod L → ℤ × ℤ, Function.Injective f ∧
    (∀ c, c ∈ C ↔ ∃ i, f i = c) ∧ ∀ i j, King (f i) (f j) ↔ (j = i + 1 ∨ i = j + 1)

/-- The greatest number of cells of an induced cycle on the board of side `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {L : ℕ | ∃ C : Finset (ℤ × ℤ), IsInducedCycle n C ∧ C.card = L}

/-- The level of a cell of the board of side `n`: its distance to the border. -/
def level (n : ℕ) (p : ℤ × ℤ) : ℤ :=
  min (min p.1 p.2) (min ((n : ℤ) - 1 - p.1) ((n : ℤ) - 1 - p.2))

/-- The D-ring: all cells of level 0 except the four corner cells and (2,0), (3,0), (4,0),
together with (2,1) and (4,1). -/
def dring (n : ℕ) : Finset (ℤ × ℤ) :=
  ((board n).filter fun p => level n p = 0 ∧ p ∉ ({(0, 0), (0, (n : ℤ) - 1), ((n : ℤ) - 1, 0),
    ((n : ℤ) - 1, (n : ℤ) - 1), (2, 0), (3, 0), (4, 0)} : Finset (ℤ × ℤ))) ∪ {(2, 1), (4, 1)}

/-- The cells of `C` of the levels 0 and 1. -/
def outer (n : ℕ) (C : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := C.filter fun p => level n p ≤ 1

/-- The corner condition of the frame step. -/
def Corner (C : Finset (ℤ × ℤ)) : Prop :=
  (1, 0) ∈ C ∧ (0, 1) ∈ C ∧ (2, 1) ∈ C ∧ (3, 0) ∉ C ∧ (3, 1) ∉ C

/-- From the coordinates of the inner board to those of the whole board. -/
def shift (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 2, p.2 + 2)

/-- The result of the frame step: in `C` the cell (1,0) is replaced by (0,0) and (2,0), the set
is moved to the inner board of the board of side `n + 4`, and the D-ring of that board is
added. -/
def frameExt (n : ℕ) (C : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  dring (n + 4) ∪ (insert (0, 0) (insert (2, 0) (C.erase (1, 0)))).image shift

/-- The cells of the cycle of side 13 in cyclic order. -/
def c13 : List (ℤ × ℤ) :=
  [(1, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 10),
   (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10), (10, 9), (10, 8), (10, 7), (10, 6),
   (10, 5), (10, 4), (10, 3), (9, 2), (8, 3), (7, 2), (6, 3), (6, 4), (7, 5), (8, 6), (8, 7),
   (7, 8), (6, 8), (5, 8), (4, 7), (5, 6), (4, 5), (4, 4), (4, 3), (4, 2), (4, 1), (5, 0),
   (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 1), (12, 2), (12, 3), (12, 4), (12, 5),
   (12, 6), (12, 7), (12, 8), (12, 9), (12, 10), (12, 11), (11, 12), (10, 12), (9, 12), (8, 12),
   (7, 12), (6, 12), (5, 12), (4, 12), (3, 12), (2, 12), (1, 12), (0, 11), (0, 10), (0, 9),
   (0, 8), (0, 7), (0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1)]

/-- The cells of the cycle of side 14 in cyclic order. -/
def c14 : List (ℤ × ℤ) :=
  [(1, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10),
   (3, 11), (4, 11), (5, 11), (6, 11), (7, 11), (8, 11), (9, 11), (10, 11), (11, 10), (11, 9),
   (11, 8), (11, 7), (11, 6), (11, 5), (11, 4), (11, 3), (10, 2), (9, 3), (8, 3), (7, 2), (6, 3),
   (6, 4), (6, 5), (6, 6), (7, 7), (8, 6), (9, 7), (9, 8), (8, 9), (7, 9), (6, 9), (5, 9),
   (4, 8), (4, 7), (4, 6), (4, 5), (4, 4), (4, 3), (4, 2), (4, 1), (5, 0), (6, 0), (7, 0),
   (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 1), (13, 2), (13, 3), (13, 4), (13, 5),
   (13, 6), (13, 7), (13, 8), (13, 9), (13, 10), (13, 11), (13, 12), (12, 13), (11, 13),
   (10, 13), (9, 13), (8, 13), (7, 13), (6, 13), (5, 13), (4, 13), (3, 13), (2, 13), (1, 13),
   (0, 12), (0, 11), (0, 10), (0, 9), (0, 8), (0, 7), (0, 6), (0, 5), (0, 4), (0, 3), (0, 2),
   (0, 1)]

/-! ### Arithmetic form of the definitions -/

/-- Both coordinates differ by at most 1. -/
def Near (p q : ℤ × ℤ) : Prop :=
  p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1

instance (p q : ℤ × ℤ) : Decidable (Near p q) := by unfold Near; infer_instance

theorem king_iff (p q : ℤ × ℤ) : King p q ↔ (Near p q ∧ (p.1 ≠ q.1 ∨ p.2 ≠ q.2)) := by
  unfold King Near
  rw [abs_le, abs_le, Ne, Prod.ext_iff, not_and_or]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨by omega, h⟩
  · rintro ⟨h1, h⟩
    exact ⟨h, by omega, by omega⟩

instance (p q : ℤ × ℤ) : Decidable (King p q) := decidable_of_iff' _ (king_iff p q)

theorem mem_board {n : ℕ} {p : ℤ × ℤ} :
    p ∈ board n ↔ (0 ≤ p.1 ∧ p.1 < n) ∧ (0 ≤ p.2 ∧ p.2 < n) := by
  unfold board
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- The working form of an induced cycle with the corner condition: the cells are `f 0, ...,
f (L - 1)` in cyclic order, starting with (1,0), (2,1) and ending with (0,1). -/
structure NF (n L : ℕ) (f : ℕ → ℤ × ℤ) : Prop where
  hL : 4 ≤ L
  bd : ∀ i < L, (0 ≤ (f i).1 ∧ (f i).1 < n) ∧ (0 ≤ (f i).2 ∧ (f i).2 < n)
  adj : ∀ j < L, ∀ i < j, (j = i + 1 ∨ (i = 0 ∧ j + 1 = L)) →
    Near (f i) (f j) ∧ ((f i).1 ≠ (f j).1 ∨ (f i).2 ≠ (f j).2)
  non : ∀ j < L, ∀ i < j, ¬ (j = i + 1 ∨ (i = 0 ∧ j + 1 = L)) → ¬ Near (f i) (f j)
  f0 : f 0 = (1, 0)
  f1 : f 1 = (2, 1)
  fl : f (L - 1) = (0, 1)
  c30 : ∀ i < L, ¬ ((f i).1 = 3 ∧ (f i).2 = 0)
  c31 : ∀ i < L, ¬ ((f i).1 = 3 ∧ (f i).2 = 1)

/-- Consecutive elements of `ZMod L`, in terms of the representatives below `L`. -/
theorem cyc_iff {L : ℕ} (_hL : 3 ≤ L) {a b : ℕ} (ha : a < L) (hb : b < L) :
    ((b : ZMod L) = (a : ZMod L) + 1 ∨ (a : ZMod L) = (b : ZMod L) + 1) ↔
      (b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b + 1 = L) ∨ (b = 0 ∧ a + 1 = L)) := by
  have key : ∀ a b : ℕ, a < L → b < L →
      ((b : ZMod L) = (a : ZMod L) + 1 ↔ (b = a + 1 ∨ (b = 0 ∧ a + 1 = L))) := by
    intro a b ha hb
    have : ((a : ZMod L) + 1) = ((a + 1 : ℕ) : ZMod L) := by push_cast; ring
    rw [this, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb]
    rcases Nat.lt_or_ge (a + 1) L with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · have h' : a + 1 = L := by omega
      rw [h', Nat.mod_self]; omega
  rw [key a b ha hb, key b a hb ha]
  tauto

/-- The set of the first `L` values of `f`. -/
def cells (f : ℕ → ℤ × ℤ) (L : ℕ) : Finset (ℤ × ℤ) := (Finset.range L).image f

theorem mem_cells {f : ℕ → ℤ × ℤ} {L : ℕ} {c : ℤ × ℤ} : c ∈ cells f L ↔ ∃ i < L, f i = c := by
  simp [cells]

theorem NF.ne {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : NF n L f) {i j : ℕ} (hij : i < j) (hj : j < L) :
    f i ≠ f j := by
  intro e
  by_cases hc : j = i + 1 ∨ (i = 0 ∧ j + 1 = L)
  · have := (h.adj j hj i hij hc).2
    rw [e] at this
    omega
  · have := h.non j hj i hij hc
    rw [e] at this
    exact this (by unfold Near; omega)

theorem NF.inj {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : NF n L f) {i j : ℕ} (hi : i < L) (hj : j < L)
    (e : f i = f j) : i = j := by
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · exact absurd e (h.ne h' hj)
  · exact h'
  · exact absurd e.symm (h.ne h' hi)

theorem king_symm {p q : ℤ × ℤ} : King p q ↔ King q p := by
  rw [king_iff, king_iff]; unfold Near; omega

theorem NF.king {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : NF n L f) {i j : ℕ} (hi : i < L) (hj : j < L) :
    King (f i) (f j) ↔
      (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = L) ∨ (j = 0 ∧ i + 1 = L)) := by
  have hL := h.hL
  have key : ∀ i j : ℕ, i < j → j < L →
      (King (f i) (f j) ↔ (j = i + 1 ∨ (i = 0 ∧ j + 1 = L))) := by
    intro i j hij hj
    rw [king_iff]
    constructor
    · intro hh
      by_contra hc
      exact h.non j hj i hij hc hh.1
    · exact h.adj j hj i hij
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · rw [key i j h' hj]; omega
  · subst h'
    constructor
    · intro hh; exact absurd rfl hh.1
    · intro hh; omega
  · rw [king_symm, key j i h' hi]; omega

theorem NF.cycle {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : NF n L f) :
    IsInducedCycle n (cells f L) ∧ (cells f L).card = L ∧ Corner (cells f L) := by
  have hL := h.hL
  have : NeZero L := ⟨by omega⟩
  refine ⟨⟨?_, L, by omega, fun i => f i.val, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_cells.1 hc
    exact mem_board.2 (h.bd i hi)
  · intro i j e
    exact ZMod.val_injective L (h.inj (ZMod.val_lt i) (ZMod.val_lt j) e)
  · intro c
    rw [mem_cells]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(i : ZMod L), by dsimp only; rw [ZMod.val_natCast_of_lt hi]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, ZMod.val_lt i, rfl⟩
  · intro i j
    dsimp only
    rw [h.king (ZMod.val_lt i) (ZMod.val_lt j),
      ← cyc_iff (by omega) (ZMod.val_lt i) (ZMod.val_lt j), ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  · unfold cells
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    exact h.inj (by simpa using hi) (by simpa using hj) e
  · refine ⟨mem_cells.2 ⟨0, by omega, h.f0⟩, mem_cells.2 ⟨L - 1, by omega, h.fl⟩,
      mem_cells.2 ⟨1, by omega, h.f1⟩, ?_, ?_⟩
    · intro hc
      obtain ⟨i, hi, e⟩ := mem_cells.1 hc
      exact h.c30 i hi (by rw [e]; exact ⟨rfl, rfl⟩)
    · intro hc
      obtain ⟨i, hi, e⟩ := mem_cells.1 hc
      exact h.c31 i hi (by rw [e]; exact ⟨rfl, rfl⟩)

theorem nf_of_cycle {n : ℕ} {C : Finset (ℤ × ℤ)} (h : IsInducedCycle n C) (hc : Corner C) :
    ∃ L f, NF n L f ∧ C = cells f L := by
  obtain ⟨hB, L, hL, f, inj, mem, adj⟩ := h
  obtain ⟨c10, c01, c21, c30, c31⟩ := hc
  have : NeZero L := ⟨by omega⟩
  obtain ⟨a, ha⟩ := (mem _).1 c10
  obtain ⟨b, hb⟩ := (mem _).1 c01
  obtain ⟨c, hc⟩ := (mem _).1 c21
  have hab := (adj a b).1 (by rw [ha, hb]; decide)
  have hac := (adj a c).1 (by rw [ha, hc]; decide)
  have hbc : ¬ (c = b + 1 ∨ b = c + 1) := by
    intro hh
    have := (adj b c).2 hh
    rw [hb, hc] at this
    revert this
    decide
  have hne : b ≠ c := by
    intro e
    rw [e, hc] at hb
    revert hb
    decide
  obtain ⟨ε, hε, hcε, hbε⟩ : ∃ ε : ZMod L, (ε = 1 ∨ ε = -1) ∧ c = a + ε ∧ b = a - ε := by
    rcases hab with h1 | h1 <;> rcases hac with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨-1, Or.inr rfl, by rw [h2]; ring, by rw [h1]; ring⟩
    · exact ⟨1, Or.inl rfl, h2, by rw [h1]; ring⟩
    · exact absurd (add_right_cancel (h1.symm.trans h2)) hne
  have hεε : ε * ε = 1 := by rcases hε with e | e <;> rw [e] <;> ring
  have hL4 : 4 ≤ L := by
    by_contra hlt
    have h3 : L = 3 := by omega
    subst h3
    apply hbc
    have h30 : (3 : ZMod 3) = 0 := by decide
    rcases hε with e | e
    · right; rw [hbε, hcε, e]; linear_combination -h30
    · left; rw [hbε, hcε, e]; linear_combination -h30
  have K : ∀ i j : ℕ, i < L → j < L → (King (f (a + ε * i)) (f (a + ε * j)) ↔
      (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = L) ∨ (j = 0 ∧ i + 1 = L))) := by
    intro i j hi hj
    rw [adj, ← cyc_iff hL hi hj]
    rcases hε with e | e
    · rw [e]
      constructor
      · rintro (h | h)
        · left; linear_combination h
        · right; linear_combination h
      · rintro (h | h)
        · left; linear_combination h
        · right; linear_combination h
    · rw [e]
      constructor
      · rintro (h | h)
        · right; linear_combination h
        · left; linear_combination h
      · rintro (h | h)
        · right; linear_combination h
        · left; linear_combination h
  have I : ∀ i j : ℕ, i < j → j < L → f (a + ε * i) ≠ f (a + ε * j) := by
    intro i j hij hj e
    have e1 := add_left_cancel (inj e)
    have e2 : (i : ZMod L) = (j : ZMod L) := by
      linear_combination ε * e1 - ((i : ZMod L) - j) * hεε
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (hij.trans hj)] at e2
    omega
  have M : ∀ i : ℕ, f (a + ε * i) ∈ C := fun i => (mem _).2 ⟨_, rfl⟩
  refine ⟨L, fun k => f (a + ε * k), ⟨hL4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i _
    exact mem_board.1 (hB (M i))
  · intro j hj i hij hh
    exact (king_iff _ _).1 ((K i j (hij.trans hj) hj).2 (by omega))
  · intro j hj i hij hh hN
    have : King (f (a + ε * i)) (f (a + ε * j)) := by
      rw [king_iff]
      refine ⟨hN, ?_⟩
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact I i j hij hj (Prod.ext hcon.1 hcon.2)
    have := (K i j (hij.trans hj) hj).1 this
    omega
  · rw [← ha]; congr 1; push_cast; ring
  · rw [← hc, hcε]; congr 1; push_cast; ring
  · rw [← hb, hbε]; congr 1
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
  · intro i _ hh
    have e : f (a + ε * i) = (3, 0) := Prod.ext hh.1 hh.2
    exact c30 (e ▸ M i)
  · intro i _ hh
    have e : f (a + ε * i) = (3, 1) := Prod.ext hh.1 hh.2
    exact c31 (e ▸ M i)
  · ext x
    rw [mem, mem_cells]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨(ε * (i - a)).val, ZMod.val_lt _, ?_⟩
      rw [ZMod.natCast_zmod_val]
      congr 1
      linear_combination (i - a) * hεε
    · rintro ⟨i, _, rfl⟩
      exact ⟨_, rfl⟩

/-! ### The new cycle, cell by cell -/

/-- The part of the D-ring of side `n + 4` from (4,1) round the board to (0,1). -/
def ring (n : ℕ) (k : ℕ) : ℤ × ℤ :=
  if k = 0 then (4, 1)
  else if k ≤ n - 2 then (4 + k, 0)
  else if k ≤ 2 * n then ((n : ℤ) + 3, (k : ℤ) - n + 2)
  else if k ≤ 3 * n + 2 then (3 * (n : ℤ) + 3 - k, (n : ℤ) + 3)
  else (0, 4 * (n : ℤ) + 5 - k)

theorem ring_cases {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (_hk : k ≤ 4 * n + 4) :
    (k = 0 ∧ ring n k = (4, 1)) ∨
    (1 ≤ k ∧ k + 2 ≤ n ∧ ring n k = (4 + (k : ℤ), 0)) ∨
    (n ≤ k + 1 ∧ k ≤ 2 * n ∧ ring n k = ((n : ℤ) + 3, (k : ℤ) - n + 2)) ∨
    (2 * n + 1 ≤ k ∧ k ≤ 3 * n + 2 ∧ ring n k = (3 * (n : ℤ) + 3 - k, (n : ℤ) + 3)) ∨
    (3 * n + 3 ≤ k ∧ ring n k = (0, 4 * (n : ℤ) + 5 - k)) := by
  unfold ring
  split_ifs with h1 h2 h3 h4
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))

theorem ring_ring {n : ℕ} (hn : 3 ≤ n) {i j : ℕ} (hij : i < j) (hj : j ≤ 4 * n + 4) :
    (j = i + 1 → Near (ring n i) (ring n j) ∧
      ((ring n i).1 ≠ (ring n j).1 ∨ (ring n i).2 ≠ (ring n j).2)) ∧
    (j ≠ i + 1 → ¬ Near (ring n i) (ring n j)) := by
  unfold Near
  rcases ring_cases hn (show i ≤ 4 * n + 4 by omega) with
    ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;>
  rcases ring_cases hn hj with
    ⟨g, e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, e'⟩ <;>
  rw [e, e'] <;> dsimp only <;> constructor <;> omega

/-- The new cycle, written in the coordinates of the larger board. -/
def ext (n L : ℕ) (f : ℕ → ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  if k = 0 then (1, 0) else if k = 1 then (2, 1) else if k = 2 then (2, 2)
  else if k ≤ L + 1 then ((f (L + 2 - k)).1 + 2, (f (L + 2 - k)).2 + 2)
  else if k = L + 2 then (4, 2) else ring n (k - (L + 3))

theorem ext_cases (n L : ℕ) (f : ℕ → ℤ × ℤ) (_hL : 4 ≤ L) {k : ℕ} (hk : k < L + 4 * n + 8) :
    (k = 0 ∧ ext n L f k = (1, 0)) ∨ (k = 1 ∧ ext n L f k = (2, 1)) ∨
    (k = 2 ∧ ext n L f k = (2, 2)) ∨
    (∃ m, 1 ≤ m ∧ m < L ∧ k + m = L + 2 ∧ ext n L f k = ((f m).1 + 2, (f m).2 + 2)) ∨
    (k = L + 2 ∧ ext n L f k = (4, 2)) ∨
    (∃ m, m ≤ 4 * n + 4 ∧ k = L + 3 + m ∧ ext n L f k = ring n m) := by
  unfold ext
  split_ifs with h0 h1 h2 h3 h4
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨L + 2 - k, by omega, by omega, by omega, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k - (L + 3), by omega, by omega, rfl⟩))))

theorem NF.near0 {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : NF n L f) {i : ℕ} (h1 : 1 ≤ i) (hi : i < L)
    (hx : (f i).1 ≤ 2) (hy : (f i).2 ≤ 1) : i = 1 ∨ i + 1 = L := by
  by_contra hc
  have hn := h.non i hi 0 (by omega) (by omega)
  have hb := h.bd i hi
  apply hn
  rw [h.f0]
  unfold Near
  dsimp only
  omega

/-- The cell at a place other than the first is near (0,0) only at the last place. -/
theorem NF.near00 {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : NF n L f) {i : ℕ} (h1 : 1 ≤ i) (hi : i < L)
    (hx : (f i).1 ≤ 1) (hy : (f i).2 ≤ 1) : i + 1 = L := by
  rcases h.near0 h1 hi (by omega) hy with h' | h'
  · subst h'; rw [h.f1] at hx; dsimp only at hx; omega
  · exact h'

/-- The cell at a place other than the first is near (2,0) only at the second place. -/
theorem NF.near20 {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : NF n L f) {i : ℕ} (h1 : 1 ≤ i) (hi : i < L)
    (hx0 : 1 ≤ (f i).1) (hx : (f i).1 ≤ 3) (hy : (f i).2 ≤ 1) : i = 1 := by
  have h30 := h.c30 i hi
  have h31 := h.c31 i hi
  have hb := h.bd i hi
  rcases h.near0 h1 hi (by omega) hy with h' | h'
  · exact h'
  · have : f i = (0, 1) := by rw [← h.fl]; congr 1; omega
    rw [this] at hx0; dsimp only at hx0; omega

theorem NF.three_le {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : NF n L f) : 3 ≤ n := by
  have := h.bd 1 (by have := h.hL; omega)
  rw [h.f1] at this
  dsimp only at this
  omega

theorem NF.pair {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : NF n L f) {i j : ℕ} (hij : i < j)
    (hj : j < L + 4 * n + 8) :
    ((j = i + 1 ∨ (i = 0 ∧ j + 1 = L + 4 * n + 8)) → Near (ext n L f i) (ext n L f j) ∧
      ((ext n L f i).1 ≠ (ext n L f j).1 ∨ (ext n L f i).2 ≠ (ext n L f j).2)) ∧
    (¬ (j = i + 1 ∨ (i = 0 ∧ j + 1 = L + 4 * n + 8)) →
      ¬ Near (ext n L f i) (ext n L f j)) := by
  have hL := h.hL
  have hn := h.three_le
  have h1 := h.f1
  have hl := h.fl
  rcases ext_cases n L f hL (show i < L + 4 * n + 8 by omega) with
    ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩ | ⟨m, a1, a2, a3, e⟩ | ⟨a, e⟩ | ⟨m, a1, a2, e⟩ <;>
  rcases ext_cases n L f hL hj with
    ⟨b, e'⟩ | ⟨b, e'⟩ | ⟨b, e'⟩ | ⟨m', b1, b2, b3, e'⟩ | ⟨b, e'⟩ | ⟨m', b1, b2, e'⟩ <;>
  try first
  | (exfalso; omega)
  | (rw [e, e']; unfold Near; dsimp only; constructor <;> omega)
  -- a fixed cell or an inner cell against an inner cell or a ring cell
  · -- (1,0), inner
    have hb := h.bd m' b2
    rw [e, e']; unfold Near; dsimp only; constructor <;> omega
  · -- (1,0), ring
    rw [e, e']; unfold Near
    rcases ring_cases hn b1 with
      ⟨g, e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, e'⟩ <;>
    rw [e'] <;> dsimp only <;> constructor <;> omega
  · -- (2,1), inner
    have hb := h.bd m' b2
    have hk := h.near00 b1 b2
    have hk' := h.near20 b1 b2
    rw [e, e']; unfold Near; dsimp only; constructor
    · omega
    · intro _ hh
      have h3 := hk'
      by_cases hx : (f m').1 ≤ 1
      · have := hk hx (by omega)
        have hq : f m' = (0, 1) := by rw [← hl]; congr 1; omega
        rw [hq] at hh; dsimp only at hh; omega
      · omega
  · -- (2,1), ring
    rw [e, e']; unfold Near
    rcases ring_cases hn b1 with
      ⟨g, e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, e'⟩ <;>
    rw [e'] <;> dsimp only <;> constructor <;> omega
  · -- (2,2), inner
    have hb := h.bd m' b2
    have hk := h.near00 b1 b2
    rw [e, e']; unfold Near; dsimp only; constructor
    · intro _
      have hq : f m' = (0, 1) := by rw [← hl]; congr 1; omega
      rw [hq]; dsimp only; omega
    · intro _ hh
      have := hk (by omega) (by omega)
      omega
  · -- (2,2), ring
    rw [e, e']; unfold Near
    rcases ring_cases hn b1 with
      ⟨g, e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, e'⟩ <;>
    rw [e'] <;> dsimp only <;> constructor <;> omega
  · -- inner, inner
    have ha := h.adj m a2 m' (by omega)
    have hb := h.non m a2 m' (by omega)
    rw [e, e']; unfold Near at ha hb ⊢; dsimp only; constructor
    · intro _
      have := ha (by omega)
      omega
    · intro _ hh
      exact hb (by omega) (by omega)
  · -- inner, (4,2)
    have hb := h.bd m a2
    have hk := h.near20 a1 a2
    rw [e, e']; unfold Near; dsimp only; constructor
    · intro _
      have hq : f m = (2, 1) := by rw [← h1]; congr 1; omega
      rw [hq]; dsimp only; omega
    · intro _ hh
      have := hk (by omega) (by omega) (by omega)
      omega
  · -- inner, ring
    have hb := h.bd m a2
    have hk := h.near20 a1 a2
    rw [e, e']; unfold Near
    rcases ring_cases hn b1 with
      ⟨g, e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, e'⟩ <;>
    rw [e'] <;> dsimp only <;> constructor
    · omega
    · intro _ hh
      have h5 := hk (by omega) (by omega) (by omega)
      rw [h5, h1] at hh; dsimp only at hh; omega
    all_goals omega
  · -- (4,2), ring
    rw [e, e']; unfold Near
    rcases ring_cases hn b1 with
      ⟨g, e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, e'⟩ <;>
    rw [e'] <;> dsimp only <;> constructor <;> omega
  · -- ring, ring
    have := ring_ring hn (show m < m' by omega) b1
    rw [e, e']
    constructor
    · intro _; exact this.1 (by omega)
    · intro _; exact this.2 (by omega)

theorem NF.step {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : NF n L f) :
    NF (n + 4) (L + 4 * n + 8) (ext n L f) := by
  have hL := h.hL
  have hn := h.three_le
  have bd : ∀ i < L + 4 * n + 8, ((0 ≤ (ext n L f i).1 ∧ (ext n L f i).1 < ((n + 4 : ℕ) : ℤ)) ∧
      (0 ≤ (ext n L f i).2 ∧ (ext n L f i).2 < ((n + 4 : ℕ) : ℤ))) ∧
      ¬ ((ext n L f i).1 = 3 ∧ (ext n L f i).2 ≤ 1) := by
    intro i hi
    push_cast
    rcases ext_cases n L f hL hi with
      ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩ | ⟨m, a1, a2, a3, e⟩ | ⟨a, e⟩ | ⟨m, a1, a2, e⟩
    · rw [e]; dsimp only; omega
    · rw [e]; dsimp only; omega
    · rw [e]; dsimp only; omega
    · have hb := h.bd m a2
      rw [e]; dsimp only; omega
    · rw [e]; dsimp only; omega
    · rw [e]
      rcases ring_cases hn a1 with
        ⟨g, e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, e'⟩ <;>
      rw [e'] <;> dsimp only <;> omega
  refine ⟨by omega, fun i hi => (bd i hi).1, fun j hj i hij => (h.pair hij hj).1,
    fun j hj i hij => (h.pair hij hj).2, by simp [ext], by simp [ext], ?_,
    fun i hi hh => (bd i hi).2 (by omega), fun i hi hh => (bd i hi).2 (by omega)⟩
  rcases ext_cases n L f hL (show L + 4 * n + 8 - 1 < L + 4 * n + 8 by omega) with
      ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩ | ⟨m, a1, a2, a3, e⟩ | ⟨a, e⟩ | ⟨m, a1, a2, e⟩ <;> try omega
  rw [e]
  rcases ring_cases hn a1 with
    ⟨g, e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, e'⟩ <;> try omega
  rw [e', Prod.mk.injEq]
  constructor <;> omega

/-! ### The frame step for sets of cells -/

theorem mem_dring {n : ℕ} {p : ℤ × ℤ} :
    p ∈ dring n ↔ ((0 ≤ p.1 ∧ p.1 < n) ∧ (0 ≤ p.2 ∧ p.2 < n) ∧
      (p.1 = 0 ∨ p.2 = 0 ∨ p.1 = n - 1 ∨ p.2 = n - 1) ∧
      ¬ (p.1 = 0 ∧ p.2 = 0) ∧ ¬ (p.1 = 0 ∧ p.2 = n - 1) ∧
      ¬ (p.1 = n - 1 ∧ p.2 = 0) ∧ ¬ (p.1 = n - 1 ∧ p.2 = n - 1) ∧
      ¬ (p.1 = 2 ∧ p.2 = 0) ∧ ¬ (p.1 = 3 ∧ p.2 = 0) ∧ ¬ (p.1 = 4 ∧ p.2 = 0)) ∨
      (p.1 = 2 ∧ p.2 = 1) ∨ (p.1 = 4 ∧ p.2 = 1) := by
  have hl : 0 ≤ p.1 → p.1 < n → 0 ≤ p.2 → p.2 < n →
      (level n p = 0 ↔ (p.1 = 0 ∨ p.2 = 0 ∨ p.1 = n - 1 ∨ p.2 = n - 1)) := by
    intro h1 h2 h3 h4
    unfold level
    omega
  unfold dring
  simp only [Finset.mem_union, Finset.mem_filter, mem_board, Finset.mem_insert,
    Finset.mem_singleton, Prod.ext_iff, not_or, and_assoc]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, (hl h1 h2 h3 h4).1 h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, (hl h1 h2 h3 h4).2 h5, h6⟩

/-- The corner condition holds if the cells of the levels 0 and 1 are the D-ring. -/
theorem corner_of_outer {n : ℕ} (hn : 9 ≤ n) {C : Finset (ℤ × ℤ)} (h : outer n C = dring n) :
    Corner C := by
  have key : ∀ p : ℤ × ℤ, level n p ≤ 1 → (p ∈ C ↔ p ∈ dring n) := by
    intro p hp
    rw [← h]
    unfold outer
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨h, hp⟩, fun h => h.1⟩
  have k1 := key (1, 0) (by unfold level; dsimp only; omega)
  have k2 := key (0, 1) (by unfold level; dsimp only; omega)
  have k3 := key (2, 1) (by unfold level; dsimp only; omega)
  have k4 := key (3, 0) (by unfold level; dsimp only; omega)
  have k5 := key (3, 1) (by unfold level; dsimp only; omega)
  rw [mem_dring] at k1 k2 k3 k4 k5
  dsimp only at k1 k2 k3 k4 k5
  exact ⟨k1.2 (by omega), k2.2 (by omega), k3.2 (by omega), fun h => by have := k4.1 h; omega,
    fun h => by have := k5.1 h; omega⟩

theorem ring_bottom {n : ℕ} (hn : 3 ≤ n) {x : ℤ} (h1 : 5 ≤ x) (h2 : x ≤ n + 2) :
    ∃ m ≤ 4 * n + 4, ring n m = (x, 0) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x - 4 by omega)
  have hm4 : m ≤ 4 * n + 4 := by omega
  refine ⟨m, hm4, ?_⟩
  rcases ring_cases hn hm4 with
    ⟨g, e⟩ | ⟨g, g', e⟩ | ⟨g, g', e⟩ | ⟨g, g', e⟩ | ⟨g, e⟩ <;>
  first
  | (exfalso; omega)
  | (rw [e, Prod.mk.injEq]; constructor <;> omega)

theorem ring_right {n : ℕ} (hn : 3 ≤ n) {y : ℤ} (h1 : 1 ≤ y) (h2 : y ≤ n + 2) :
    ∃ m ≤ 4 * n + 4, ring n m = ((n : ℤ) + 3, y) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y + n - 2 by omega)
  have hm4 : m ≤ 4 * n + 4 := by omega
  refine ⟨m, hm4, ?_⟩
  rcases ring_cases hn hm4 with
    ⟨g, e⟩ | ⟨g, g', e⟩ | ⟨g, g', e⟩ | ⟨g, g', e⟩ | ⟨g, e⟩ <;>
  first
  | (exfalso; omega)
  | (rw [e, Prod.mk.injEq]; constructor <;> omega)

theorem ring_top {n : ℕ} (hn : 3 ≤ n) {x : ℤ} (h1 : 1 ≤ x) (h2 : x ≤ n + 2) :
    ∃ m ≤ 4 * n + 4, ring n m = (x, (n : ℤ) + 3) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 3 * (n : ℤ) + 3 - x by omega)
  have hm4 : m ≤ 4 * n + 4 := by omega
  refine ⟨m, hm4, ?_⟩
  rcases ring_cases hn hm4 with
    ⟨g, e⟩ | ⟨g, g', e⟩ | ⟨g, g', e⟩ | ⟨g, g', e⟩ | ⟨g, e⟩ <;>
  first
  | (exfalso; omega)
  | (rw [e, Prod.mk.injEq]; constructor <;> omega)

theorem ring_left {n : ℕ} (hn : 3 ≤ n) {y : ℤ} (h1 : 1 ≤ y) (h2 : y ≤ n + 2) :
    ∃ m ≤ 4 * n + 4, ring n m = (0, y) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 4 * (n : ℤ) + 5 - y by omega)
  have hm4 : m ≤ 4 * n + 4 := by omega
  refine ⟨m, hm4, ?_⟩
  rcases ring_cases hn hm4 with
    ⟨g, e⟩ | ⟨g, g', e⟩ | ⟨g, g', e⟩ | ⟨g, g', e⟩ | ⟨g, e⟩ <;>
  first
  | (exfalso; omega)
  | (rw [e, Prod.mk.injEq]; constructor <;> omega)

theorem ring_surj {n : ℕ} (hn : 3 ≤ n) {c : ℤ × ℤ} (hc : c ∈ dring (n + 4))
    (h1 : c ≠ (1, 0)) (h2 : c ≠ (2, 1)) : ∃ m ≤ 4 * n + 4, ring n m = c := by
  obtain ⟨x, y⟩ := c
  have hN : (((n + 4 : ℕ) : ℤ)) = (n : ℤ) + 4 := by push_cast; ring
  rw [mem_dring, hN, show (n : ℤ) + 4 - 1 = n + 3 by ring] at hc
  dsimp only at hc
  rcases hc with ⟨⟨x0, x1⟩, ⟨y0, y1⟩, hD, n1, n2, n3, n4, n5, n6, n7⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases hD with e | e | e | e
    · have a1 : y ≠ 0 := fun h => n1 ⟨e, h⟩
      have a2 : y ≠ n + 3 := fun h => n2 ⟨e, h⟩
      clear n1 n2 n3 n4 n5 n6 n7 h1 h2
      rw [e]
      exact ring_left hn (by omega) (by omega)
    · have a1 : x ≠ 0 := fun h => n1 ⟨h, e⟩
      have a2 : x ≠ n + 3 := fun h => n3 ⟨h, e⟩
      have a3 : x ≠ 1 := fun h => h1 (by rw [h, e])
      have a4 : x ≠ 2 := fun h => n5 ⟨h, e⟩
      have a5 : x ≠ 3 := fun h => n6 ⟨h, e⟩
      have a6 : x ≠ 4 := fun h => n7 ⟨h, e⟩
      clear n1 n2 n3 n4 n5 n6 n7 h1 h2
      rw [e]
      exact ring_bottom hn (by omega) (by omega)
    · have a1 : y ≠ 0 := fun h => n3 ⟨e, h⟩
      have a2 : y ≠ n + 3 := fun h => n4 ⟨e, h⟩
      clear n1 n2 n3 n4 n5 n6 n7 h1 h2
      rw [e]
      exact ring_right hn (by omega) (by omega)
    · have a1 : x ≠ 0 := fun h => n2 ⟨h, e⟩
      have a2 : x ≠ n + 3 := fun h => n4 ⟨h, e⟩
      clear n1 n2 n3 n4 n5 n6 n7 h1 h2
      rw [e]
      exact ring_top hn (by omega) (by omega)
  · exact absurd (by rw [hx, hy]) h2
  · exact ⟨0, by omega, by rw [hx, hy]; simp [ring]⟩

theorem ext_ring {n L : ℕ} {f : ℕ → ℤ × ℤ} (m : ℕ) :
    ext n L f (L + 3 + m) = ring n m := by
  unfold ext
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem ext_inner {n L : ℕ} {f : ℕ → ℤ × ℤ} {m : ℕ} (h1 : 1 ≤ m) (h2 : m < L) :
    ext n L f (L + 2 - m) = shift (f m) := by
  unfold ext shift
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  rw [show L + 2 - (L + 2 - m) = m by omega]

theorem ext_end {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : 1 ≤ L) : ext n L f (L + 2) = (4, 2) := by
  unfold ext
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

theorem NF.cells_ext {n L : ℕ} {f : ℕ → ℤ × ℤ} (h : NF n L f) :
    cells (ext n L f) (L + 4 * n + 8) = frameExt n (cells f L) := by
  have hL := h.hL
  have hn := h.three_le
  ext c
  rw [mem_cells]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases ext_cases n L f hL hk with
      ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩ | ⟨m, a1, a2, a3, e⟩ | ⟨a, e⟩ | ⟨m, a1, a2, e⟩ <;> rw [e]
    · exact Finset.mem_union_left _ (mem_dring.2 (by dsimp only; omega))
    · exact Finset.mem_union_left _ (mem_dring.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(0, 0), Finset.mem_insert_self _ _, rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨f m, ?_, rfl⟩)
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, ?_⟩))
      · rw [← h.f0]
        exact (h.ne (by omega) a2).symm
      · exact mem_cells.2 ⟨m, a2, rfl⟩
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(2, 0), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩)
    · refine Finset.mem_union_left _ (mem_dring.2 ?_)
      push_cast
      rcases ring_cases hn a1 with
        ⟨g, e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, g', e'⟩ | ⟨g, e'⟩ <;>
      rw [e'] <;> dsimp only <;> omega
  · intro hc
    rcases Finset.mem_union.1 hc with hc | hc
    · by_cases h1 : c = (1, 0)
      · exact ⟨0, by omega, by rw [h1]; simp [ext]⟩
      by_cases h2 : c = (2, 1)
      · exact ⟨1, by omega, by rw [h2]; simp [ext]⟩
      obtain ⟨m, hm, e⟩ := ring_surj hn hc h1 h2
      exact ⟨L + 3 + m, by omega, by rw [ext_ring, e]⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨2, by omega, by simp [ext, shift]⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨L + 2, by omega, by rw [ext_end (by omega)]; rfl⟩
      obtain ⟨h0, hp⟩ := Finset.mem_erase.1 hp
      obtain ⟨m, hm, rfl⟩ := mem_cells.1 hp
      have hm0 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h' | h'
        · subst h'; exact absurd h.f0 h0
        · exact h'
      exact ⟨L + 2 - m, by omega, ext_inner hm0 hm⟩

theorem outer_frameExt {n : ℕ} (hn : 3 ≤ n) {C : Finset (ℤ × ℤ)} (hC : C ⊆ board n) :
    outer (n + 4) (frameExt n C) = dring (n + 4) := by
  ext p
  unfold outer frameExt
  rw [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hl⟩
    · exact h
    · exfalso
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      have hb : (0 ≤ q.1 ∧ q.1 < n) ∧ (0 ≤ q.2 ∧ q.2 < n) := by
        rcases Finset.mem_insert.1 hq with rfl | hq
        · dsimp only; omega
        rcases Finset.mem_insert.1 hq with rfl | hq
        · dsimp only; omega
        exact mem_board.1 (hC (Finset.mem_of_mem_erase hq))
      unfold level shift at hl
      push_cast at hl
      omega
  · intro h
    refine ⟨Or.inl h, ?_⟩
    rw [mem_dring] at h
    unfold level
    push_cast at h ⊢
    omega

/-- The frame step: an induced cycle on the board of side `n` with the corner condition gives an
induced cycle on the board of side `n + 4` with `4 n + 8` more cells, again with the corner
condition; its cells of the levels 0 and 1 are the D-ring. -/
theorem frame_step {n : ℕ} {C : Finset (ℤ × ℤ)} (h : IsInducedCycle n C) (hc : Corner C) :
    IsInducedCycle (n + 4) (frameExt n C) ∧ (frameExt n C).card = C.card + 4 * n + 8 ∧
      Corner (frameExt n C) ∧ outer (n + 4) (frameExt n C) = dring (n + 4) := by
  have hB := h.1
  obtain ⟨L, f, hf, rfl⟩ := nf_of_cycle h hc
  obtain ⟨h1, h2, h3⟩ := hf.step.cycle
  rw [hf.cells_ext] at h1 h2 h3
  exact ⟨h1, by rw [h2, hf.cycle.2.1], h3, outer_frameExt hf.three_le hB⟩

/-! ### The two starting cycles -/

theorem nf13 : NF 13 82 (fun i => c13.getD i (0, 0)) where
  hL := by norm_num
  bd := by decide +kernel
  adj := by decide +kernel
  non := by decide +kernel
  f0 := by decide +kernel
  f1 := by decide +kernel
  fl := by decide +kernel
  c30 := by decide +kernel
  c31 := by decide +kernel

theorem nf14 : NF 14 95 (fun i => c14.getD i (0, 0)) where
  hL := by norm_num
  bd := by decide +kernel
  adj := by decide +kernel
  non := by decide +kernel
  f0 := by decide +kernel
  f1 := by decide +kernel
  fl := by decide +kernel
  c30 := by decide +kernel
  c31 := by decide +kernel

theorem cells13 : cells (fun i => c13.getD i (0, 0)) 82 = c13.toFinset := by decide +kernel

theorem cells14 : cells (fun i => c14.getD i (0, 0)) 95 = c14.toFinset := by decide +kernel

/-- An induced cycle of length 82 on the board of side 13 whose cells of the levels 0 and 1 are
the D-ring. -/
theorem cycle13 : IsInducedCycle 13 c13.toFinset ∧ c13.toFinset.card = 82 ∧
    Corner c13.toFinset ∧ outer 13 c13.toFinset = dring 13 := by
  have h := nf13.cycle
  rw [cells13] at h
  exact ⟨h.1, h.2.1, h.2.2, by decide +kernel⟩

/-- An induced cycle of length 95 on the board of side 14 whose cells of the levels 0 and 1 are
the D-ring. -/
theorem cycle14 : IsInducedCycle 14 c14.toFinset ∧ c14.toFinset.card = 95 ∧
    Corner c14.toFinset ∧ outer 14 c14.toFinset = dring 14 := by
  have h := nf14.cycle
  rw [cells14] at h
  exact ⟨h.1, h.2.1, h.2.2, by decide +kernel⟩

/-! ### The lower bound -/

theorem iterate {n₀ c₀ : ℕ} {C₀ : Finset (ℤ × ℤ)} (h : IsInducedCycle n₀ C₀)
    (hc : C₀.card = c₀) (hk : Corner C₀) (ho : outer n₀ C₀ = dring n₀) (k : ℕ) :
    ∃ C, IsInducedCycle (n₀ + 4 * k) C ∧ Corner C ∧ outer (n₀ + 4 * k) C = dring (n₀ + 4 * k) ∧
      2 * C.card + n₀ ^ 2 = 2 * c₀ + (n₀ + 4 * k) ^ 2 := by
  induction k with
  | zero => exact ⟨C₀, h, hk, ho, by rw [hc]; rfl⟩
  | succ k ih =>
    obtain ⟨C, h1, h2, _, h4⟩ := ih
    obtain ⟨g1, g2, g3, g4⟩ := frame_step h1 h2
    refine ⟨frameExt (n₀ + 4 * k) C, g1, g3, g4, ?_⟩
    have e : (n₀ + 4 * (k + 1)) ^ 2 = (n₀ + 4 * k) ^ 2 + 8 * (n₀ + 4 * k) + 16 := by ring
    rw [g2, e]
    omega

/-- For `n = 1 mod 4`, `n ≥ 13`, there is an induced cycle of length `(n ^ 2 - 5) / 2` whose cells
of the levels 0 and 1 are the D-ring. -/
theorem exists_cycle_one {n : ℕ} (h1 : n % 4 = 1) (hn : 13 ≤ n) :
    ∃ C, IsInducedCycle n C ∧ outer n C = dring n ∧ 2 * C.card + 5 = n ^ 2 := by
  obtain ⟨a, b, c, d⟩ := cycle13
  obtain ⟨C, g1, _, g3, g4⟩ := iterate a b c d ((n - 13) / 4)
  rw [show 13 + 4 * ((n - 13) / 4) = n by omega] at g1 g3 g4
  exact ⟨C, g1, g3, by omega⟩

/-- For `n = 2 mod 4`, `n ≥ 14`, there is an induced cycle of length `n ^ 2 / 2 - 3` whose cells
of the levels 0 and 1 are the D-ring. -/
theorem exists_cycle_two {n : ℕ} (h1 : n % 4 = 2) (hn : 14 ≤ n) :
    ∃ C, IsInducedCycle n C ∧ outer n C = dring n ∧ 2 * C.card + 6 = n ^ 2 := by
  obtain ⟨a, b, c, d⟩ := cycle14
  obtain ⟨C, g1, _, g3, g4⟩ := iterate a b c d ((n - 14) / 4)
  rw [show 14 + 4 * ((n - 14) / 4) = n by omega] at g1 g3 g4
  exact ⟨C, g1, g3, by omega⟩

theorem card_le_a {n : ℕ} {C : Finset (ℤ × ℤ)} (h : IsInducedCycle n C) : C.card ≤ a n := by
  refine le_csSup ⟨(board n).card, ?_⟩ ⟨C, h, rfl⟩
  rintro _ ⟨D, hD, rfl⟩
  exact Finset.card_le_card hD.1

/-- The lower bounds for the greatest length `a n` of an induced cycle. -/
theorem lower_bound (n : ℕ) :
    (n % 4 = 1 → 13 ≤ n → (n ^ 2 - 5) / 2 ≤ a n) ∧
    (n % 4 = 2 → 14 ≤ n → n ^ 2 / 2 - 3 ≤ a n) := by
  constructor
  · intro h1 hn
    obtain ⟨C, g1, _, g3⟩ := exists_cycle_one h1 hn
    have := card_le_a g1
    omega
  · intro h1 hn
    obtain ⟨C, g1, _, g3⟩ := exists_cycle_two h1 hn
    have := card_le_a g1
    omega

/-! ### The definition in terms of graphs -/

/-- The king graph on all cells of the plane. -/
def kingGraph : SimpleGraph (ℤ × ℤ) where
  Adj := King
  symm := ⟨fun _ _ h => king_symm.1 h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `C` is an induced cycle in the sense of `IsInducedCycle` if and only if it lies on the board
and the subgraph of the king graph induced on `C` is isomorphic to a cycle graph. -/
theorem isInducedCycle_iff (n : ℕ) (C : Finset (ℤ × ℤ)) :
    IsInducedCycle n C ↔ C ⊆ board n ∧ ∃ L : ℕ, 3 ≤ L ∧
      Nonempty (SimpleGraph.cycleGraph L ≃g kingGraph.induce (C : Set (ℤ × ℤ))) := by
  unfold IsInducedCycle
  refine and_congr_right fun _ => exists_congr fun L => and_congr_right fun hL => ?_
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 + 2 := ⟨L - 3, by omega⟩
  have key : ∀ i j : Fin (l + 1 + 2), (SimpleGraph.cycleGraph (l + 1 + 2)).Adj i j ↔
      (j = i + 1 ∨ i = j + 1) := by
    intro i j
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add', add_comm j 1,
      add_comm i 1, or_comm, add_comm 1 i, add_comm 1 j]
  constructor
  · rintro ⟨f, inj, mem, adj⟩
    refine ⟨⟨Equiv.ofBijective (fun i => ⟨f i, (mem _).2 ⟨i, rfl⟩⟩) ⟨?_, ?_⟩, ?_⟩⟩
    · intro i j e
      exact inj (congrArg Subtype.val e)
    · rintro ⟨c, hc⟩
      obtain ⟨i, hi⟩ := (mem c).1 hc
      exact ⟨i, Subtype.ext hi⟩
    · intro i j
      rw [key]
      exact adj i j
  · rintro ⟨φ⟩
    refine ⟨fun i => (φ i : ℤ × ℤ), ?_, ?_, ?_⟩
    · intro i j e
      exact φ.injective (Subtype.ext e)
    · intro c
      constructor
      · intro hc
        exact ⟨φ.symm ⟨c, hc⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨c, hc⟩)⟩
      · rintro ⟨i, rfl⟩
        exact (φ i).2
    · intro i j
      exact φ.map_adj_iff.symm.symm.trans (key i j)

#print axioms corner_of_outer
#print axioms cycle13
#print axioms cycle14
#print axioms frame_step
#print axioms exists_cycle_one
#print axioms exists_cycle_two
#print axioms card_le_a
#print axioms lower_bound
#print axioms isInducedCycle_iff

end KingCycles
