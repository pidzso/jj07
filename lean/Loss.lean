import Mathlib

/-!
# The edges at the outer ring of a sparse set of cells

Cells are pairs of integers; two different cells are neighbors if both coordinates differ by at
most 1. A finite set `S` of cells is sparse if no three of its cells are pairwise neighbors and
every cell of `S` has at most two neighbors in `S`. On the board of side `n` at most `4 (n - 2)`
edges of a sparse set have an end of level 0 or 1. Peeling off rings of width 2 gives the bound
`b n` for the number of all edges.

The proof distributes the two ends of every edge over the lattice points at distance 1 from the
border of the board (the track). The amount that a cell has to place is compared with the amount
that its own corner points can take (`local_check`, a finite check of the kernel).
-/

namespace KingLoss

/-! ### Definitions -/

/-- Two different cells are neighbors if both coordinates differ by at most 1. -/
def King (p q : ℤ × ℤ) : Prop := p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

/-- The board of side `n`: the cells `(x, y)` with `0 ≤ x, y ≤ n - 1`. -/
def board (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (0 : ℤ) ((n : ℤ) - 1) ×ˢ Finset.Icc (0 : ℤ) ((n : ℤ) - 1)

/-- The level of a cell of the board of side `n`: its distance to the border. -/
def level (n : ℕ) (p : ℤ × ℤ) : ℤ :=
  min (min p.1 p.2) (min ((n : ℤ) - 1 - p.1) ((n : ℤ) - 1 - p.2))

theorem king_iff (p q : ℤ × ℤ) : King p q ↔ (p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧
    p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1 ∧ (p.1 ≠ q.1 ∨ p.2 ≠ q.2)) := by
  unfold King
  rw [abs_le, abs_le, Ne, Prod.ext_iff, not_and_or]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨by omega, by omega, by omega, by omega, h⟩
  · rintro ⟨h1, h2, h3, h4, h⟩
    exact ⟨h, by omega, by omega⟩

instance (p q : ℤ × ℤ) : Decidable (King p q) := decidable_of_iff' _ (king_iff p q)

/-- A sparse set of cells: no three cells are pairwise neighbors, and every cell of the set has
at most two neighbors in the set. -/
def Sparse (S : Finset (ℤ × ℤ)) : Prop :=
  (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ¬ (King p q ∧ King q r ∧ King p r)) ∧
    ∀ p ∈ S, (S.filter (King p)).card ≤ 2

/-- The edges of `S`: the unordered pairs of neighbors in `S`. -/
def edges (S : Finset (ℤ × ℤ)) : Finset (Sym2 (ℤ × ℤ)) :=
  ((S ×ˢ S).filter fun q => King q.1 q.2).image fun q => s(q.1, q.2)

/-- The edges of `S` with at least one end of level 0 or 1 on the board of side `n`. -/
def ringEdges (n : ℕ) (S : Finset (ℤ × ℤ)) : Finset (Sym2 (ℤ × ℤ)) :=
  ((S ×ˢ S).filter fun q => King q.1 q.2 ∧ (level n q.1 ≤ 1 ∨ level n q.2 ≤ 1)).image
    fun q => s(q.1, q.2)

/-- The bound for the number of edges. -/
def b (n : ℕ) : ℕ :=
  if n % 2 = 1 then (n ^ 2 - 1) / 2 else if n % 4 = 2 then n ^ 2 / 2 - 1 else n ^ 2 / 2

/-! ### Weights

A cell of the square from `lo` to `hi` is described by its four distances `a, a', b, b'` to the
left, right, lower and upper side. -/

/-- The cell has level at least 2. -/
def Inn (a a' b b' : ℤ) : Prop := 2 ≤ a ∧ 2 ≤ a' ∧ 2 ≤ b ∧ 2 ≤ b'

/-- The cell lies at the border, not in a corner, and the step `(dx, dy)` leads straight
inward. -/
def Up (a a' b b' dx dy : ℤ) : Prop :=
  (((b = 0 ∧ dy = 1) ∨ (b' = 0 ∧ dy = -1)) ∧ dx = 0 ∧ 0 < a ∧ 0 < a') ∨
  (((a = 0 ∧ dx = 1) ∨ (a' = 0 ∧ dx = -1)) ∧ dy = 0 ∧ 0 < b ∧ 0 < b')

/-- The lattice point with offset `(i, j)` from the lower left corner of the cell lies on the
track. -/
def OnM (a a' b b' i j : ℤ) : Prop :=
  1 ≤ a + i ∧ i ≤ a' ∧ 1 ≤ b + j ∧ j ≤ b' ∧ (a + i = 1 ∨ a' = i ∨ b + j = 1 ∨ b' = j)

instance (a a' b b' : ℤ) : Decidable (Inn a a' b b') := by unfold Inn; infer_instance
instance (a a' b b' dx dy : ℤ) : Decidable (Up a a' b b' dx dy) := by unfold Up; infer_instance
instance (a a' b b' i j : ℤ) : Decidable (OnM a a' b b' i j) := by unfold OnM; infer_instance

/-- Twice the part of the edge in direction `(dx, dy)` that the cell has to place. -/
def wt (a a' b b' dx dy : ℤ) : ℤ :=
  if Inn a a' b b' then 0
  else if Inn (a + dx) (a' - dx) (b + dy) (b' - dy) then 2
  else if Up a a' b b' dx dy then 2
  else if Up (a + dx) (a' - dx) (b + dy) (b' - dy) (-dx) (-dy) then 0
  else 1

theorem wt_symm {a a' b b' dx dy : ℤ} (hs : a + a' = b + b') :
    wt a a' b b' dx dy + wt (a + dx) (a' - dx) (b + dy) (b' - dy) (-dx) (-dy) =
      if Inn a a' b b' ∧ Inn (a + dx) (a' - dx) (b + dy) (b' - dy) then 0 else 2 := by
  unfold wt
  rw [show a + dx + -dx = a by ring, show a' - dx - -dx = a' by ring,
    show b + dy + -dy = b by ring, show b' - dy - -dy = b' by ring, neg_neg, neg_neg]
  by_cases i1 : Inn a a' b b' <;> by_cases i2 : Inn (a + dx) (a' - dx) (b + dy) (b' - dy) <;>
  by_cases u1 : Up a a' b b' dx dy <;>
  by_cases u2 : Up (a + dx) (a' - dx) (b + dy) (b' - dy) (-dx) (-dy) <;>
  simp only [i1, i2, u1, u2, ite_true, ite_false, and_true, and_false] <;>
  norm_num
  exfalso; unfold Inn at i1 i2; unfold Up at u1 u2; omega

/-- 1 for true, 0 for false. -/
def o (v : Bool) : ℤ := cond v 1 0

/-- At most two of the eight neighbors, numbered round the cell from the right one, and no two
of them neighbors of each other. -/
def okB (v1 v2 v3 v4 v5 v6 v7 v8 : Bool) : Bool :=
  !(v1 && v2) && !(v2 && v3) && !(v3 && v4) && !(v4 && v5) && !(v5 && v6) && !(v6 && v7) &&
  !(v7 && v8) && !(v8 && v1) && !(v1 && v3) && !(v3 && v5) && !(v5 && v7) && !(v7 && v1) &&
  decide (o v1 + o v2 + o v3 + o v4 + o v5 + o v6 + o v7 + o v8 ≤ 2)

/-- What the cell has to place. -/
def lhs (v1 v2 v3 v4 v5 v6 v7 v8 : Bool) (a a' b b' : ℤ) : ℤ :=
  o v1 * wt a a' b b' 1 0 + o v2 * wt a a' b b' 1 1 + o v3 * wt a a' b b' 0 1 +
  o v4 * wt a a' b b' (-1) 1 + o v5 * wt a a' b b' (-1) 0 + o v6 * wt a a' b b' (-1) (-1) +
  o v7 * wt a a' b b' 0 (-1) + o v8 * wt a a' b b' 1 (-1)

/-- What the points of the track in the cell can take from it. -/
def rhs (v1 v2 v3 v4 v5 v6 v7 v8 : Bool) (a a' b b' : ℤ) : ℤ :=
  (if OnM a a' b b' 0 0 then 3 - (1 + o v5 + o v7 + o v6) else 0) +
  (if OnM a a' b b' 1 0 then 3 - (o v1 + 1 + o v8 + o v7) else 0) +
  (if OnM a a' b b' 0 1 then 3 - (o v3 + o v4 + 1 + o v5) else 0) +
  (if OnM a a' b b' 1 1 then 3 - (o v2 + o v3 + o v1 + 1) else 0)

/-- The neighbors that are present lie in the square. -/
def InB (v1 v2 v3 v4 v5 v6 v7 v8 : Bool) (a a' b b' : ℤ) : Prop :=
  ((v1 || v2 || v8) = true → 1 ≤ a') ∧ ((v4 || v5 || v6) = true → 1 ≤ a) ∧
  ((v2 || v3 || v4) = true → 1 ≤ b') ∧ ((v6 || v7 || v8) = true → 1 ≤ b)

instance (v1 v2 v3 v4 v5 v6 v7 v8 : Bool) (a a' b b' : ℤ) :
    Decidable (InB v1 v2 v3 v4 v5 v6 v7 v8 a a' b b') := by unfold InB; infer_instance

/-- The local inequality for distances at most 3, by evaluation in the kernel. -/
theorem local_check : ∀ v1 v2 v3 v4 v5 v6 v7 v8 : Bool, okB v1 v2 v3 v4 v5 v6 v7 v8 = true →
    ∀ a a' b b' : Fin 4, 1 ≤ (a : ℕ) + (a' : ℕ) → 1 ≤ (b : ℕ) + (b' : ℕ) →
    InB v1 v2 v3 v4 v5 v6 v7 v8 ((a : ℕ) : ℤ) ((a' : ℕ) : ℤ) ((b : ℕ) : ℤ) ((b' : ℕ) : ℤ) →
    lhs v1 v2 v3 v4 v5 v6 v7 v8 ((a : ℕ) : ℤ) ((a' : ℕ) : ℤ) ((b : ℕ) : ℤ) ((b' : ℕ) : ℤ) ≤
    rhs v1 v2 v3 v4 v5 v6 v7 v8 ((a : ℕ) : ℤ) ((a' : ℕ) : ℤ) ((b : ℕ) : ℤ) ((b' : ℕ) : ℤ) := by
  decide +kernel

theorem wt_clip {a a' b b' dx dy : ℤ} (h1 : -1 ≤ dx) (h2 : dx ≤ 1) (h3 : -1 ≤ dy)
    (h4 : dy ≤ 1) :
    wt a a' b b' dx dy = wt (min a 3) (min a' 3) (min b 3) (min b' 3) dx dy := by
  unfold wt
  exact if_congr (by unfold Inn; omega) rfl (if_congr (by unfold Inn; omega) rfl
    (if_congr (by unfold Up; omega) rfl (if_congr (by unfold Up; omega) rfl rfl)))

theorem onM_clip {a a' b b' i j : ℤ} (h1 : 0 ≤ i) (h2 : i ≤ 1) (h3 : 0 ≤ j) (h4 : j ≤ 1) :
    OnM a a' b b' i j ↔ OnM (min a 3) (min a' 3) (min b 3) (min b' 3) i j := by
  unfold OnM; omega

theorem fin_clip {a : ℤ} (h : 0 ≤ a) : ∃ k : Fin 4, ((k : ℕ) : ℤ) = min a 3 :=
  ⟨⟨(min a 3).toNat, by omega⟩, by dsimp only; omega⟩

/-- The local inequality for all distances. -/
theorem local_ineq {v1 v2 v3 v4 v5 v6 v7 v8 : Bool} (hv : okB v1 v2 v3 v4 v5 v6 v7 v8 = true)
    {a a' b b' : ℤ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b') (h1 : 1 ≤ a + a')
    (h2 : 1 ≤ b + b') (hB : InB v1 v2 v3 v4 v5 v6 v7 v8 a a' b b') :
    lhs v1 v2 v3 v4 v5 v6 v7 v8 a a' b b' ≤ rhs v1 v2 v3 v4 v5 v6 v7 v8 a a' b b' := by
  obtain ⟨k, hk⟩ := fin_clip ha
  obtain ⟨k', hk'⟩ := fin_clip ha'
  obtain ⟨l, hl⟩ := fin_clip hb
  obtain ⟨l', hl'⟩ := fin_clip hb'
  have key := local_check v1 v2 v3 v4 v5 v6 v7 v8 hv k k' l l' (by omega) (by omega) (by
    rw [hk, hk', hl, hl']
    obtain ⟨c1, c2, c3, c4⟩ := hB
    exact ⟨fun h => by have := c1 h; omega, fun h => by have := c2 h; omega,
      fun h => by have := c3 h; omega, fun h => by have := c4 h; omega⟩)
  rw [hk, hk', hl, hl'] at key
  have e1 : lhs v1 v2 v3 v4 v5 v6 v7 v8 a a' b b' =
      lhs v1 v2 v3 v4 v5 v6 v7 v8 (min a 3) (min a' 3) (min b 3) (min b' 3) := by
    unfold lhs
    rw [wt_clip (a := a) (dx := 1) (dy := 0), wt_clip (a := a) (dx := 1) (dy := 1),
      wt_clip (a := a) (dx := 0) (dy := 1), wt_clip (a := a) (dx := -1) (dy := 1),
      wt_clip (a := a) (dx := -1) (dy := 0), wt_clip (a := a) (dx := -1) (dy := -1),
      wt_clip (a := a) (dx := 0) (dy := -1), wt_clip (a := a) (dx := 1) (dy := -1)] <;> norm_num
  have e2 : rhs v1 v2 v3 v4 v5 v6 v7 v8 a a' b b' =
      rhs v1 v2 v3 v4 v5 v6 v7 v8 (min a 3) (min a' 3) (min b 3) (min b' 3) := by
    unfold rhs
    exact congrArg₂ _ (congrArg₂ _ (congrArg₂ _
      (if_congr (onM_clip (by norm_num) (by norm_num) (by norm_num) (by norm_num)) rfl rfl)
      (if_congr (onM_clip (by norm_num) (by norm_num) (by norm_num) (by norm_num)) rfl rfl))
      (if_congr (onM_clip (by norm_num) (by norm_num) (by norm_num) (by norm_num)) rfl rfl))
      (if_congr (onM_clip (by norm_num) (by norm_num) (by norm_num) (by norm_num)) rfl rfl)
  rw [e1, e2]
  exact key

/-! ### Sums over a set of cells -/

/-- The indicator of `S`. -/
def chi (S : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ := if (x, y) ∈ S then 1 else 0

theorem chi_eq (S : Finset (ℤ × ℤ)) (x y : ℤ) : chi S x y = o (decide ((x, y) ∈ S)) := by
  unfold chi o
  by_cases h : (x, y) ∈ S <;> simp [h]

/-- The number of cells of `S` that contain the lattice point `p`. -/
def kk (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℤ :=
  chi S p.1 p.2 + chi S (p.1 - 1) p.2 + chi S p.1 (p.2 - 1) + chi S (p.1 - 1) (p.2 - 1)

/-- The track of the square of the cells from `lo` to `hi`: the lattice points at distance 1 from
its border. -/
def track (lo hi : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (lo + 1) hi ×ˢ Finset.Icc (lo + 1) hi).filter
    fun p => p.1 = lo + 1 ∨ p.1 = hi ∨ p.2 = lo + 1 ∨ p.2 = hi

theorem sum_nb (S : Finset (ℤ × ℤ)) (x y : ℤ) (g : ℤ × ℤ → ℤ) :
    ∑ u ∈ S.filter (King (x, y)), g u =
      chi S (x + 1) y * g (x + 1, y) + chi S (x + 1) (y + 1) * g (x + 1, y + 1) +
      chi S x (y + 1) * g (x, y + 1) + chi S (x - 1) (y + 1) * g (x - 1, y + 1) +
      chi S (x - 1) y * g (x - 1, y) + chi S (x - 1) (y - 1) * g (x - 1, y - 1) +
      chi S x (y - 1) * g (x, y - 1) + chi S (x + 1) (y - 1) * g (x + 1, y - 1) := by
  have e : S.filter (King (x, y)) = (({(x + 1, y), (x + 1, y + 1), (x, y + 1), (x - 1, y + 1),
      (x - 1, y), (x - 1, y - 1), (x, y - 1), (x + 1, y - 1)} : Finset (ℤ × ℤ))).filter
      (· ∈ S) := by
    ext u
    rw [Finset.mem_filter, Finset.mem_filter, king_iff, and_comm]
    refine and_congr_left fun _ => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  rw [e, Finset.sum_filter]
  have c : ∀ p : ℤ × ℤ, (if p ∈ S then g p else 0) = chi S p.1 p.2 * g p := by
    intro p
    unfold chi
    by_cases h : p ∈ S <;> simp [h]
  simp only [c]
  rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_insert (by
        simp only [Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_singleton]
  ring

theorem sum_shift (S M : Finset (ℤ × ℤ)) (H : ℤ × ℤ → ℤ) (i j : ℤ) :
    ∑ w ∈ S, (if (w.1 + i, w.2 + j) ∈ M then H (w.1 + i, w.2 + j) else 0) =
      ∑ p ∈ M, chi S (p.1 - i) (p.2 - j) * H p := by
  unfold chi
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun w => (w.1 + i, w.2 + j)) (fun p => (p.1 - i, p.2 - j))
    ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.2, by simpa using hw.1⟩
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · intro w _; simp
  · intro p _; simp
  · intro w _; rfl

/-- The weight of the pair `(w, u)` in the square from `lo` to `hi`. -/
def T (lo hi : ℤ) (w u : ℤ × ℤ) : ℤ :=
  wt (w.1 - lo) (hi - w.1) (w.2 - lo) (hi - w.2) (u.1 - w.1) (u.2 - w.2)

/-- The local inequality at a cell of a sparse set. -/
theorem local_sum {S : Finset (ℤ × ℤ)} (hS : Sparse S) {lo hi : ℤ} (hlt : lo < hi)
    (hB : ∀ p ∈ S, (lo ≤ p.1 ∧ p.1 ≤ hi) ∧ (lo ≤ p.2 ∧ p.2 ≤ hi)) {w : ℤ × ℤ} (hw : w ∈ S) :
    ∑ u ∈ S.filter (King w), T lo hi w u ≤
      (if (w.1 + 0, w.2 + 0) ∈ track lo hi then 3 - kk S (w.1 + 0, w.2 + 0) else 0) +
      (if (w.1 + 1, w.2 + 0) ∈ track lo hi then 3 - kk S (w.1 + 1, w.2 + 0) else 0) +
      (if (w.1 + 0, w.2 + 1) ∈ track lo hi then 3 - kk S (w.1 + 0, w.2 + 1) else 0) +
      (if (w.1 + 1, w.2 + 1) ∈ track lo hi then 3 - kk S (w.1 + 1, w.2 + 1) else 0) := by
  obtain ⟨x, y⟩ := w
  have hc := hS.2 _ hw
  have hcard : ((S.filter (King (x, y))).card : ℤ) =
      ∑ u ∈ S.filter (King (x, y)), (1 : ℤ) := by simp
  have hc' : ((S.filter (King (x, y))).card : ℤ) ≤ 2 := by exact_mod_cast hc
  rw [hcard, sum_nb] at hc'
  rw [sum_nb]
  have hb0 := hB _ hw
  dsimp only at hb0
  have h1 : chi S x y = 1 := by unfold chi; rw [ite_eq_left hw]
  have hM : ∀ i j : ℤ, (x + i, y + j) ∈ track lo hi ↔
      OnM (x - lo) (hi - x) (y - lo) (hi - y) i j := by
    intro i j
    unfold track OnM
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have tri : ∀ p q : ℤ × ℤ, King (x, y) p → King p q → King (x, y) q →
      ¬ (p ∈ S ∧ q ∈ S) := fun p q a b c h => hS.1 _ hw p h.1 q h.2 ⟨a, b, c⟩
  simp only [T, add_sub_cancel_left, sub_self, sub_sub_cancel_left]
  simp only [kk, add_zero, add_sub_cancel_right, h1]
  simp only [chi_eq] at hc' ⊢
  have B : ∀ p : ℤ × ℤ, decide (p ∈ S) = true →
      (lo ≤ p.1 ∧ p.1 ≤ hi) ∧ (lo ≤ p.2 ∧ p.2 ≤ hi) := fun p h => hB p (of_decide_eq_true h)
  have hok : okB (decide ((x + 1, y) ∈ S)) (decide ((x + 1, y + 1) ∈ S))
      (decide ((x, y + 1) ∈ S)) (decide ((x - 1, y + 1) ∈ S)) (decide ((x - 1, y) ∈ S))
      (decide ((x - 1, y - 1) ∈ S)) (decide ((x, y - 1) ∈ S))
      (decide ((x + 1, y - 1) ∈ S)) = true := by
    unfold okB
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    on_goal 13 => linarith
    all_goals
      apply tri <;> rw [king_iff] <;> dsimp only <;> omega
  have key := local_ineq hok (a := x - lo) (a' := hi - x) (b := y - lo) (b' := hi - y)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      rw [Bool.or_eq_true, Bool.or_eq_true] at h <;>
      rcases h with (h | h) | h <;> have := B _ h <;> dsimp only at this <;> omega)
  unfold lhs rhs at key
  have m00 := hM 0 0
  have m10 := hM 1 0
  have m01 := hM 0 1
  have m11 := hM 1 1
  rw [add_zero, add_zero] at m00
  rw [add_zero] at m10 m01
  simp only [m00, m10, m01, m11]
  exact key

/-! ### Counting edges -/

/-- The ordered pairs of neighbors in `S`. -/
def pairs (S : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (S ×ˢ S).filter fun q => King q.1 q.2

/-- The level in the square from `lo` to `hi`. -/
def lev (lo hi : ℤ) (p : ℤ × ℤ) : ℤ :=
  min (min (p.1 - lo) (p.2 - lo)) (min (hi - p.1) (hi - p.2))

/-- The ordered pairs of neighbors in `S`, one of them of level at most 1. -/
def ringPairs (lo hi : ℤ) (S : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (S ×ˢ S).filter fun q => King q.1 q.2 ∧ (lev lo hi q.1 ≤ 1 ∨ lev lo hi q.2 ≤ 1)

theorem king_symm {p q : ℤ × ℤ} : King p q ↔ King q p := by
  rw [king_iff, king_iff]; omega

theorem mem_pairs {S : Finset (ℤ × ℤ)} {q : (ℤ × ℤ) × (ℤ × ℤ)} :
    q ∈ pairs S ↔ (q.1 ∈ S ∧ q.2 ∈ S) ∧ King q.1 q.2 := by
  unfold pairs; rw [Finset.mem_filter, Finset.mem_product]

/-- The sum of the weights of all ordered pairs is the number of ordered pairs at the ring. -/
theorem sum_T (S : Finset (ℤ × ℤ)) (lo hi : ℤ) :
    ∑ q ∈ pairs S, T lo hi q.1 q.2 = ((ringPairs lo hi S).card : ℤ) := by
  have hswap : ∑ q ∈ pairs S, T lo hi q.1 q.2 = ∑ q ∈ pairs S, T lo hi q.2 q.1 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro q hq
      rw [mem_pairs] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, king_symm.1 hq.2⟩
    · intro q hq
      rw [mem_pairs] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, king_symm.1 hq.2⟩
    · intro q _; rfl
    · intro q _; rfl
    · intro q _; rfl
  have hadd : ∑ q ∈ pairs S, (T lo hi q.1 q.2 + T lo hi q.2 q.1) =
      ∑ q ∈ pairs S, (if lev lo hi q.1 ≤ 1 ∨ lev lo hi q.2 ≤ 1 then (2 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hk := (king_iff _ _).1 (mem_pairs.1 hq).2
    obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := q
    dsimp only at hk ⊢
    have := wt_symm (a := x - lo) (a' := hi - x) (b := y - lo) (b' := hi - y) (dx := x' - x)
      (dy := y' - y) (by omega)
    unfold T
    dsimp only
    rw [show x - lo + (x' - x) = x' - lo by ring, show hi - x - (x' - x) = hi - x' by ring,
      show y - lo + (y' - y) = y' - lo by ring, show hi - y - (y' - y) = hi - y' by ring,
      neg_sub, neg_sub] at this
    rw [this]
    unfold Inn lev
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have hr : ringPairs lo hi S =
      (pairs S).filter fun q => lev lo hi q.1 ≤ 1 ∨ lev lo hi q.2 ≤ 1 := by
    unfold ringPairs pairs; rw [Finset.filter_filter]
  rw [Finset.sum_add_distrib, ← hswap, ← Finset.sum_filter, ← hr, Finset.sum_const,
    nsmul_eq_mul] at hadd
  linarith

/-- The number of ordered pairs at the ring is at most twice the number of points of the
track. -/
theorem ringPairs_le {S : Finset (ℤ × ℤ)} (hS : Sparse S) {lo hi : ℤ} (hlt : lo < hi)
    (hB : ∀ p ∈ S, (lo ≤ p.1 ∧ p.1 ≤ hi) ∧ (lo ≤ p.2 ∧ p.2 ≤ hi)) :
    (ringPairs lo hi S).card ≤ 2 * (track lo hi).card := by
  have h1 : ∑ q ∈ pairs S, T lo hi q.1 q.2 = ∑ w ∈ S, ∑ u ∈ S.filter (King w), T lo hi w u := by
    unfold pairs
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_filter]
  have h2 := Finset.sum_le_sum fun w (hw : w ∈ S) => local_sum hS hlt hB hw
  rw [← h1, sum_T, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_shift S (track lo hi) (fun p => 3 - kk S p) 0 0,
    sum_shift S (track lo hi) (fun p => 3 - kk S p) 1 0,
    sum_shift S (track lo hi) (fun p => 3 - kk S p) 0 1,
    sum_shift S (track lo hi) (fun p => 3 - kk S p) 1 1,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at h2
  have h3 : ∑ p ∈ track lo hi, (chi S (p.1 - 0) (p.2 - 0) * (3 - kk S p) +
      chi S (p.1 - 1) (p.2 - 0) * (3 - kk S p) + chi S (p.1 - 0) (p.2 - 1) * (3 - kk S p) +
      chi S (p.1 - 1) (p.2 - 1) * (3 - kk S p)) ≤ ∑ p ∈ track lo hi, (2 : ℤ) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have e : chi S (p.1 - 0) (p.2 - 0) * (3 - kk S p) +
      chi S (p.1 - 1) (p.2 - 0) * (3 - kk S p) + chi S (p.1 - 0) (p.2 - 1) * (3 - kk S p) +
      chi S (p.1 - 1) (p.2 - 1) * (3 - kk S p) = kk S p * (3 - kk S p) := by
      unfold kk; rw [sub_zero, sub_zero]; ring
    rw [e]
    rcases le_or_gt (kk S p) 1 with h | h
    · nlinarith
    · have : 2 ≤ kk S p := h
      nlinarith
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  have := h2.trans h3
  have h4 : ((ringPairs lo hi S).card : ℤ) ≤ 2 * ((track lo hi).card : ℤ) := by linarith
  exact_mod_cast h4

/-- Every unordered pair comes from two ordered pairs. -/
theorem card_image_mk {α : Type*} [DecidableEq α] (P : Finset (α × α))
    (hs : ∀ q ∈ P, q.swap ∈ P) (hn : ∀ q ∈ P, q.1 ≠ q.2) :
    P.card = 2 * (P.image fun q => s(q.1, q.2)).card := by
  rw [Finset.card_eq_sum_card_image (fun q : α × α => s(q.1, q.2)) P, mul_comm]
  refine Finset.sum_const_nat fun e he => ?_
  obtain ⟨⟨x, y⟩, hq, rfl⟩ := Finset.mem_image.1 he
  have h : (P.filter fun q => s(q.1, q.2) = s(x, y)) = {(x, y), (y, x)} := by
    ext ⟨u, v⟩
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
      Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hq, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hs _ hq, Or.inr ⟨rfl, rfl⟩⟩
  rw [h]
  refine Finset.card_pair fun h' => hn _ hq ?_
  exact congrArg Prod.fst h'

theorem card_pairs (S : Finset (ℤ × ℤ)) : (pairs S).card = 2 * (edges S).card := by
  unfold edges
  refine card_image_mk (pairs S) (fun q hq => ?_) (fun q hq => (mem_pairs.1 hq).2.1)
  rw [mem_pairs] at hq ⊢
  exact ⟨⟨hq.1.2, hq.1.1⟩, king_symm.1 hq.2⟩

theorem level_eq (n : ℕ) (p : ℤ × ℤ) : level n p = lev 0 ((n : ℤ) - 1) p := by
  unfold level lev; rw [sub_zero, sub_zero]

theorem card_ringPairs (n : ℕ) (S : Finset (ℤ × ℤ)) :
    (ringPairs 0 ((n : ℤ) - 1) S).card = 2 * (ringEdges n S).card := by
  unfold ringEdges
  simp only [level_eq]
  refine card_image_mk (ringPairs 0 ((n : ℤ) - 1) S) (fun q hq => ?_) (fun q hq => ?_)
  · unfold ringPairs at hq ⊢
    rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨⟨hq.1.2, hq.1.1⟩, king_symm.1 hq.2.1, hq.2.2.symm⟩
  · unfold ringPairs at hq
    rw [Finset.mem_filter] at hq
    exact hq.2.1.1

theorem card_track {lo hi : ℤ} {m : ℕ} (h : hi = lo + 2 + m) :
    (track lo hi).card = 4 * (m + 1) := by
  have e : track lo hi = (Finset.Icc (lo + 1) hi ×ˢ Finset.Icc (lo + 1) hi) \
      (Finset.Icc (lo + 2) (hi - 1) ×ˢ Finset.Icc (lo + 2) (hi - 1)) := by
    ext p
    unfold track
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc]
    omega
  have hs : Finset.Icc (lo + 2) (hi - 1) ×ˢ Finset.Icc (lo + 2) (hi - 1) ⊆
      Finset.Icc (lo + 1) hi ×ˢ Finset.Icc (lo + 1) hi := by
    intro p
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have := Finset.card_sdiff_add_card_eq_card hs
  rw [← e, Finset.card_product, Finset.card_product, Int.card_Icc, Int.card_Icc,
    show (hi - 1 + 1 - (lo + 2)).toNat = m by omega,
    show (hi + 1 - (lo + 1)).toNat = m + 2 by omega] at this
  nlinarith

/-- For a sparse set on the board of side `n ≥ 3` at most `4 (n - 2)` edges have an end of
level 0 or 1. -/
theorem ring_loss {n : ℕ} (hn : 3 ≤ n) {S : Finset (ℤ × ℤ)} (hS : Sparse S) (hB : S ⊆ board n) :
    (ringEdges n S).card ≤ 4 * (n - 2) := by
  have hB' : ∀ p ∈ S, (0 ≤ p.1 ∧ p.1 ≤ (n : ℤ) - 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ (n : ℤ) - 1) := by
    intro p hp
    have := hB hp
    unfold board at this
    rwa [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at this
  have h1 := ringPairs_le hS (lo := 0) (hi := (n : ℤ) - 1) (by omega) hB'
  rw [card_ringPairs, card_track (m := n - 3) (by omega)] at h1
  omega

/-! ### Peeling -/

theorem b_step (k : ℕ) : b (k + 4) = 4 * (k + 2) + b k := by
  have e : (k + 4) ^ 2 = k ^ 2 + 8 * k + 16 := by ring
  have h : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  unfold b
  rw [e, show (k + 4) % 2 = k % 2 by omega, show (k + 4) % 4 = k % 4 by omega]
  have h2 : k % 2 = 1 → k ^ 2 % 2 = 1 := by
    intro hk; rw [Nat.pow_mod, hk]
  split_ifs with h1 h3
  · have := h2 h1; omega
  · omega
  · omega

theorem peel : ∀ (n : ℕ) (lo hi : ℤ) (S : Finset (ℤ × ℤ)), hi = lo + n - 1 → Sparse S →
    (∀ p ∈ S, (lo ≤ p.1 ∧ p.1 ≤ hi) ∧ (lo ≤ p.2 ∧ p.2 ≤ hi)) → (pairs S).card ≤ 2 * b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lo hi S hh hS hB
  -- the pairs split into those at the ring and those inside
  have hsplit : (pairs S).card ≤ (ringPairs lo hi S).card +
      (pairs (S.filter fun p => 2 ≤ lev lo hi p)).card := by
    rw [← Finset.card_union_add_card_inter]
    refine le_trans (Finset.card_le_card ?_) (Nat.le_add_right _ _)
    intro q hq
    rw [mem_pairs] at hq
    rw [Finset.mem_union]
    by_cases h : lev lo hi q.1 ≤ 1 ∨ lev lo hi q.2 ≤ 1
    · left
      unfold ringPairs
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨hq.1, hq.2, h⟩
    · right
      rw [mem_pairs, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨⟨hq.1.1, by omega⟩, ⟨hq.1.2, by omega⟩⟩, hq.2⟩
  have hS' : Sparse (S.filter fun p => 2 ≤ lev lo hi p) := by
    refine ⟨fun p hp q hq r hr => hS.1 p (Finset.mem_of_mem_filter p hp) q
      (Finset.mem_of_mem_filter q hq) r (Finset.mem_of_mem_filter r hr), fun p hp => ?_⟩
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (hS.2 p (Finset.mem_of_mem_filter p hp))
  have hB' : ∀ p ∈ S.filter (fun p => 2 ≤ lev lo hi p),
      (lo + 2 ≤ p.1 ∧ p.1 ≤ hi - 2) ∧ (lo + 2 ≤ p.2 ∧ p.2 ≤ hi - 2) := by
    intro p hp
    have h2 := (Finset.mem_filter.1 hp).2
    unfold lev at h2
    omega
  -- small sides
  rcases Nat.lt_or_ge n 4 with hn | hn
  · have hin : (pairs (S.filter fun p => 2 ≤ lev lo hi p)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have := hB' _ (mem_pairs.1 hq).1.1
      omega
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have h0 : (pairs S).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have h := mem_pairs.1 hq
        have b1 := hB _ h.1.1
        have b2 := hB _ h.1.2
        have b3 := (king_iff _ _).1 h.2
        omega
      omega
    · have hr := ringPairs_le hS (lo := lo) (hi := hi) (by omega) hB
      have hn3 : n = 2 ∨ n = 3 := by omega
      rcases hn3 with rfl | rfl
      · have hc : (track lo hi).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro p hp q hq
          unfold track at hp hq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
          apply Prod.ext <;> push_cast at hh <;> omega
        have hb : b 2 = 1 := by decide
        omega
      · rw [card_track (m := 0) (by push_cast at hh ⊢; omega)] at hr
        have hb : b 3 = 4 := by decide
        omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have hr := ringPairs_le hS (lo := lo) (hi := hi) (by omega) hB
    rw [card_track (m := k + 1) (by push_cast at hh ⊢; omega)] at hr
    have hi' := ih k (by omega) (lo + 2) (hi - 2) _ (by push_cast at hh ⊢; omega) hS' hB'
    rw [b_step]
    omega

/-- A sparse set on the board of side `n` has at most `b n` edges. -/
theorem edge_bound_all {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : Sparse S) (hB : S ⊆ board n) :
    (edges S).card ≤ b n := by
  have h := peel n 0 ((n : ℤ) - 1) S (by omega) hS (by
    intro p hp
    have := hB hp
    unfold board at this
    rwa [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at this)
  rw [card_pairs] at h
  omega

/-- For odd `n` a sparse set on the board of side `n` has at most `(n ^ 2 - 1) / 2` edges. -/
theorem edge_bound {n : ℕ} (hn : n % 2 = 1) {S : Finset (ℤ × ℤ)} (hS : Sparse S)
    (hB : S ⊆ board n) : (edges S).card ≤ (n ^ 2 - 1) / 2 := by
  have h := edge_bound_all hS hB
  unfold b at h
  rwa [ite_eq_left hn] at h

/-- A system: every cell of the set has exactly two neighbors in the set, and these are not
neighbors of each other. (The empty set is allowed here.) -/
def IsSystem (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, (S.filter (King p)).card = 2 ∧
    ∀ q ∈ S, ∀ r ∈ S, King p q → King p r → ¬ King q r

theorem IsSystem.sparse {S : Finset (ℤ × ℤ)} (h : IsSystem S) : Sparse S :=
  ⟨fun p hp q hq r hr hh => (h p hp).2 q hq r hr hh.1 hh.2.2 hh.2.1, fun p hp => (h p hp).1.le⟩

/-- A system has as many edges as cells. -/
theorem IsSystem.card_edges {S : Finset (ℤ × ℤ)} (h : IsSystem S) :
    (edges S).card = S.card := by
  have h1 : (pairs S).card = ∑ w ∈ S, (S.filter (King w)).card := by
    unfold pairs
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl fun w hw => (h w hw).1, Finset.sum_const, smul_eq_mul,
    card_pairs] at h1
  omega

/-- A system on the board of side `n` has at most `b n` cells. -/
theorem system_bound {n : ℕ} {S : Finset (ℤ × ℤ)} (h : IsSystem S) (hB : S ⊆ board n) :
    S.card ≤ b n := by
  rw [← h.card_edges]
  exact edge_bound_all h.sparse hB

/-- `C` is the set of the cells of an induced cycle on the board of side `n`: its cells can be
numbered by the integers modulo some `L ≥ 3` such that two of them are neighbors if and only if
their numbers are consecutive modulo `L`. -/
def IsInducedCycle (n : ℕ) (C : Finset (ℤ × ℤ)) : Prop :=
  C ⊆ board n ∧ ∃ L : ℕ, 3 ≤ L ∧ ∃ f : ZMod L → ℤ × ℤ, Function.Injective f ∧
    (∀ c, c ∈ C ↔ ∃ i, f i = c) ∧ ∀ i j, King (f i) (f j) ↔ (j = i + 1 ∨ i = j + 1)

theorem natCast_ne_zero {L k : ℕ} (hk : 0 < k) (hL : k < L) : (k : ZMod L) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hk h) (by omega)

/-- An induced cycle with at least four cells is a system. -/
theorem IsInducedCycle.isSystem {n : ℕ} {C : Finset (ℤ × ℤ)} (h : IsInducedCycle n C)
    (h4 : 4 ≤ C.card) : IsSystem C := by
  obtain ⟨_, L, hL, f, inj, mem, adj⟩ := h
  have : NeZero L := ⟨by omega⟩
  have hc : C.card = L := by
    have : C = Finset.univ.image f := by ext c; rw [mem]; simp
    rw [this, Finset.card_image_of_injective _ inj, Finset.card_univ, ZMod.card]
  have h1 : (1 : ZMod L) ≠ 0 := by
    have := natCast_ne_zero (L := L) (k := 1) (by norm_num) (by omega); exact_mod_cast this
  have h2 : (2 : ZMod L) ≠ 0 := by
    have := natCast_ne_zero (L := L) (k := 2) (by norm_num) (by omega); exact_mod_cast this
  have h3 : (3 : ZMod L) ≠ 0 := by
    have := natCast_ne_zero (L := L) (k := 3) (by norm_num) (by omega); exact_mod_cast this
  intro p hp
  obtain ⟨i, rfl⟩ := (mem _).1 hp
  constructor
  · have : C.filter (King (f i)) = {f (i + 1), f (i - 1)} := by
      ext c
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, mem]
      constructor
      · rintro ⟨⟨j, rfl⟩, hk⟩
        rcases (adj i j).1 hk with e | e
        · left; rw [e]
        · right; rw [e, add_sub_cancel_right]
      · rintro (rfl | rfl)
        · exact ⟨⟨_, rfl⟩, (adj _ _).2 (Or.inl rfl)⟩
        · exact ⟨⟨_, rfl⟩, (adj _ _).2 (Or.inr (by ring))⟩
    rw [this]
    refine Finset.card_pair fun e => h2 ?_
    linear_combination inj e
  · intro q hq r hr hpq hpr hqr
    obtain ⟨j, rfl⟩ := (mem _).1 hq
    obtain ⟨k, rfl⟩ := (mem _).1 hr
    rcases (adj _ _).1 hpq with e | e <;> rcases (adj _ _).1 hpr with e' | e' <;>
    rcases (adj _ _).1 hqr with e'' | e''
    · exact h1 (by linear_combination e' - e - e'')
    · exact h1 (by linear_combination e - e' - e'')
    · exact h3 (by linear_combination -e - e' - e'')
    · exact h1 (by linear_combination e'' - e - e')
    · exact h1 (by linear_combination e'' - e - e')
    · exact h3 (by linear_combination -e - e' - e'')
    · exact h1 (by linear_combination e - e' - e'')
    · exact h1 (by linear_combination e' - e - e'')

/-- An induced cycle with at least four cells on the board of side `n` has at most `b n`
cells. -/
theorem cycle_bound {n : ℕ} {C : Finset (ℤ × ℤ)} (h : IsInducedCycle n C) (h4 : 4 ≤ C.card) :
    C.card ≤ b n :=
  system_bound (h.isSystem h4) h.1

/-! ### The upper bound of Theorem A from the structure theorem

Theorem 4.1 of the paper (the structure theorem) is not proved here. Its statement for the board of
side `n` is the proposition `Structure n`, and the theorems of this section have it as a named
hypothesis. The definitions `a`, `dring` and `outer` have the same text as in `Cycles.lean`. -/

/-- The greatest number of cells of an induced cycle on the board of side `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {L : ℕ | ∃ C : Finset (ℤ × ℤ), IsInducedCycle n C ∧ C.card = L}

/-- The D-ring: all cells of level 0 except the four corner cells and (2,0), (3,0), (4,0),
together with (2,1) and (4,1). -/
def dring (n : ℕ) : Finset (ℤ × ℤ) :=
  ((board n).filter fun p => level n p = 0 ∧ p ∉ ({(0, 0), (0, (n : ℤ) - 1), ((n : ℤ) - 1, 0),
    ((n : ℤ) - 1, (n : ℤ) - 1), (2, 0), (3, 0), (4, 0)} : Finset (ℤ × ℤ))) ∪ {(2, 1), (4, 1)}

/-- The cells of `C` of the levels 0 and 1. -/
def outer (n : ℕ) (C : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := C.filter fun p => level n p ≤ 1

/-- The eight symmetries of the board of side `n`. -/
def syms (n : ℕ) : List (ℤ × ℤ → ℤ × ℤ) :=
  [fun p => p, fun p => ((n : ℤ) - 1 - p.1, p.2), fun p => (p.1, (n : ℤ) - 1 - p.2),
    fun p => ((n : ℤ) - 1 - p.1, (n : ℤ) - 1 - p.2), fun p => (p.2, p.1),
    fun p => ((n : ℤ) - 1 - p.2, p.1), fun p => (p.2, (n : ℤ) - 1 - p.1),
    fun p => ((n : ℤ) - 1 - p.2, (n : ℤ) - 1 - p.1)]

/-- Every component of `S` has a cell of level 0 or 1: every non-empty part of `S` that contains
with each of its cells the neighbors of this cell in `S` (a union of components) has such a
cell. -/
def Reaches (n : ℕ) (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ P : Finset (ℤ × ℤ), P ⊆ S → P.Nonempty → (∀ p ∈ P, ∀ q ∈ S, King p q → q ∈ P) →
    ∃ p ∈ P, level n p ≤ 1

/-- The statement of Theorem 4.1 for the board of side `n`: a system (non-empty) with at least
`b n - 2` cells, each component of which has a cell of level 0 or 1, has exactly `b n - 2` cells,
is a single cycle, and up to a symmetry of the board its cells of the levels 0 and 1 are the
D-ring. The paper proves it for `n = 1 mod 4`, `n ≥ 13`, and `n = 2 mod 4`, `n ≥ 14`. -/
def Structure (n : ℕ) : Prop :=
  ∀ U : Finset (ℤ × ℤ), U ⊆ board n → U.Nonempty → IsSystem U → Reaches n U →
    b n - 2 ≤ U.card →
      U.card = b n - 2 ∧ IsInducedCycle n U ∧ ∃ σ ∈ syms n, outer n U = (dring n).image σ

/-- Equation (3) of the paper. -/
theorem b_sub_four {n : ℕ} (hn : 4 ≤ n) : b n = b (n - 4) + 4 * (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have := b_step k
  rw [Nat.add_sub_cancel]
  omega

theorem king_shift (p q : ℤ × ℤ) (d : ℤ) :
    King (p.1 - d, p.2 - d) (q.1 - d, q.2 - d) ↔ King p q := by
  rw [king_iff, king_iff]
  constructor <;> intro h <;> dsimp only at h ⊢ <;> omega

/-- An induced cycle without cells of the levels 0 and 1 is, moved by (-2,-2), an induced cycle
on the board of side `n - 4`. -/
theorem IsInducedCycle.inner {n : ℕ} {C : Finset (ℤ × ℤ)} (h : IsInducedCycle n C)
    (hl : ∀ p ∈ C, 2 ≤ level n p) :
    IsInducedCycle (n - 4) (C.image fun p => (p.1 - 2, p.2 - 2)) ∧
      (C.image fun p : ℤ × ℤ => (p.1 - 2, p.2 - 2)).card = C.card := by
  obtain ⟨hB, L, hL, f, inj, mem, adj⟩ := h
  have hinj : Function.Injective fun p : ℤ × ℤ => (p.1 - 2, p.2 - 2) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) (by omega)
  refine ⟨⟨?_, L, hL, fun i => ((f i).1 - 2, (f i).2 - 2), fun i j hij => inj (hinj hij), ?_, ?_⟩,
    Finset.card_image_of_injective _ hinj⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    have h1 := hB hp
    have h2 := hl p hp
    unfold board at h1 ⊢
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h1 ⊢
    unfold level at h2
    dsimp only
    omega
  · intro c
    constructor
    · intro hc
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨i, rfl⟩ := (mem p).1 hp
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.2 ⟨f i, (mem _).2 ⟨i, rfl⟩, rfl⟩
  · intro i j
    rw [← adj i j]
    exact king_shift (f i) (f j) 2

/-- From the proof of Theorem A: an induced cycle with at least `b n - 2` cells on the board of
side `n ≥ 5` has a cell of level 0 or 1, since otherwise it has at most `b (n - 4)` cells. -/
theorem IsInducedCycle.exists_outer {n : ℕ} (hn : 5 ≤ n) {C : Finset (ℤ × ℤ)}
    (h : IsInducedCycle n C) (hc : b n - 2 ≤ C.card) : ∃ p ∈ C, level n p ≤ 1 := by
  by_contra hne
  push Not at hne
  have hl : ∀ p ∈ C, 2 ≤ level n p := fun p hp => by have := hne p hp; omega
  obtain ⟨h1, h2⟩ := h.inner hl
  have e := b_sub_four (n := n) (by omega)
  have h4 : 4 ≤ C.card := by omega
  have := cycle_bound h1 (by rw [h2]; exact h4)
  rw [h2] at this
  omega

/-- An induced cycle has one component; so with at least `b n - 2` cells it satisfies the
condition on the components in Theorem 4.1. -/
theorem IsInducedCycle.reaches {n : ℕ} (hn : 5 ≤ n) {C : Finset (ℤ × ℤ)}
    (h : IsInducedCycle n C) (hc : b n - 2 ≤ C.card) : Reaches n C := by
  intro P hP hne hcl
  obtain ⟨p, hp, hlev⟩ := h.exists_outer hn hc
  refine ⟨p, ?_, hlev⟩
  obtain ⟨_, L, hL, f, inj, mem, adj⟩ := h
  have : NeZero L := ⟨by omega⟩
  obtain ⟨q, hq⟩ := hne
  obtain ⟨i, rfl⟩ := (mem q).1 (hP hq)
  have step : ∀ k : ℕ, f (i + k) ∈ P := by
    intro k
    induction k with
    | zero => simpa using hq
    | succ k ih =>
      have hk : King (f (i + k)) (f (i + k + 1)) := (adj _ _).2 (Or.inl rfl)
      have := hcl _ ih _ ((mem _).2 ⟨_, rfl⟩) hk
      rwa [Nat.cast_succ, ← add_assoc]
  obtain ⟨j, rfl⟩ := (mem p).1 hp
  have := step (j - i).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- The upper bound of Theorem A, from Theorem 4.1: no induced cycle on the board of side `n` has
more than `b n - 2` cells. -/
theorem card_le_of_structure {n : ℕ} (hn : 5 ≤ n) (hS : Structure n) {C : Finset (ℤ × ℤ)}
    (h : IsInducedCycle n C) : C.card ≤ b n - 2 := by
  by_contra hlt
  have hc : b n - 2 ≤ C.card := by omega
  have e := b_sub_four (n := n) (by omega)
  have h4 : 4 ≤ C.card := by omega
  have hne : C.Nonempty := Finset.card_pos.1 (by omega)
  have := (hS C h.1 hne (h.isSystem h4) (h.reaches hn hc) hc).1
  omega

theorem card_le_a {n : ℕ} {C : Finset (ℤ × ℤ)} (h : IsInducedCycle n C) : C.card ≤ a n := by
  refine le_csSup ⟨(board n).card, ?_⟩ ⟨C, h, rfl⟩
  rintro _ ⟨D, hD, rfl⟩
  exact Finset.card_le_card hD.1

theorem a_le_of_structure {n : ℕ} (hn : 5 ≤ n) (hS : Structure n) : a n ≤ b n - 2 := by
  unfold a
  rcases Set.eq_empty_or_nonempty
    {L : ℕ | ∃ C : Finset (ℤ × ℤ), IsInducedCycle n C ∧ C.card = L} with h0 | h0
  · rw [h0, csSup_empty]
    exact bot_le
  · refine csSup_le h0 ?_
    rintro _ ⟨C, hC, rfl⟩
    exact card_le_of_structure hn hS hC

/-- Theorem A in the form `a n = b n - 2`, from Theorem 4.1 (`hS`) and a cycle with `b n - 2`
cells (`hex`). -/
theorem theoremA_of_structure {n : ℕ} (hn : 5 ≤ n) (hS : Structure n)
    (hex : ∃ C : Finset (ℤ × ℤ), IsInducedCycle n C ∧ C.card = b n - 2) : a n = b n - 2 := by
  obtain ⟨C, hC, hc⟩ := hex
  exact le_antisymm (a_le_of_structure hn hS) (hc ▸ card_le_a hC)

/-- Theorem A for `n = 1 mod 4`, `n ≥ 13`, from Theorem 4.1 (`hS`). The hypothesis `hex` is
proved in `Cycles.lean` (`exists_cycle_one`). -/
theorem theoremA_one {n : ℕ} (h1 : n % 4 = 1) (hn : 13 ≤ n) (hS : Structure n)
    (hex : ∃ C : Finset (ℤ × ℤ), IsInducedCycle n C ∧ 2 * C.card + 5 = n ^ 2) :
    a n = (n ^ 2 - 5) / 2 := by
  obtain ⟨C, hC, hc⟩ := hex
  have hb : b n - 2 = (n ^ 2 - 5) / 2 := by
    unfold b
    rw [ite_eq_left (by omega)]
    omega
  rw [← hb]
  exact theoremA_of_structure (by omega) hS ⟨C, hC, by omega⟩

/-- Theorem A for `n = 2 mod 4`, `n ≥ 14`, from Theorem 4.1 (`hS`). The hypothesis `hex` is
proved in `Cycles.lean` (`exists_cycle_two`). -/
theorem theoremA_two {n : ℕ} (h1 : n % 4 = 2) (hn : 14 ≤ n) (hS : Structure n)
    (hex : ∃ C : Finset (ℤ × ℤ), IsInducedCycle n C ∧ 2 * C.card + 6 = n ^ 2) :
    a n = n ^ 2 / 2 - 3 := by
  obtain ⟨C, hC, hc⟩ := hex
  have hb : b n - 2 = n ^ 2 / 2 - 3 := by
    unfold b
    rw [ite_eq_right (by omega), ite_eq_left h1]
    omega
  rw [← hb]
  exact theoremA_of_structure (by omega) hS ⟨C, hC, by omega⟩

#print axioms local_check
#print axioms ring_loss
#print axioms edge_bound_all
#print axioms edge_bound
#print axioms system_bound
#print axioms cycle_bound
#print axioms b_sub_four
#print axioms IsInducedCycle.exists_outer
#print axioms card_le_of_structure
#print axioms a_le_of_structure
#print axioms theoremA_of_structure
#print axioms theoremA_one
#print axioms theoremA_two

end KingLoss
