import Mathlib

/-!
# Fixed-point ball arithmetic with certified `exp`, `cos`, `sin`

A *ball* is a pair of integers `(c, e)`; at scale `S : ℕ` it represents the set of reals `x` with
`|x·S - c| ≤ e`.  All operations below are computable on integers (so that the kernel can run
them) and each comes with a soundness lemma `mem_…`.  The transcendental functions are obtained
from the Taylor polynomial with Mathlib's remainder bound `Complex.exp_bound` on `|x| ≤ 1`, followed
by repeated squaring (`exp`) or angle doubling (`cos`, `sin`).
-/

namespace Laue.Lower

/-- absolute value on `ℤ`, in a kernel-friendly form -/
def iabs (n : ℤ) : ℤ := if n < 0 then -n else n

lemma iabs_eq (n : ℤ) : iabs n = |n| := by
  unfold iabs
  split_ifs with h
  · rw [abs_of_neg h]
  · rw [abs_of_nonneg (not_lt.mp h)]

lemma iabs_cast (n : ℤ) : ((iabs n : ℤ) : ℝ) = |(n : ℝ)| := by
  rw [iabs_eq]; push_cast; rfl

/-- a ball `(centre, radius)` in fixed point -/
abbrev Ball := ℤ × ℤ

/-- `x` lies in the ball `b` at scale `S`: `|x·S - c| ≤ e`. -/
def Mem (S : ℕ) (x : ℝ) (b : Ball) : Prop := |x * S - b.1| ≤ b.2

lemma Mem.radius_nonneg {S : ℕ} {x : ℝ} {b : Ball} (h : Mem S x b) : (0 : ℝ) ≤ b.2 :=
  (abs_nonneg _).trans h

/-- floor division: `⌊a/d⌋ ≤ a/d < ⌊a/d⌋ + 1`. -/
lemma ediv_bounds (a : ℤ) {d : ℤ} (hd : 0 < d) :
    ((a / d : ℤ) : ℝ) ≤ (a : ℝ) / d ∧ (a : ℝ) / d < ((a / d : ℤ) : ℝ) + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((a / d * d : ℤ) : ℝ) ≤ a := by exact_mod_cast Int.ediv_mul_le a hd.ne'
  have h2 : (a : ℝ) < ((a / d + 1) * d : ℤ) := by exact_mod_cast Int.lt_ediv_add_one_mul_self a hd
  push_cast at h1 h2
  constructor
  · rw [le_div_iff₀ hd']; exact h1
  · rw [div_lt_iff₀ hd']; exact h2

/-- the ball of the rational `n/d` -/
def bofFrac (S : ℕ) (n : ℤ) (d : ℕ) : Ball := ((n * S) / d, 1)

lemma mem_bofFrac (S : ℕ) (n : ℤ) {d : ℕ} (hd : 0 < d) : Mem S ((n : ℝ) / d) (bofFrac S n d) := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := ediv_bounds (n * S) hd'
  have e : (n : ℝ) / d * S = ((n * S : ℤ) : ℝ) / ((d : ℤ) : ℝ) := by push_cast; ring
  simp only [Mem, bofFrac]
  rw [e, abs_le]
  push_cast at h1 h2 ⊢
  constructor <;> linarith

def bzero : Ball := (0, 0)
def bone (S : ℕ) : Ball := (S, 0)
def badd (a b : Ball) : Ball := (a.1 + b.1, a.2 + b.2)
def bsub (a b : Ball) : Ball := (a.1 - b.1, a.2 + b.2)
def bneg (a : Ball) : Ball := (-a.1, a.2)
def bscale (n : ℤ) (a : Ball) : Ball := (n * a.1, iabs n * a.2)
def bwiden (a : Ball) (e : ℤ) : Ball := (a.1, a.2 + e)
def bmul (S : ℕ) (a b : Ball) : Ball :=
  ((a.1 * b.1) / S, (iabs a.1 * b.2 + iabs b.1 * a.2 + a.2 * b.2) / S + 2)
def bdiv (a : Ball) (k : ℕ) : Ball := (a.1 / k, a.2 / k + 2)

lemma mem_bzero (S : ℕ) : Mem S 0 bzero := by simp [Mem, bzero]
lemma mem_bone (S : ℕ) : Mem S 1 (bone S) := by simp [Mem, bone]

lemma mem_badd {S : ℕ} {x y : ℝ} {a b : Ball} (hx : Mem S x a) (hy : Mem S y b) :
    Mem S (x + y) (badd a b) := by
  simp only [Mem, badd] at *
  push_cast
  have : (x + y) * S - (a.1 + b.1) = (x * S - a.1) + (y * S - b.1) := by ring
  rw [this]; exact (abs_add_le _ _).trans (add_le_add hx hy)

lemma mem_bsub {S : ℕ} {x y : ℝ} {a b : Ball} (hx : Mem S x a) (hy : Mem S y b) :
    Mem S (x - y) (bsub a b) := by
  simp only [Mem, bsub] at *
  push_cast
  have : (x - y) * S - (a.1 - b.1) = (x * S - a.1) - (y * S - b.1) := by ring
  rw [this]; exact (abs_sub _ _).trans (add_le_add hx hy)

lemma mem_bneg {S : ℕ} {x : ℝ} {a : Ball} (hx : Mem S x a) : Mem S (-x) (bneg a) := by
  simp only [Mem, bneg] at *
  push_cast
  have : -x * S - -(a.1 : ℝ) = -(x * S - a.1) := by ring
  rw [this, abs_neg]; exact hx

lemma mem_bscale {S : ℕ} {x : ℝ} {a : Ball} (n : ℤ) (hx : Mem S x a) :
    Mem S (n * x) (bscale n a) := by
  simp only [Mem, bscale] at *
  push_cast
  have : (n : ℝ) * x * S - n * a.1 = n * (x * S - a.1) := by ring
  rw [this, abs_mul, iabs_cast]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

lemma mem_bwiden {S : ℕ} {x y : ℝ} {a : Ball} {e : ℤ} (hx : Mem S x a)
    (hxy : |y - x| * S ≤ e) : Mem S y (bwiden a e) := by
  simp only [Mem, bwiden] at *
  push_cast
  have : y * S - a.1 = (y - x) * S + (x * S - a.1) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
  linarith

lemma mem_bmul {S : ℕ} (hS : 0 < S) {x y : ℝ} {a b : Ball} (hx : Mem S x a) (hy : Mem S y b) :
    Mem S (x * y) (bmul S a b) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hSz : (0 : ℤ) < S := by exact_mod_cast hS
  have ha2 := hx.radius_nonneg
  have hb2 := hy.radius_nonneg
  simp only [Mem, bmul] at *
  set E : ℤ := iabs a.1 * b.2 + iabs b.1 * a.2 + a.2 * b.2 with hE
  obtain ⟨c1, c2⟩ := ediv_bounds (a.1 * b.1) hSz
  obtain ⟨e1, e2⟩ := ediv_bounds E hSz
  have key : |x * S * (y * S) - a.1 * b.1| ≤ (E : ℝ) := by
    have : x * S * (y * S) - a.1 * b.1
        = a.1 * (y * S - b.1) + b.1 * (x * S - a.1) + (x * S - a.1) * (y * S - b.1) := by ring
    rw [this, hE]
    push_cast
    rw [iabs_cast, iabs_cast]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ha2
  have key2 : |x * y * S - (a.1 * b.1 : ℝ) / S| ≤ (E : ℝ) / S := by
    have : x * y * S - (a.1 * b.1 : ℝ) / S = (x * S * (y * S) - a.1 * b.1) / S := by
      field_simp
    rw [this, abs_div, abs_of_pos hS']
    exact div_le_div_of_nonneg_right key hS'.le
  push_cast at c1 c2 e1 e2 ⊢
  rw [abs_le] at key2 ⊢
  constructor <;> linarith [key2.1, key2.2]

lemma mem_bdiv {S : ℕ} {x : ℝ} {a : Ball} {k : ℕ} (hk : 0 < k) (hx : Mem S x a) :
    Mem S (x / k) (bdiv a k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  simp only [Mem, bdiv] at *
  obtain ⟨c1, c2⟩ := ediv_bounds a.1 hkz
  obtain ⟨e1, e2⟩ := ediv_bounds a.2 hkz
  have key : |x / k * S - (a.1 : ℝ) / k| ≤ (a.2 : ℝ) / k := by
    have : x / k * S - (a.1 : ℝ) / k = (x * S - a.1) / k := by field_simp
    rw [this, abs_div, abs_of_pos hk']
    exact div_le_div_of_nonneg_right hx hk'.le
  push_cast at c1 c2 e1 e2 ⊢
  rw [abs_le] at key ⊢
  constructor <;> linarith [key.1, key.2]

/-- sum of a list of balls -/
def bsum : List Ball → Ball
  | [] => bzero
  | b :: l => badd b (bsum l)

lemma mem_bsum {S : ℕ} {α : Type*} (l : List α) (x : α → ℝ) (b : α → Ball)
    (h : ∀ a ∈ l, Mem S (x a) (b a)) : Mem S (l.map x).sum (bsum (l.map b)) := by
  induction l with
  | nil => simpa [bsum] using mem_bzero S
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, bsum]
    exact mem_badd (h a List.mem_cons_self) (ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

/-! ## rational bounds extracted from a ball -/

def blo (S : ℕ) (b : Ball) : ℚ := ((b.1 - b.2 : ℤ) : ℚ) / S
def bhi (S : ℕ) (b : Ball) : ℚ := ((b.1 + b.2 : ℤ) : ℚ) / S
def babs (S : ℕ) (b : Ball) : ℚ := ((iabs b.1 + b.2 : ℤ) : ℚ) / S

lemma Mem.lo_le {S : ℕ} (hS : 0 < S) {x : ℝ} {b : Ball} (h : Mem S x b) : ((blo S b : ℚ) : ℝ) ≤ x := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  simp only [Mem, blo] at *
  push_cast
  rw [div_le_iff₀ hS']
  linarith [(abs_le.mp h).1]

lemma Mem.le_hi {S : ℕ} (hS : 0 < S) {x : ℝ} {b : Ball} (h : Mem S x b) : x ≤ ((bhi S b : ℚ) : ℝ) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  simp only [Mem, bhi] at *
  push_cast
  rw [le_div_iff₀ hS']
  linarith [(abs_le.mp h).2]

lemma Mem.abs_le {S : ℕ} (hS : 0 < S) {x : ℝ} {b : Ball} (h : Mem S x b) :
    |x| ≤ ((babs S b : ℚ) : ℝ) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  simp only [Mem, babs] at *
  push_cast
  rw [le_div_iff₀ hS', iabs_cast]
  have h1 : |x| * S = |x * S| := by rw [abs_mul, abs_of_pos hS']
  rw [h1]
  have : x * S = (x * S - b.1) + b.1 := by ring
  calc |x * S| = |(x * S - b.1) + b.1| := by rw [← this]
    _ ≤ |x * S - b.1| + |(b.1 : ℝ)| := abs_add_le _ _
    _ ≤ |(b.1 : ℝ)| + b.2 := by linarith

end Laue.Lower
