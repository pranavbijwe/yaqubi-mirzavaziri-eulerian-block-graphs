import Init.Grind
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Lean.Grind

namespace YaqubiEulerianQ1

/-! ## Explicit coordinates for the Step 4 inclusion-exclusion family -/

/-- Coordinate of `u_i` for a bit vector `eps : Fin r -> Bool`, `r >= 3`. -/
def pos (r : Nat) (eps : Fin r -> Bool) (i : Fin r) : Int :=
  if i.val = 0 then
    (if eps i then 4 else -1)
  else if i.val + 1 = r then
    (if eps i then -2 else 2 * (r : Int) - 1)
  else
    (if eps i then 2 * (i.val : Int) + 4 else 2 * (i.val : Int) + 1)

theorem pos_eq_of_zero {r : Nat} (eps : Fin r -> Bool) (i : Fin r) (h0 : i.val = 0) :
    pos r eps i = (if eps i then 4 else -1) := by
  unfold pos
  simp [h0]

theorem pos_eq_of_last {r : Nat} (eps : Fin r -> Bool) (i : Fin r)
    (h0 : i.val = 0 -> False) (hl : i.val + 1 = r) :
    pos r eps i = (if eps i then -2 else 2 * (r : Int) - 1) := by
  have h0' : ¬ (i.val = 0) := fun h => h0 h
  unfold pos
  simp [h0', hl]

theorem pos_eq_of_mid {r : Nat} (eps : Fin r -> Bool) (i : Fin r)
    (h0 : i.val = 0 -> False) (hl : i.val + 1 = r -> False) :
    pos r eps i = (if eps i then 2 * (i.val : Int) + 4 else 2 * (i.val : Int) + 1) := by
  have h0' : ¬ (i.val = 0) := fun h => h0 h
  have hl' : ¬ (i.val + 1 = r) := fun h => hl h
  unfold pos
  simp [h0', hl']

/-- The three index types (first, last, middle) are mutually exclusive for `r >= 3`. -/
theorem pos_ne_self {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool) (i : Fin r) :
    pos r eps i ≠ 0 := by
  have hi : i.val < r := i.isLt
  unfold pos
  split
  · split <;> omega
  · split
    · split <;> omega
    · split <;> omega

/-- Coordinates of distinct `u_i` are pairwise distinct for all `r >= 3`. -/
theorem pos_injective {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool)
    {i j : Fin r} (hij : i ≠ j) : pos r eps i ≠ pos r eps j := by
  have hi : i.val < r := i.isLt
  have hj : j.val < r := j.isLt
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases h_i0 : i.val = 0
  · by_cases h_j0 : j.val = 0
    · omega
    · by_cases h_jl : j.val + 1 = r
      · rw [pos_eq_of_zero eps i h_i0,
            pos_eq_of_last eps j (fun h => h_j0 h) h_jl]
        split <;> split <;> omega
      · rw [pos_eq_of_zero eps i h_i0,
            pos_eq_of_mid eps j (fun h => h_j0 h) (fun h => h_jl h)]
        split <;> split <;> omega
  · by_cases h_il : i.val + 1 = r
    · by_cases h_j0 : j.val = 0
      · rw [pos_eq_of_last eps i (fun h => h_i0 h) h_il,
            pos_eq_of_zero eps j h_j0]
        split <;> split <;> omega
      · by_cases h_jl : j.val + 1 = r
        · omega
        · rw [pos_eq_of_last eps i (fun h => h_i0 h) h_il,
              pos_eq_of_mid eps j (fun h => h_j0 h) (fun h => h_jl h)]
          split <;> split <;> omega
    · by_cases h_j0 : j.val = 0
      · rw [pos_eq_of_mid eps i (fun h => h_i0 h) (fun h => h_il h),
            pos_eq_of_zero eps j h_j0]
        split <;> split <;> omega
      · by_cases h_jl : j.val + 1 = r
        · rw [pos_eq_of_mid eps i (fun h => h_i0 h) (fun h => h_il h),
              pos_eq_of_last eps j (fun h => h_j0 h) h_jl]
          split <;> split <;> omega
        · rw [pos_eq_of_mid eps i (fun h => h_i0 h) (fun h => h_il h),
              pos_eq_of_mid eps j (fun h => h_j0 h) (fun h => h_jl h)]
          split <;> split <;> omega

/-- Together with the coordinate `0` of `z`, all `r + 1` coordinates are distinct. -/
theorem pos_and_zero_pairwise_distinct {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool) :
    (forall i : Fin r, pos r eps i ≠ 0) ∧
    (forall i j : Fin r, i ≠ j -> pos r eps i ≠ pos r eps j) :=
  ⟨pos_ne_self hr eps, fun _ _ h => pos_injective hr eps h⟩


/-! ## Exact ascent indicators along `z -> u_0 -> ... -> u_{r-1} -> z` -/

/-- Initial edge `z -> u_0`: ascent iff `eps_0 = true`. -/
theorem asc_init {r : Nat} (_hr : 3 <= r) (eps : Fin r -> Bool) (i : Fin r)
    (h0 : i.val = 0) : (0 : Int) < pos r eps i ↔ eps i = true := by
  rw [pos_eq_of_zero eps i h0]
  cases eps i <;> simp

/-- Middle edge `u_i -> u_{i+1}` when `u_i = u_0` (`i = 0`). -/
theorem asc_mid_zero {r : Nat} (_hr : 3 <= r) (eps : Fin r -> Bool)
    (i j : Fin r) (hi0 : i.val = 0) (hj : j.val = 1) :
    pos r eps i < pos r eps j ↔ ¬ (eps i = true ∧ eps j = false) := by
  have hjval : j.val < r := j.isLt
  have hj_mid : j.val + 1 = r -> False := by omega
  have hj0 : j.val = 0 -> False := by omega
  rw [pos_eq_of_zero eps i hi0,
      pos_eq_of_mid eps j hj0 hj_mid]
  simp only [hj]
  cases eps i <;> cases eps j <;> simp <;> omega

/-- Middle edge `u_i -> u_{i+1}` for the interior positions `1 <= i <= r - 3`. -/
theorem asc_mid_interior {r : Nat} (_hr : 3 <= r) (eps : Fin r -> Bool)
    (i j : Fin r) (hi0 : i.val = 0 -> False) (hij : j.val = i.val + 1)
    (hjlt : j.val + 1 < r) :
    pos r eps i < pos r eps j ↔ ¬ (eps i = true ∧ eps j = false) := by
  have hi_val_lt : i.val < r := i.isLt
  have hj_val_lt : j.val < r := j.isLt
  have hi_last : i.val + 1 = r -> False := by omega
  have hj_mid : j.val + 1 = r -> False := by omega
  have hj0 : j.val = 0 -> False := by omega
  have hi : (i.val : Int) = (i.val : Int) := rfl
  rw [pos_eq_of_mid eps i hi0 hi_last,
      pos_eq_of_mid eps j hj0 hj_mid]
  cases eps i <;> cases eps j <;> simp [hij] <;> omega

/-- Unified middle ascent indicator for every `0 <= i <= r - 3`. -/
theorem asc_mid {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool)
    (i j : Fin r) (hij : j.val = i.val + 1) (hjlt : j.val + 1 < r) :
    pos r eps i < pos r eps j ↔ ¬ (eps i = true ∧ eps j = false) := by
  by_cases h0 : i.val = 0
  · have hj1 : j.val = 1 := by omega
    exact asc_mid_zero hr eps i j h0 hj1
  · exact asc_mid_interior hr eps i j (fun h => h0 h) hij hjlt

/-- Penultimate edge `u_{r-2} -> u_{r-1}`: ascent iff both bits are `false`. -/
theorem asc_penult {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool)
    (i j : Fin r) (hi1 : i.val = 0 -> False) (hij : j.val = i.val + 1)
    (hjlast : j.val + 1 = r) :
    pos r eps i < pos r eps j ↔ (eps i = false ∧ eps j = false) := by
  have hi_lt : i.val < r := i.isLt
  have hi_last : i.val + 1 = r -> False := by omega
  have hj0 : j.val = 0 -> False := by omega
  have hij' : i.val + 2 = r := by omega
  rw [pos_eq_of_mid eps i hi1 hi_last,
      pos_eq_of_last eps j hj0 hjlast]
  have hi_val : (i.val : Int) = (r : Int) - 2 := by omega
  cases eps i <;> cases eps j <;> simp [hi_val] <;> omega

/-- Final edge `u_{r-1} -> z` (coordinate `0`): ascent iff `eps_{r-1} = true`. -/
theorem asc_final {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool)
    (j : Fin r) (hj0 : j.val = 0 -> False) (hjlast : j.val + 1 = r) :
    pos r eps j < (0 : Int) ↔ eps j = true := by
  rw [pos_eq_of_last eps j hj0 hjlast]
  cases eps j <;> simp <;> omega

/-- Combined terminal contribution on the last two bits. -/
def terminalAsc (a b : Bool) : Nat :=
  (if (a = false ∧ b = false) then 1 else 0) + (if b = true then 1 else 0)

theorem terminal_asc {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool)
    (i j : Fin r) (hi : i.val = 0 -> False) (hij : j.val = i.val + 1)
    (hjlast : j.val + 1 = r) :
    (if pos r eps i < pos r eps j then 1 else 0) +
      (if pos r eps j < (0 : Int) then 1 else 0) =
    terminalAsc (eps i) (eps j) := by
  have h1 := asc_penult hr eps i j hi hij hjlast
  have h2 := asc_final hr eps j (by omega) hjlast
  simp [terminalAsc, h1, h2]



/-! ## Inclusion-exclusion alternating sum and cancellation -/

/-- Append one coordinate `b` to a bit vector `g : Fin r -> Bool`. -/
def snoc {r : Nat} (g : Fin r -> Bool) (b : Bool) : Fin (r + 1) -> Bool :=
  fun i => if h : i.val < r then g ⟨i.val, h⟩ else b

@[simp] theorem snoc_castSucc {r : Nat} (g : Fin r -> Bool) (b : Bool) (i : Fin r) :
    snoc g b (Fin.castSucc i) = g i := by
  unfold snoc
  simp [i.isLt]

@[simp] theorem snoc_last {r : Nat} (g : Fin r -> Bool) (b : Bool) :
    snoc g b (Fin.last r) = b := by
  unfold snoc
  simp

/-- Flip the coordinate `j` of a bit vector. -/
def flipAt {r : Nat} (j : Fin r) (eps : Fin r -> Bool) : Fin r -> Bool :=
  fun i => if i.val = j.val then !(eps i) else eps i

@[simp] theorem flipAt_self {r : Nat} (j : Fin r) (eps : Fin r -> Bool) :
    flipAt j (flipAt j eps) = eps := by
  funext i
  unfold flipAt
  by_cases h : i.val = j.val <;> simp [h]

theorem flipAt_castSucc_snoc {r : Nat} (j : Fin r) (g : Fin r -> Bool) (b : Bool) :
    flipAt (Fin.castSucc j) (snoc g b) = snoc (flipAt j g) b := by
  funext i
  unfold flipAt snoc
  by_cases hl : i.val < r
  · have hi : i = Fin.castSucc ⟨i.val, hl⟩ := Fin.ext rfl
    rw [hi]
    simp [hl]
  · have hval : i.val = r := by have := i.isLt; omega
    have hi : i = Fin.last r := Fin.ext (by simpa using hval)
    rw [hi]
    have hj : j.val < r := j.isLt
    have hne : ¬ (r = j.val) := by omega
    simp [Fin.val_castSucc, hne]

theorem flipAt_last_snoc {r : Nat} (g : Fin r -> Bool) (b : Bool) :
    flipAt (Fin.last r) (snoc g b) = snoc g (!b) := by
  funext i
  unfold flipAt snoc
  by_cases hl : i.val < r
  · have hne : ¬ (i.val = r) := by omega
    simp [hl, hne]
  · have hval : i.val = r := by have := i.isLt; omega
    have hi : i = Fin.last r := Fin.ext (by simpa using hval)
    rw [hi]
    simp

/-- Alternating inclusion-exclusion sum over all bit vectors in `{0,1}^r`. -/
def altSum (R : Type) [CommRing R] : (r : Nat) -> ((Fin r -> Bool) -> R) -> R
  | 0, f => f (fun i => Fin.elim0 i)
  | r + 1, f => altSum R r (fun g => f (snoc g false) - f (snoc g true))

theorem altSum_congr (R : Type) [CommRing R] (r : Nat)
    (f g : (Fin r -> Bool) -> R) (h : forall eps, f eps = g eps) :
    altSum R r f = altSum R r g := by
  induction r with
  | zero =>
      exact h _
  | succ r ih =>
      unfold altSum
      apply ih
      intro eps
      rw [h, h]

theorem altSum_zero (R : Type) [CommRing R] (r : Nat) :
    altSum R r (fun _ => (0 : R)) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      unfold altSum
      have h0 : (fun g : Fin r -> Bool =>
          (fun _ : Fin (r + 1) -> Bool => (0 : R)) (snoc g false) -
          (fun _ : Fin (r + 1) -> Bool => (0 : R)) (snoc g true)) =
          (fun _ : Fin r -> Bool => (0 : R)) := by
        funext g; grind
      rw [h0, ih]

/-- Cancellation: if `f` is invariant under flipping coordinate `j`, then its
alternating sum over `{0,1}^r` vanishes. -/
theorem altSum_cancel (R : Type) [CommRing R] (r : Nat)
    (j : Fin r) (f : (Fin r -> Bool) -> R)
    (hf : forall eps, f (flipAt j eps) = f eps) :
    altSum R r f = 0 := by
  induction r with
  | zero =>
      exact Fin.elim0 j
  | succ r ih =>
      unfold altSum
      by_cases hj : j.val = r
      · -- `j` is the last coordinate
        have hjlast : j = Fin.last r := Fin.ext (by simpa using hj)
        subst hjlast
        have hzero : (fun g : Fin r -> Bool =>
            f (snoc g false) - f (snoc g true)) = (fun _ => (0 : R)) := by
          funext g
          have h1 : f (snoc g true) = f (snoc g false) := by
            have hflip : snoc g true = flipAt (Fin.last r) (snoc g false) := by
              rw [flipAt_last_snoc]
              simp
            rw [hflip]
            exact hf (snoc g false)
          rw [h1]
          grind
        rw [hzero]
        exact altSum_zero R r
      · -- `j` is an earlier coordinate
        have hjlt : j.val < r := by have := j.isLt; omega
        let j' : Fin r := ⟨j.val, hjlt⟩
        have hcast : Fin.castSucc j' = j := Fin.ext rfl
        have hind : forall g : Fin r -> Bool,
            (fun h : Fin r -> Bool =>
              f (snoc h false) - f (snoc h true)) (flipAt j' g) =
            (fun h : Fin r -> Bool =>
              f (snoc h false) - f (snoc h true)) g := by
          intro g
          have hf' : snoc (flipAt j' g) false = flipAt j (snoc g false) := by
            rw [← hcast]
            exact (flipAt_castSucc_snoc j' g false).symm
          have hf'' : snoc (flipAt j' g) true = flipAt j (snoc g true) := by
            rw [← hcast]
            exact (flipAt_castSucc_snoc j' g true).symm
          dsimp
          rw [hf', hf'']
          rw [hf (snoc g false), hf (snoc g true)]
        exact ih j' (fun g => f (snoc g false) - f (snoc g true)) hind



/-! ## `2 x 2` transfer matrix over an arbitrary commutative ring -/

structure Mat2 (R : Type) where
  a00 : R
  a01 : R
  a10 : R
  a11 : R

def Mat2.one (R : Type) [Zero R] [One R] : Mat2 R :=
  { a00 := 1, a01 := 0, a10 := 0, a11 := 1 }

def Mat2.mul {R : Type} [CommRing R] (A B : Mat2 R) : Mat2 R :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10
    a01 := A.a00 * B.a01 + A.a01 * B.a11
    a10 := A.a10 * B.a00 + A.a11 * B.a10
    a11 := A.a10 * B.a01 + A.a11 * B.a11 }

def Mat2.pow {R : Type} [CommRing R] (A : Mat2 R) : Nat -> Mat2 R
  | 0 => Mat2.one R
  | n + 1 => Mat2.mul (Mat2.pow A n) A

/-- The transfer matrix `M(t) = [[t, -t], [1, -t]]`. -/
def transM {R : Type} [CommRing R] (t : R) : Mat2 R :=
  { a00 := t, a01 := -t, a10 := 1, a11 := -t }

theorem Mat2.ext' {R : Type} {A B : Mat2 R}
    (h00 : A.a00 = B.a00) (h01 : A.a01 = B.a01)
    (h10 : A.a10 = B.a10) (h11 : A.a11 = B.a11) : A = B := by
  cases A; cases B; simp_all

/-- Scalar square identity `M(t)^2 = t (t - 1) I_2`. -/
theorem transM_sq {R : Type} [CommRing R] (t : R) :
    Mat2.mul (transM t) (transM t) =
      { a00 := t * (t - 1), a01 := 0, a10 := 0, a11 := t * (t - 1) } := by
  apply Mat2.ext' <;> simp [Mat2.mul, transM] <;> grind

theorem one_mul {R : Type} [CommRing R] (A : Mat2 R) :
    Mat2.mul (Mat2.one R) A = A := by
  apply Mat2.ext' <;> simp [Mat2.mul, Mat2.one] <;> grind

theorem mul_one {R : Type} [CommRing R] (A : Mat2 R) :
    Mat2.mul A (Mat2.one R) = A := by
  apply Mat2.ext' <;> simp [Mat2.mul, Mat2.one] <;> grind

theorem mul_assoc_mat {R : Type} [CommRing R] (A B C : Mat2 R) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  apply Mat2.ext' <;> simp [Mat2.mul] <;> grind

theorem pow_succ_mat {R : Type} [CommRing R] (A : Mat2 R) (n : Nat) :
    Mat2.pow A (n + 1) = Mat2.mul (Mat2.pow A n) A := rfl

theorem pow_zero_mat {R : Type} [CommRing R] (A : Mat2 R) :
    Mat2.pow A 0 = Mat2.one R := rfl

/-! ## Combinatorial ascent weight and the prefix transfer identity -/

/-- Sign of a bit: `+1` for `false`, `-1` for `true`. -/
def bitSign (R : Type) [CommRing R] (b : Bool) : R :=
  if b then -1 else 1

@[simp] theorem bitSign_false (R : Type) [CommRing R] : bitSign R false = 1 := rfl
@[simp] theorem bitSign_true (R : Type) [CommRing R] : bitSign R true = -1 := rfl

/-- Initial ascent indicator `z -> u_0`. -/
def initAsc (b : Bool) : Nat := if b then 1 else 0

/-- Middle ascent indicator `u_i -> u_{i+1}`. -/
def midAsc (a b : Bool) : Nat := if (a = true ∧ b = false) then 0 else 1

/-- Prefix ascent count on a bit vector of length `n`: initial edge plus all
consecutive middle edges inside the prefix. -/
def prefixExp : (n : Nat) -> (Fin n -> Bool) -> Nat
  | 0, _ => 0
  | 1, g => initAsc (g (Fin.last 0))
  | m + 2, g =>
      prefixExp (m + 1) (fun i : Fin (m + 1) => g (Fin.castSucc i)) +
      midAsc (g (Fin.castSucc (Fin.last m))) (g (Fin.last (m + 1)))

/-- Appending a final bit adds exactly the last middle ascent. -/
theorem prefixExp_snoc (n : Nat) (g : Fin (n + 1) -> Bool) (b : Bool) :
    prefixExp (n + 2) (snoc g b) =
      prefixExp (n + 1) g + midAsc (g (Fin.last n)) b := by
  cases n with
  | zero =>
      simp [prefixExp, snoc, initAsc, midAsc, Fin.last]
  | succ n =>
      rw [show prefixExp (n + 1 + 2) (snoc g b) =
          prefixExp (n + 1 + 1) (fun i : Fin (n + 1 + 1) => snoc g b (Fin.castSucc i)) +
          midAsc (snoc g b (Fin.castSucc (Fin.last (n + 1))))
            (snoc g b (Fin.last (n + 1 + 1))) from rfl]
      have hprefix : (fun i : Fin (n + 1 + 1) => snoc g b (Fin.castSucc i)) = g := by
        funext i
        exact snoc_castSucc g b i
      rw [hprefix, snoc_castSucc, snoc_last]

/-- Prefix weight: `t` raised to the prefix ascent count of `snoc g b`. -/
def prefWeight (R : Type) [CommRing R] (t : R) (n : Nat) (b : Bool)
    (g : Fin n -> Bool) : R :=
  t ^ prefixExp (n + 1) (snoc g b)

theorem prefWeight_snoc (R : Type) [CommRing R] (t : R) (n : Nat) (b a : Bool)
    (g : Fin n -> Bool) :
    prefWeight R t (n + 1) b (snoc g a) =
      prefWeight R t n a g * t ^ midAsc a b := by
  unfold prefWeight
  have hlast : (snoc g a) (Fin.last n) = a := snoc_last g a
  have h := prefixExp_snoc n (snoc g a) b
  rw [h, hlast, Semiring.pow_add]

theorem altSum_sub (R : Type) [CommRing R] (r : Nat)
    (f g : (Fin r -> Bool) -> R) :
    altSum R r (fun e => f e - g e) = altSum R r f - altSum R r g := by
  induction r with
  | zero => simp [altSum]
  | succ r ih =>
      unfold altSum
      have h : (fun h : Fin r -> Bool =>
          (fun e => f e - g e) (snoc h false) - (fun e => f e - g e) (snoc h true))
          = (fun h =>
              (f (snoc h false) - f (snoc h true)) -
              (g (snoc h false) - g (snoc h true))) := by
        funext h
        grind
      rw [h]
      rw [ih (fun h => f (snoc h false) - f (snoc h true))
             (fun h => g (snoc h false) - g (snoc h true))]

theorem altSum_mul_right (R : Type) [CommRing R] (r : Nat)
    (f : (Fin r -> Bool) -> R) (c : R) :
    altSum R r (fun e => f e * c) = altSum R r f * c := by
  induction r with
  | zero => simp [altSum]
  | succ r ih =>
      unfold altSum
      have h : (fun g : Fin r -> Bool =>
          (fun e => f e * c) (snoc g false) - (fun e => f e * c) (snoc g true))
          = (fun g => (f (snoc g false) - f (snoc g true)) * c) := by
        funext g
        grind
      rw [h]
      exact ih (fun g => f (snoc g false) - f (snoc g true))

/-- Prefix transfer vector over the last bit `b ∈ {false, true}`. -/
def Pvec (R : Type) [CommRing R] (t : R) : Nat -> Bool -> R
  | 0, b => bitSign R b * t ^ initAsc b
  | n + 1, b =>
      Pvec R t n false * (bitSign R b * t ^ midAsc false b) +
      Pvec R t n true * (bitSign R b * t ^ midAsc true b)

theorem Pvec_eq_explicit (R : Type) [CommRing R] (t : R) (n : Nat) (b : Bool) :
    Pvec R t n b =
      bitSign R b * altSum R n (fun g => prefWeight R t n b g) := by
  induction n generalizing b with
  | zero =>
      simp [Pvec, altSum, prefWeight, prefixExp, snoc]
  | succ n ih =>
      unfold Pvec
      rw [ih false, ih true]
      have hAlt :
          altSum R (n + 1) (fun g => prefWeight R t (n + 1) b g) =
            (altSum R n (fun g => prefWeight R t n false g)) * t ^ midAsc false b -
            (altSum R n (fun g => prefWeight R t n true g)) * t ^ midAsc true b := by
        rw [show altSum R (n + 1) (fun g => prefWeight R t (n + 1) b g) =
            altSum R n (fun g' => prefWeight R t (n + 1) b (snoc g' false) -
              prefWeight R t (n + 1) b (snoc g' true)) from rfl]
        have h : (fun g' : Fin n -> Bool =>
            prefWeight R t (n + 1) b (snoc g' false) -
            prefWeight R t (n + 1) b (snoc g' true)) =
            (fun g' => prefWeight R t n false g' * t ^ midAsc false b -
              prefWeight R t n true g' * t ^ midAsc true b) := by
          funext g'
          rw [prefWeight_snoc, prefWeight_snoc]
        rw [h, altSum_sub, altSum_mul_right, altSum_mul_right]
      rw [hAlt]
      simp only [bitSign_false, bitSign_true]
      grind

/-! ## Row-vector transfer and the matrix product identity -/

def v0vec {R : Type} [CommRing R] (t : R) : R × R := (1, -t)
def wvec {R : Type} [CommRing R] (t : R) : R × R := (0, 1 - t)

def dotVec {R : Type} [CommRing R] (v w : R × R) : R := v.1 * w.1 + v.2 * w.2

def rowMul {R : Type} [CommRing R] (v : R × R) (A : Mat2 R) : R × R :=
  (v.1 * A.a00 + v.2 * A.a10, v.1 * A.a01 + v.2 * A.a11)

def vecOfFun {R : Type} (f : Bool -> R) : R × R := (f false, f true)

theorem rowMul_one {R : Type} [CommRing R] (v : R × R) :
    rowMul v (Mat2.one R) = v := by
  apply Prod.ext <;> simp [rowMul, Mat2.one] <;> grind

theorem rowMul_mul {R : Type} [CommRing R] (v : R × R) (A B : Mat2 R) :
    rowMul (rowMul v A) B = rowMul v (Mat2.mul A B) := by
  apply Prod.ext <;> simp [rowMul, Mat2.mul] <;> grind

theorem Pvec_vec_step (R : Type) [CommRing R] (t : R) (n : Nat) :
    vecOfFun (Pvec R t (n + 1)) =
      rowMul (vecOfFun (Pvec R t n)) (transM t) := by
  apply Prod.ext <;>
    simp [vecOfFun, Pvec, rowMul, transM, bitSign, midAsc,
      Semiring.pow_zero, Semiring.pow_succ] <;> grind

theorem Pvec_vec_pow (R : Type) [CommRing R] (t : R) (n : Nat) :
    vecOfFun (Pvec R t n) =
      rowMul (v0vec t) (Mat2.pow (transM t) n) := by
  induction n with
  | zero =>
      apply Prod.ext <;>
        simp [vecOfFun, Pvec, v0vec, rowMul, Mat2.pow, Mat2.one, bitSign, initAsc,
          Semiring.pow_zero, Semiring.pow_succ] <;> grind
  | succ n ih =>
      rw [Pvec_vec_step R t n, ih]
      have hpow : Mat2.pow (transM t) (n + 1) =
          Mat2.mul (Mat2.pow (transM t) n) (transM t) := rfl
      rw [hpow]
      exact rowMul_mul (v0vec t) (Mat2.pow (transM t) n) (transM t)

/-! ## The combinatorial polynomial `F_r(t)` and its transfer evaluation -/

/-- Total ascent count along `z -> u_0 -> ... -> u_{r-1} -> z` for a bit vector
of length `r` (`r >= 3`; values for `r < 3` are dummy zeroes). -/
def cycleExp : (r : Nat) -> (Fin r -> Bool) -> Nat
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 0
  | s + 3, eps =>
      prefixExp (s + 2) (fun i : Fin (s + 2) => eps (Fin.castSucc i)) +
      terminalAsc (eps (Fin.castSucc (Fin.last (s + 1)))) (eps (Fin.last (s + 2)))

/-- `F_r(t) = sum_{eps in {0,1}^r} (-1)^|eps| t^{asc(D_C(eps))}`. -/
def F (R : Type) [CommRing R] (t : R) (r : Nat) : R :=
  altSum R r (fun eps => t ^ cycleExp r eps)

theorem pow_cycleExp_snoc_snoc (R : Type) [CommRing R] (t : R) (s : Nat)
    (g' : Fin (s + 1) -> Bool) (a b : Bool) :
    t ^ cycleExp (s + 3) (snoc (snoc g' a) b) =
      prefWeight R t (s + 1) a g' * t ^ terminalAsc a b := by
  have hcyc : cycleExp (s + 3) (snoc (snoc g' a) b) =
      prefixExp (s + 2) (snoc g' a) + terminalAsc a b := by
    rw [show cycleExp (s + 3) (snoc (snoc g' a) b) =
        prefixExp (s + 2) (fun i : Fin (s + 2) => snoc (snoc g' a) b (Fin.castSucc i)) +
        terminalAsc (snoc (snoc g' a) b (Fin.castSucc (Fin.last (s + 1))))
          (snoc (snoc g' a) b (Fin.last (s + 2))) from rfl]
    have hop : (fun i : Fin (s + 2) => snoc (snoc g' a) b (Fin.castSucc i)) = snoc g' a := by
      funext i
      exact snoc_castSucc (snoc g' a) b i
    rw [hop, snoc_castSucc, snoc_last, snoc_last]
  rw [hcyc, Semiring.pow_add]
  unfold prefWeight
  rfl

theorem F_eq_contract_s (R : Type) [CommRing R] (t : R) (s : Nat) :
    F R t (s + 3) =
      Pvec R t (s + 1) false *
        (t ^ terminalAsc false false - t ^ terminalAsc false true) +
      Pvec R t (s + 1) true *
        (t ^ terminalAsc true false - t ^ terminalAsc true true) := by
  let bf : R := t ^ terminalAsc false false - t ^ terminalAsc false true
  let bt : R := t ^ terminalAsc true false - t ^ terminalAsc true true
  let Af : R := altSum R (s + 1) (fun g => prefWeight R t (s + 1) false g)
  let At : R := altSum R (s + 1) (fun g => prefWeight R t (s + 1) true g)
  have hstep : F R t (s + 3) =
      altSum R (s + 1) (fun g' : Fin (s + 1) -> Bool =>
        (prefWeight R t (s + 1) false g' * bf) -
        (prefWeight R t (s + 1) true g' * bt)) := by
    unfold F
    rw [show altSum R (s + 3) (fun eps => t ^ cycleExp (s + 3) eps) =
        altSum R (s + 1) (fun g' : Fin (s + 1) -> Bool =>
          (t ^ cycleExp (s + 3) (snoc (snoc g' false) false) -
           t ^ cycleExp (s + 3) (snoc (snoc g' false) true)) -
          (t ^ cycleExp (s + 3) (snoc (snoc g' true) false) -
           t ^ cycleExp (s + 3) (snoc (snoc g' true) true))) from rfl]
    apply altSum_congr
    intro g'
    rw [pow_cycleExp_snoc_snoc, pow_cycleExp_snoc_snoc,
        pow_cycleExp_snoc_snoc, pow_cycleExp_snoc_snoc]
    simp only [bf, bt]
    grind
  rw [hstep]
  have hlin : altSum R (s + 1) (fun g' : Fin (s + 1) -> Bool =>
        (prefWeight R t (s + 1) false g' * bf) -
        (prefWeight R t (s + 1) true g' * bt)) = Af * bf - At * bt := by
    rw [altSum_sub, altSum_mul_right, altSum_mul_right]
  rw [hlin]
  have hPf : Pvec R t (s + 1) false = Af := by
    rw [Pvec_eq_explicit R t (s + 1) false]
    simp [Af, bitSign] <;> grind
  have hPt : Pvec R t (s + 1) true = -At := by
    rw [Pvec_eq_explicit R t (s + 1) true]
    simp [At, bitSign] <;> grind
  rw [hPf, hPt]
  simp only [bf, bt, terminalAsc]
  grind

theorem F_eq_pvec_true (R : Type) [CommRing R] (t : R) (r : Nat) (hr : 3 <= r) :
    F R t r = Pvec R t (r - 2) true * (1 - t) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
  rw [F_eq_contract_s R t s]
  have hsub : s + 3 - 2 = s + 1 := by omega
  rw [hsub]
  simp only [terminalAsc]
  grind

theorem mul_pow_comm (R : Type) [CommRing R] (a b : R) (n : Nat) :
    (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp [Semiring.pow_zero, Semiring.one_mul]
  | succ n ih =>
      rw [Semiring.pow_succ, ih, Semiring.pow_succ, Semiring.pow_succ]
      grind

theorem pow_add_comm (R : Type) [CommRing R] (a : R) (m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp [Semiring.pow_zero, Semiring.mul_one]
  | succ n ih =>
      rw [show m + (n + 1) = (m + n) + 1 by omega, Semiring.pow_succ, ih,
          Semiring.pow_succ]
      grind

/-- Diagonal `2 x 2` matrix. -/
def diagMat (R : Type) [Zero R] (c : R) : Mat2 R :=
  { a00 := c, a01 := 0, a10 := 0, a11 := c }

theorem diagMat_mul (R : Type) [CommRing R] (c d : R) :
    Mat2.mul (diagMat R c) (diagMat R d) = diagMat R (c * d) := by
  apply Mat2.ext' <;> simp [Mat2.mul, diagMat] <;> grind

theorem diagMat_mul_transM (R : Type) [CommRing R] (c t : R) :
    Mat2.mul (diagMat R c) (transM t) =
      { a00 := c * t, a01 := -c * t, a10 := c, a11 := -c * t } := by
  apply Mat2.ext' <;> simp [Mat2.mul, diagMat, transM] <;> grind

theorem transM_sq_diag (R : Type) [CommRing R] (t : R) :
    Mat2.mul (transM t) (transM t) = diagMat R (t * (t - 1)) := by
  rw [transM_sq]
  apply Mat2.ext' <;> simp [diagMat]

theorem pow_transM_even (R : Type) [CommRing R] (t : R) (k : Nat) :
    Mat2.pow (transM t) (2 * k) = diagMat R ((t * (t - 1)) ^ k) := by
  induction k with
  | zero =>
      apply Mat2.ext' <;> simp [Mat2.pow, Mat2.one, diagMat, Semiring.pow_zero]
  | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ_mat, pow_succ_mat,
          ih, mul_assoc_mat, transM_sq_diag, diagMat_mul, Semiring.pow_succ]

theorem pow_transM_odd (R : Type) [CommRing R] (t : R) (k : Nat) :
    Mat2.pow (transM t) (2 * k + 1) =
      Mat2.mul (diagMat R ((t * (t - 1)) ^ k)) (transM t) := by
  rw [pow_succ_mat, pow_transM_even]

theorem F_eq_matrix (R : Type) [CommRing R] (t : R) (r : Nat) (hr : 3 <= r) :
    F R t r =
      dotVec (rowMul (v0vec t) (Mat2.pow (transM t) (r - 2))) (wvec t) := by
  rw [F_eq_pvec_true R t r hr]
  have hp := congrArg Prod.snd (Pvec_vec_pow R t (r - 2))
  have hsec : Pvec R t (r - 2) true =
      (rowMul (v0vec t) (Mat2.pow (transM t) (r - 2))).2 := by
    simpa [vecOfFun] using hp
  rw [hsec]
  simp [dotVec, wvec]
  grind

theorem F_matrix_odd_step (R : Type) [CommRing R] (t : R) (k : Nat) :
    dotVec (rowMul (v0vec t)
      (Mat2.mul (diagMat R ((t * (t - 1)) ^ k)) (transM t))) (wvec t) =
      - ((t * (t - 1)) ^ k * t * (t - 1) ^ 2) := by
  unfold dotVec rowMul Mat2.mul diagMat transM v0vec wvec
  simp only
  grind

theorem F_matrix_even_step (R : Type) [CommRing R] (t : R) (k : Nat) :
    dotVec (rowMul (v0vec t) (diagMat R ((t * (t - 1)) ^ k))) (wvec t) =
      (t * (t - 1)) ^ k * t * (t - 1) := by
  unfold dotVec rowMul diagMat v0vec wvec
  simp only
  grind

theorem F_closed_odd (R : Type) [CommRing R] (t : R) (q : Nat) (hq : 1 <= q) :
    F R t (2 * q + 1) = - (t ^ q * (t - 1) ^ (q + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
      F_eq_matrix R t (2 * k + 3) (by omega),
      show 2 * k + 3 - 2 = 2 * k + 1 by omega,
      pow_transM_odd, F_matrix_odd_step]
  have hl : (t * (t - 1)) ^ k * t * (t - 1) ^ 2 =
      (t * (t - 1)) ^ k * (t * (t - 1)) * (t - 1) := by grind
  rw [hl, ← Semiring.pow_succ (t * (t - 1)) k, mul_pow_comm]
  rw [show k + 1 + 1 = (k + 1) + 1 by omega, Semiring.pow_succ (t - 1) (k + 1)]
  grind

theorem F_closed_even (R : Type) [CommRing R] (t : R) (q : Nat) (hq : 2 <= q) :
    F R t (2 * q) = t ^ q * (t - 1) ^ q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hk : 1 <= k := by omega
  rw [show 2 * (k + 1) = 2 * k + 2 by omega,
      F_eq_matrix R t (2 * k + 2) (by omega),
      show 2 * k + 2 - 2 = 2 * k by omega,
      pow_transM_even, F_matrix_even_step]
  have hl : (t * (t - 1)) ^ k * t * (t - 1) =
      (t * (t - 1)) ^ k * (t * (t - 1)) := by grind
  rw [hl, ← Semiring.pow_succ (t * (t - 1)) k, mul_pow_comm]

/-! ## The symmetric complement sum `S_r(t)` and nonvanishing -/

theorem altSum_mul_left (R : Type) [CommRing R] (r : Nat)
    (c : R) (f : (Fin r -> Bool) -> R) :
    altSum R r (fun e => c * f e) = c * altSum R r f := by
  have h : (fun e => c * f e) = (fun e => f e * c) := by
    funext e
    grind
  rw [h, altSum_mul_right]
  grind

/-- The complementary (dual) ascent sum `sum (-1)^|eps| t^{r+1-asc}`. -/
def Fdual (R : Type) [CommRing R] (t : R) (r : Nat) : R :=
  altSum R r (fun eps => t ^ (r + 1 - cycleExp r eps))

/-- The full symmetric sum `S_r(t) = F_r(t) + Fdual_r(t)`. -/
def S (R : Type) [CommRing R] (t : R) (r : Nat) : R :=
  F R t r + Fdual R t r

theorem midAsc_le_one (a b : Bool) : midAsc a b ≤ 1 := by
  unfold midAsc
  split <;> omega

theorem terminalAsc_le_two (a b : Bool) : terminalAsc a b ≤ 2 := by
  unfold terminalAsc
  split <;> split <;> omega

theorem prefixExp_le : (n : Nat) -> (g : Fin n -> Bool) -> prefixExp n g ≤ n
  | 0, _ => by simp [prefixExp]
  | 1, g => by
      unfold prefixExp initAsc
      split <;> omega
  | m + 2, g => by
      unfold prefixExp
      have ih := prefixExp_le (m + 1) (fun i : Fin (m + 1) => g (Fin.castSucc i))
      have hm := midAsc_le_one (g (Fin.castSucc (Fin.last m))) (g (Fin.last (m + 1)))
      omega

theorem cycleExp_le (r : Nat) (hr : 3 <= r) (eps : Fin r -> Bool) :
    cycleExp r eps ≤ r + 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
  have hpre := prefixExp_le (s + 2) (fun i : Fin (s + 2) => eps (Fin.castSucc i))
  have hterm := terminalAsc_le_two
    (eps (Fin.castSucc (Fin.last (s + 1)))) (eps (Fin.last (s + 2)))
  have hcyc : cycleExp (s + 3) eps =
      prefixExp (s + 2) (fun i : Fin (s + 2) => eps (Fin.castSucc i)) +
      terminalAsc (eps (Fin.castSucc (Fin.last (s + 1)))) (eps (Fin.last (s + 2))) := rfl
  omega

theorem one_pow_comm (R : Type) [CommRing R] (n : Nat) : (1 : R) ^ n = 1 := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih => rw [Semiring.pow_succ, ih, Semiring.one_mul]

theorem pow_mul_inv_pow_eq {K : Type} [Field K] (t : K) (ht : t ≠ 0)
    (N e : Nat) (he : e ≤ N) :
    t ^ N * (t⁻¹) ^ e = t ^ (N - e) := by
  have hp1 : t ^ N = t ^ (N - e) * t ^ e := by
    have h := pow_add_comm K t (N - e) e
    have hN' : (N - e) + e = N := by omega
    rw [hN'] at h
    exact h
  have hp2 : t ^ e * (t⁻¹) ^ e = 1 := by
    rw [← mul_pow_comm K t (t⁻¹) e]
    have hmul : t * t⁻¹ = 1 := Field.mul_inv_cancel ht
    rw [hmul, one_pow_comm]
  rw [hp1]
  have hassoc : t ^ (N - e) * t ^ e * (t⁻¹) ^ e =
      t ^ (N - e) * (t ^ e * (t⁻¹) ^ e) := by grind
  rw [hassoc, hp2, Semiring.mul_one]

theorem Fdual_eq_inv {K : Type} [Field K] (t : K) (ht : t ≠ 0)
    (r : Nat) (hr : 3 <= r) :
    Fdual K t r = t ^ (r + 1) * F K t⁻¹ r := by
  unfold Fdual F
  have hterm : ∀ eps : Fin r -> Bool,
      t ^ (r + 1 - cycleExp r eps) = t ^ (r + 1) * (t⁻¹) ^ (cycleExp r eps) := by
    intro eps
    exact (pow_mul_inv_pow_eq t ht (r + 1) (cycleExp r eps)
      (cycleExp_le r hr eps)).symm
  calc altSum K r (fun eps => t ^ (r + 1 - cycleExp r eps))
      = altSum K r (fun eps => t ^ (r + 1) * (t⁻¹) ^ (cycleExp r eps)) := by
        apply altSum_congr
        intro eps
        exact hterm eps
    _ = t ^ (r + 1) * altSum K r (fun eps => (t⁻¹) ^ (cycleExp r eps)) := by
        rw [altSum_mul_left]

theorem S_eq_field {K : Type} [Field K] (t : K) (ht : t ≠ 0)
    (r : Nat) (hr : 3 <= r) :
    S K t r = F K t r + t ^ (r + 1) * F K t⁻¹ r := by
  unfold S
  rw [Fdual_eq_inv t ht r hr]

theorem pow_one_comm (R : Type) [CommRing R] (a : R) : a ^ 1 = a := by
  rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]

theorem pow_eq_mul_pred (R : Type) [CommRing R] (a : R) (q : Nat) (hq : 1 <= q) :
    a ^ q = a * a ^ (q - 1) := by
  have h := pow_add_comm R a 1 (q - 1)
  have hq' : 1 + (q - 1) = q := by omega
  rw [hq', pow_one_comm] at h
  exact h

theorem neg_pow_comm (R : Type) [CommRing R] (a : R) (n : Nat) :
    (-a) ^ n = (-1) ^ n * a ^ n := by
  induction n with
  | zero => simp [Semiring.pow_zero, Semiring.one_mul]
  | succ n ih =>
      rw [Semiring.pow_succ, ih, Semiring.pow_succ (-1), Semiring.pow_succ a]
      grind

theorem inv_sub_one_pow {K : Type} [Field K] (t : K) (ht : t ≠ 0) (n : Nat) :
    (t⁻¹ - 1) ^ n = (-1) ^ n * (t - 1) ^ n * (t⁻¹) ^ n := by
  have hbase : t⁻¹ - 1 = -((t - 1) * t⁻¹) := by
    have h := Field.mul_inv_cancel ht
    grind
  rw [hbase, neg_pow_comm, mul_pow_comm]
  grind

theorem Fdual_odd_product {K : Type} [Field K] (t : K) (ht : t ≠ 0)
    (q : Nat) (_hq : 1 <= q) :
    t ^ (2 * q + 2) * ((t⁻¹) ^ q * (t⁻¹ - 1) ^ (q + 1)) =
      (-1) ^ (q + 1) * (t * (t - 1) ^ (q + 1)) := by
  rw [inv_sub_one_pow t ht (q + 1)]
  have hpow : (t⁻¹) ^ q * (t⁻¹) ^ (q + 1) = (t⁻¹) ^ (2 * q + 1) := by
    rw [← pow_add_comm K (t⁻¹) q (q + 1)]
    have hq' : q + (q + 1) = 2 * q + 1 := by omega
    rw [hq']
  have hmain := pow_mul_inv_pow_eq t ht (2 * q + 2) (2 * q + 1) (by omega)
  have hexp : 2 * q + 2 - (2 * q + 1) = 1 := by omega
  rw [hexp, pow_one_comm] at hmain
  have hl : t ^ (2 * q + 2) *
        ((t⁻¹) ^ q * ((-1) ^ (q + 1) * (t - 1) ^ (q + 1) * (t⁻¹) ^ (q + 1))) =
      (t ^ (2 * q + 2) * (t⁻¹) ^ (2 * q + 1)) *
        ((-1) ^ (q + 1) * (t - 1) ^ (q + 1)) := by
    rw [← hpow]
    grind
  rw [hl, hmain]
  grind

theorem Fdual_even_product {K : Type} [Field K] (t : K) (ht : t ≠ 0)
    (q : Nat) (_hq : 1 <= q) :
    t ^ (2 * q + 1) * ((t⁻¹) ^ q * (t⁻¹ - 1) ^ q) =
      (-1) ^ q * (t * (t - 1) ^ q) := by
  rw [inv_sub_one_pow t ht q]
  have hpow : (t⁻¹) ^ q * (t⁻¹) ^ q = (t⁻¹) ^ (2 * q) := by
    rw [← pow_add_comm K (t⁻¹) q q]
    have hq' : q + q = 2 * q := by omega
    rw [hq']
  have hmain := pow_mul_inv_pow_eq t ht (2 * q + 1) (2 * q) (by omega)
  have hexp : 2 * q + 1 - 2 * q = 1 := by omega
  rw [hexp, pow_one_comm] at hmain
  have hl : t ^ (2 * q + 1) * ((t⁻¹) ^ q * ((-1) ^ q * (t - 1) ^ q * (t⁻¹) ^ q)) =
      (t ^ (2 * q + 1) * (t⁻¹) ^ (2 * q)) * ((-1) ^ q * (t - 1) ^ q) := by
    rw [← hpow]
    grind
  rw [hl, hmain]
  grind

theorem S_closed_odd {K : Type} [Field K] (t : K) (ht : t ≠ 0)
    (q : Nat) (hq : 1 <= q) :
    S K t (2 * q + 1) = - (t * (t - 1) ^ (q + 1) * (t ^ (q - 1) + (-1) ^ (q + 1))) := by
  rw [S_eq_field t ht (2 * q + 1) (by omega), F_closed_odd K t q hq,
      F_closed_odd K (t⁻¹) q hq]
  have hexp : 2 * q + 1 + 1 = 2 * q + 2 := by omega
  rw [hexp]
  have hsign : t ^ (2 * q + 2) * (- ((t⁻¹) ^ q * (t⁻¹ - 1) ^ (q + 1))) =
      - (t ^ (2 * q + 2) * ((t⁻¹) ^ q * (t⁻¹ - 1) ^ (q + 1))) := by grind
  rw [hsign, Fdual_odd_product t ht q hq, pow_eq_mul_pred K t q hq]
  grind

theorem S_closed_even {K : Type} [Field K] (t : K) (ht : t ≠ 0)
    (q : Nat) (hq : 2 <= q) :
    S K t (2 * q) = t * (t - 1) ^ q * (t ^ (q - 1) + (-1) ^ q) := by
  have hq1 : 1 <= q := by omega
  rw [S_eq_field t ht (2 * q) (by omega), F_closed_even K t q hq,
      F_closed_even K (t⁻¹) q hq]
  have hsign : t ^ (2 * q + 1) * ((t⁻¹) ^ q * (t⁻¹ - 1) ^ q) =
      t ^ (2 * q + 1) * ((t⁻¹) ^ q * (t⁻¹ - 1) ^ q) := rfl
  rw [Fdual_even_product t ht q hq1, pow_eq_mul_pred K t q hq1]
  grind

/-! ## Ordered-field nonvanishing lemmas -/

theorem mul_ne_zero_field {K : Type} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  intro h
  have hb0 : b = 0 := by
    have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := by rw [h]
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel ha, Semiring.one_mul,
        Semiring.mul_zero] at h1
    exact h1
  exact hb hb0

theorem pow_ne_zero_field {K : Type} [Field K] {a : K} (ha : a ≠ 0) (n : Nat) :
    a ^ n ≠ 0 := by
  induction n with
  | zero =>
      rw [Semiring.pow_zero]
      exact Field.zero_ne_one.symm
  | succ n ih =>
      rw [Semiring.pow_succ]
      exact mul_ne_zero_field ih ha

section OrderedFieldFacts
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem ofNat_add_one_ne_zero (m : Nat) : (OfNat.ofNat m : K) + 1 ≠ 0 := by
  have h : (0 : K) < (OfNat.ofNat m : K) + 1 := by
    have hm : (0 : K) ≤ (OfNat.ofNat m : K) := OrderedRing.ofNat_nonneg (R := K) m
    have h1 : (0 : K) < 1 := OrderedRing.zero_lt_one
    have h := OrderedAdd.add_lt_left h1 (OfNat.ofNat m : K)
    grind
  intro hz
  rw [hz] at h
  exact Preorder.lt_irrefl 0 h

theorem ofNat_ne_zero_of_pos {n : Nat} (hn : 1 <= n) : (OfNat.ofNat n : K) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Semiring.ofNat_succ]
  exact ofNat_add_one_ne_zero m

theorem two_ne_zero_ordered : (2 : K) ≠ 0 := by
  have h2 : (2 : K) = (1 : K) + 1 := by
    have h := Semiring.ofNat_succ (α := K) 1
    rwa [show (1 : Nat) + 1 = 2 from rfl] at h
  rw [h2]
  have : (OfNat.ofNat 1 : K) = 1 := rfl
  rw [this]
  exact ofNat_add_one_ne_zero 1

theorem pow_pos_ordered {a : K} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero =>
      rw [Semiring.pow_zero]
      exact OrderedRing.zero_lt_one
  | succ n ih =>
      rw [Semiring.pow_succ]
      exact OrderedRing.mul_pos ih ha

theorem pow_even_nonneg (a : K) (k : Nat) : 0 ≤ a ^ (2 * k) := by
  induction k with
  | zero =>
      rw [show 2 * 0 = 0 from rfl, Semiring.pow_zero]
      exact OrderedRing.zero_le_one
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add_comm K a (2 * k) 2]
      exact OrderedRing.mul_nonneg ih (OrderedRing.sq_nonneg)

theorem pow_gt_one_ordered {a : K} (ha : 1 < a) (n : Nat) : 1 < a ^ (n + 1) := by
  induction n with
  | zero =>
      rw [show 0 + 1 = 1 by omega, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
      exact ha
  | succ n ih =>
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, Semiring.pow_succ]
      have hpos : 0 < a := Preorder.lt_trans OrderedRing.zero_lt_one ha
      have hm := OrderedRing.mul_lt_mul_of_pos_right ih hpos
      exact Preorder.lt_trans ha (by simpa [Semiring.one_mul] using hm)

theorem pow_lt_one_ordered {a : K} (h0 : 0 < a) (h1 : a < 1) (n : Nat) :
    a ^ (n + 1) < 1 := by
  induction n with
  | zero =>
      rw [show 0 + 1 = 1 by omega, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
      exact h1
  | succ n ih =>
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, Semiring.pow_succ]
      have hm := OrderedRing.mul_lt_mul_of_pos_right ih h0
      exact Preorder.lt_trans (by simpa [Semiring.one_mul] using hm) h1

theorem pow_eq_one_of_pos_ordered {a : K} (h0 : 0 < a) (n : Nat) (hn : 1 <= n)
    (h : a ^ n = 1) : a = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases LinearOrder.trichotomy (1 : K) a with hlt | heq | hlt
  · have := pow_gt_one_ordered hlt k
    rw [h] at this
    exact absurd this (Preorder.lt_irrefl 1)
  · exact heq.symm
  · have := pow_lt_one_ordered h0 hlt k
    rw [h] at this
    exact absurd this (Preorder.lt_irrefl 1)

theorem neg_one_pow_even (k : Nat) : (-1 : K) ^ (2 * k) = 1 := by
  induction k with
  | zero =>
      rw [show 2 * 0 = 0 from rfl, Semiring.pow_zero]
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add_comm K (-1) (2 * k) 2]
      rw [ih]
      have h2 : (-1 : K) ^ 2 = 1 := by
        rw [show (2 : Nat) = 1 + 1 from rfl, pow_add_comm K (-1) 1 1, pow_one_comm]
        grind
      rw [h2, Semiring.mul_one]

theorem neg_one_pow_odd (k : Nat) : (-1 : K) ^ (2 * k + 1) = -1 := by
  induction k with
  | zero =>
      rw [show 2 * 0 + 1 = 1 by omega, pow_one_comm]
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
          pow_add_comm K (-1) (2 * k + 1) 2]
      rw [ih]
      have h2 : (-1 : K) ^ 2 = 1 := by
        rw [show (2 : Nat) = 1 + 1 from rfl, pow_add_comm K (-1) 1 1, pow_one_comm]
        grind
      rw [h2, Semiring.mul_one]

theorem pow_eq_one_of_odd_ordered (k : Nat) {a : K} (h : a ^ (2 * k + 1) = 1) : a = 1 := by
  rcases LinearOrder.trichotomy (0 : K) a with hlt | heq | hlt
  · exact pow_eq_one_of_pos_ordered hlt (2 * k + 1) (by omega) h
  · have ha0 : a = 0 := heq.symm
    rw [ha0] at h
    rw [show 2 * k + 1 = (2 * k) + 1 by omega, Semiring.pow_succ,
        Semiring.mul_zero] at h
    exact absurd h Field.zero_ne_one
  · let b : K := -a
    have hb : 0 < b := by
      have h1 : a + (-a) = 0 := AddCommGroup.add_neg_cancel a
      grind
    have hodd : b ^ (2 * k + 1) = -1 := by
      have hneg : b = -a := rfl
      rw [hneg, neg_pow_comm, neg_one_pow_odd]
      rw [h]
      grind
    have hpos := pow_pos_ordered hb (2 * k + 1)
    rw [hodd] at hpos
    have hlt0 : (-1 : K) < 0 := OrderedRing.neg_one_lt_zero
    have : (-1 : K) < (-1 : K) := Preorder.lt_trans hlt0 hpos
    exact absurd this (Preorder.lt_irrefl (-1))

theorem pow_eq_one_of_even_ordered (k : Nat) (hk : 1 <= k) {a : K}
    (h : a ^ (2 * k) = 1) : a = 1 ∨ a = -1 := by
  rcases LinearOrder.trichotomy (0 : K) a with hlt | heq | hlt
  · left
    exact pow_eq_one_of_pos_ordered hlt (2 * k) (by omega) h
  · have ha0 : a = 0 := heq.symm
    rw [ha0] at h
    have hk' : 2 * k = (2 * k - 1) + 1 := by omega
    rw [hk', Semiring.pow_succ, Semiring.mul_zero] at h
    exact absurd h Field.zero_ne_one
  · right
    let b : K := -a
    have hb : 0 < b := by
      have h1 : a + (-a) = 0 := AddCommGroup.add_neg_cancel a
      grind
    have hbeven : b ^ (2 * k) = 1 := by
      have hneg : b = -a := rfl
      rw [hneg, neg_pow_comm, neg_one_pow_even, Semiring.one_mul, h]
    have hb1 := pow_eq_one_of_pos_ordered hb (2 * k) (by omega) hbeven
    have : b = 1 := hb1
    have hneg : b = -a := rfl
    rw [hneg] at this
    grind

theorem pow_eq_neg_one_of_odd_ordered (k : Nat) {a : K}
    (h : a ^ (2 * k + 1) = -1) : a = -1 := by
  have hneg : (-a) ^ (2 * k + 1) = 1 := by
    rw [neg_pow_comm, neg_one_pow_odd, h]
    grind
  have h1 := pow_eq_one_of_odd_ordered k hneg
  grind

end OrderedFieldFacts

theorem eq_zero_of_mul_eq_zero_field {K : Type} [Field K] {a b : K}
    (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := by rw [h]
  rw [← Semiring.mul_assoc, Field.inv_mul_cancel ha, Semiring.one_mul,
      Semiring.mul_zero] at h1
  exact h1

section OrderedNonvanishing
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- Step 1 nonvanishing at `m = 4`. -/
theorem nonvanish_m4 (N4 : Nat) (hN4 : 1 <= N4) (t0 : K)
    (h0 : t0 ≠ 0) (h1 : t0 ≠ 1) :
    2 * (OfNat.ofNat N4 : K) * t0 * (t0 - 1) ^ 2 ≠ 0 := by
  have htm : t0 - 1 ≠ 0 := by
    intro h; apply h1; grind
  exact mul_ne_zero_field
    (mul_ne_zero_field (mul_ne_zero_field two_ne_zero_ordered
      (ofNat_ne_zero_of_pos hN4)) h0)
    (pow_ne_zero_field htm 2)

/-- Step 3 nonvanishing at `m = 5`. -/
theorem nonvanish_m5 (N5 : Nat) (hN5 : 1 <= N5) (t0 : K)
    (h0 : t0 ≠ 0) (hm1 : t0 ≠ -1) :
    (OfNat.ofNat N5 : K) * t0 * (1 + t0) ≠ 0 := by
  have hp : 1 + t0 ≠ 0 := by
    intro h; apply hm1; grind
  exact mul_ne_zero_field (mul_ne_zero_field (ofNat_ne_zero_of_pos hN5) h0) hp

/-- Step 4 nonvanishing for odd `r = 2q + 1`, `q >= 1`. -/
theorem S_odd_ne_zero (q : Nat) (hq : 1 <= q) (t0 : K)
    (h0 : t0 ≠ 0) (h1 : t0 ≠ 1) (_hm1 : t0 ≠ -1) :
    S K t0 (2 * q + 1) ≠ 0 := by
  intro hzero
  rw [S_closed_odd t0 h0 q hq] at hzero
  have hprod : t0 * (t0 - 1) ^ (q + 1) * (t0 ^ (q - 1) + (-1) ^ (q + 1)) = 0 := by
    grind
  have htm : t0 - 1 ≠ 0 := by intro h; apply h1; grind
  have hT : t0 * (t0 - 1) ^ (q + 1) ≠ 0 :=
    mul_ne_zero_field h0 (pow_ne_zero_field htm (q + 1))
  have hfactor : t0 ^ (q - 1) + (-1) ^ (q + 1) = 0 :=
    eq_zero_of_mul_eq_zero_field hT hprod
  rcases Nat.mod_two_eq_zero_or_one q with hpar | hpar
  · -- q = 2k, k >= 1
    have hq2 : q = 2 * (q / 2) := by
      have h := Nat.div_add_mod q 2
      rw [hpar, Nat.add_zero] at h
      exact h.symm
    let k := q / 2
    have hk : 1 <= k := by omega
    have hpowval : t0 ^ (2 * (k - 1) + 1) = 1 := by
      rw [hq2, show 2 * k - 1 = 2 * (k - 1) + 1 by omega, neg_one_pow_odd k] at hfactor
      grind
    have := pow_eq_one_of_odd_ordered (k - 1) hpowval
    exact h1 this
  · -- q = 2k + 1
    have hq2 : q = 2 * (q / 2) + 1 := by
      have h := Nat.div_add_mod q 2
      rw [hpar] at h
      omega
    let k := q / 2
    have hneg1 : t0 ^ (2 * k) = -1 := by
      rw [hq2, show 2 * k + 1 - 1 = 2 * k by omega,
          show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
          neg_one_pow_even (k + 1)] at hfactor
      grind
    have hnonneg := pow_even_nonneg t0 k
    rw [hneg1] at hnonneg
    have hcontr : (0 : K) < 0 := Preorder.lt_of_le_of_lt hnonneg OrderedRing.neg_one_lt_zero
    exact Preorder.lt_irrefl 0 hcontr

/-- Step 4 nonvanishing for even `r = 2q`, `q >= 2`. -/
theorem S_even_ne_zero (q : Nat) (hq : 2 <= q) (t0 : K)
    (h0 : t0 ≠ 0) (h1 : t0 ≠ 1) (hm1 : t0 ≠ -1) :
    S K t0 (2 * q) ≠ 0 := by
  intro hzero
  rw [S_closed_even t0 h0 q hq] at hzero
  have hprod : t0 * (t0 - 1) ^ q * (t0 ^ (q - 1) + (-1) ^ q) = 0 := by
    grind
  have htm : t0 - 1 ≠ 0 := by intro h; apply h1; grind
  have hT : t0 * (t0 - 1) ^ q ≠ 0 :=
    mul_ne_zero_field h0 (pow_ne_zero_field htm q)
  have hfactor : t0 ^ (q - 1) + (-1) ^ q = 0 :=
    eq_zero_of_mul_eq_zero_field hT hprod
  rcases Nat.mod_two_eq_zero_or_one q with hpar | hpar
  · -- q = 2k, k >= 1
    have hq2 : q = 2 * (q / 2) := by
      have h := Nat.div_add_mod q 2
      rw [hpar, Nat.add_zero] at h
      exact h.symm
    let k := q / 2
    have hk : 1 <= k := by omega
    have hneg1 : t0 ^ (2 * (k - 1) + 1) = -1 := by
      rw [hq2, show 2 * k - 1 = 2 * (k - 1) + 1 by omega,
          show 2 * k = 2 * k by rfl, neg_one_pow_even k] at hfactor
      grind
    have := pow_eq_neg_one_of_odd_ordered (k - 1) hneg1
    exact hm1 this
  · -- q = 2k + 1, k >= 1
    have hq2 : q = 2 * (q / 2) + 1 := by
      have h := Nat.div_add_mod q 2
      rw [hpar] at h
      omega
    let k := q / 2
    have hk : 1 <= k := by omega
    have hone : t0 ^ (2 * k) = 1 := by
      rw [hq2, show 2 * k + 1 - 1 = 2 * k by omega,
          show 2 * k + 1 = 2 * k + 1 by rfl, neg_one_pow_odd k] at hfactor
      grind
    rcases pow_eq_one_of_even_ordered k hk hone with h | h
    · exact h1 h
    · exact hm1 h

end OrderedNonvanishing

/-- Concrete inhabitant of `Mat2` (anti-vacuity check). -/
def mat2ZeroInt : Mat2 Int :=
  { a00 := 0, a01 := 0, a10 := 0, a11 := 0 }

/-! ## Chord induction on finite simple graphs (Step 2 and Step 5) -/

structure SimpleGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  symm : forall u v : Fin n, adj u v = adj v u
  irrefl : forall u : Fin n, adj u u = false

def emptyGraph (n : Nat) : SimpleGraph n :=
  { adj := fun _ _ => false
    symm := by intro u v; rfl
    irrefl := by intro u; rfl }

/-- Concrete inhabitant of `SimpleGraph 0` (anti-vacuity check). -/
example : SimpleGraph 0 := emptyGraph 0

/-- Cyclic successor in `Fin m`. -/
def nxt {m : Nat} (hm : 0 < m) (i : Fin m) : Fin m :=
  if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else ⟨0, hm⟩

/-- Add `k` to an index modulo `m` (for `k < m`). -/
def addIdx {m : Nat} (_hm : 0 < m) (i : Fin m) (k : Nat) (hk : k < m) : Fin m :=
  if h : i.val + k < m then ⟨i.val + k, h⟩ else ⟨i.val + k - m, by omega⟩

theorem addIdx_zero {m : Nat} (_hm : 0 < m) (i : Fin m) (hk : 0 < m) :
    addIdx _hm i 0 hk = i := by
  apply Fin.ext
  unfold addIdx
  simp

theorem addIdx_inj_on {m : Nat} (hm : 0 < m) (i : Fin m) {k l : Nat}
    (hk : k < m) (hl : l < m)
    (h : addIdx hm i k hk = addIdx hm i l hl) : k = l := by
  have hval : (addIdx hm i k hk).val = (addIdx hm i l hl).val := congrArg Fin.val h
  unfold addIdx at hval
  split at hval <;> split at hval <;> simp at hval <;> omega

theorem nxt_addIdx {m : Nat} (hm : 0 < m) (i : Fin m) {k : Nat}
    (hk : k + 1 < m) :
    nxt hm (addIdx hm i k (by omega)) = addIdx hm i (k + 1) hk := by
  apply Fin.ext
  by_cases h : i.val + k < m
  · have hkval : (addIdx hm i k (by omega)).val = i.val + k := by
      unfold addIdx; simp [h]
    by_cases h2 : i.val + k + 1 < m
    · have h1 : (nxt hm (addIdx hm i k (by omega))).val = i.val + k + 1 := by
        unfold nxt; rw [hkval]; simp [h2]
      have h3 : (addIdx hm i (k + 1) hk).val = i.val + k + 1 := by
        unfold addIdx
        have hc' : i.val + (k + 1) < m := by omega
        simp [hc']
        omega
      rw [h1, h3]
    · have heq : i.val + k + 1 = m := by omega
      have h1 : (nxt hm (addIdx hm i k (by omega))).val = 0 := by
        unfold nxt; rw [hkval]; simp [h2]
      have h3 : (addIdx hm i (k + 1) hk).val = 0 := by
        unfold addIdx
        have hc' : ¬ i.val + (k + 1) < m := by omega
        have hz' : i.val + (k + 1) - m = 0 := by omega
        simp [hc', hz']
      rw [h1, h3]
  · have hkval : (addIdx hm i k (by omega)).val = i.val + k - m := by
      unfold addIdx; simp [h]
    have hge : m <= i.val + k := by omega
    have h2 : i.val + k - m + 1 < m := by omega
    have h1 : (nxt hm (addIdx hm i k (by omega))).val = i.val + k - m + 1 := by
      unfold nxt; rw [hkval]; simp [h2]
    have h3 : (addIdx hm i (k + 1) hk).val = i.val + k - m + 1 := by
      unfold addIdx
      have hc' : ¬ i.val + (k + 1) < m := by omega
      have hz' : i.val + (k + 1) - m = i.val + k - m + 1 := by omega
      simp [hc', hz']
    rw [h1, h3]

theorem exists_addIdx_eq {m : Nat} (hm : 0 < m) (i j : Fin m) (hi : i ≠ j) :
    ∃ (d : Nat) (hd : d < m), 1 <= d ∧ addIdx hm i d hd = j := by
  by_cases hge : i.val <= j.val
  · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
    apply Fin.ext
    unfold addIdx
    have hsum : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hge
    simp [hsum]
  · refine ⟨j.val + m - i.val, by omega, by omega, ?_⟩
    apply Fin.ext
    unfold addIdx
    have hle : i.val <= j.val + m := by omega
    have hsum : i.val + (j.val + m - i.val) = j.val + m := Nat.add_sub_of_le hle
    have hnot : ¬ i.val + (j.val + m - i.val) < m := by rw [hsum]; omega
    have hval : i.val + (j.val + m - i.val) - m = j.val := by
      rw [hsum, Nat.add_sub_cancel]
    simp [hnot, hval]

def IsCycle {n : Nat} (G : SimpleGraph n) (m : Nat) (hm : 0 < m)
    (f : Fin m -> Fin n) : Prop :=
  Function.Injective f ∧
    forall i : Fin m, G.adj (f i) (f (nxt hm i)) = true

def IsClique {n : Nat} (G : SimpleGraph n) {m : Nat} (f : Fin m -> Fin n) : Prop :=
  forall i j : Fin m, i ≠ j -> G.adj (f i) (f j) = true

def IsChordless {n : Nat} (G : SimpleGraph n) (m : Nat) (hm : 0 < m)
    (f : Fin m -> Fin n) : Prop :=
  IsCycle G m hm f ∧
    forall i j : Fin m, G.adj (f i) (f j) = true ->
      j = nxt hm i ∨ i = nxt hm j

def AllFourCliques {n : Nat} (G : SimpleGraph n) : Prop :=
  forall f : Fin 4 -> Fin n, IsCycle G 4 (by omega) f -> IsClique G f

def NoChordlessGE4 {n : Nat} (G : SimpleGraph n) : Prop :=
  forall (m : Nat) (hm : 4 <= m) (f : Fin m -> Fin n),
    ¬ IsChordless G m (by omega) f

theorem addIdx_val_lt {m : Nat} (hm : 0 < m) (i : Fin m) (k : Nat) (hk : k < m)
    (h : i.val + k < m) : (addIdx hm i k hk).val = i.val + k := by
  unfold addIdx
  simp [h]

theorem addIdx_val_ge {m : Nat} (hm : 0 < m) (i : Fin m) (k : Nat) (hk : k < m)
    (h : ¬ i.val + k < m) : (addIdx hm i k hk).val = i.val + k - m := by
  unfold addIdx
  simp [h]

theorem nxt_val_lt {m : Nat} (hm : 0 < m) (i : Fin m) (h : i.val + 1 < m) :
    (nxt hm i).val = i.val + 1 := by
  unfold nxt
  simp [h]

theorem nxt_val_zero {m : Nat} (hm : 0 < m) (i : Fin m) (h : ¬ i.val + 1 < m) :
    (nxt hm i).val = 0 := by
  unfold nxt
  simp [h]

theorem addIdx_one_eq_nxt {m : Nat} (hm : 0 < m) (i : Fin m) (h1 : 1 < m) :
    addIdx hm i 1 h1 = nxt hm i := by
  apply Fin.ext
  by_cases h : i.val + 1 < m
  · rw [addIdx_val_lt hm i 1 h1 h, nxt_val_lt hm i h]
  · rw [addIdx_val_ge hm i 1 h1 h, nxt_val_zero hm i h]
    omega

theorem nxt_addIdx_pred {m : Nat} (hm : 0 < m) (i : Fin m) (hm1 : 2 <= m) :
    nxt hm (addIdx hm i (m - 1) (by omega)) = i := by
  apply Fin.ext
  by_cases hi0 : i.val = 0
  · have hc : i.val + (m - 1) < m := by omega
    have hv := addIdx_val_lt hm i (m - 1) (by omega) hc
    have hnl : ¬ (addIdx hm i (m - 1) (by omega)).val + 1 < m := by rw [hv]; omega
    rw [nxt_val_zero hm _ hnl, hi0]
  · have hc : ¬ i.val + (m - 1) < m := by omega
    have hv := addIdx_val_ge hm i (m - 1) (by omega) hc
    have hlt : (addIdx hm i (m - 1) (by omega)).val + 1 < m := by rw [hv]; omega
    rw [nxt_val_lt hm _ hlt]
    rw [hv]
    omega

theorem addIdx_back {m : Nat} (hm : 0 < m) (i j : Fin m) {d : Nat}
    (hd : d < m) (hdpos : 0 < d) (hij : addIdx hm i d hd = j) :
    addIdx hm j (m - d) (by omega) = i := by
  apply Fin.ext
  have hval : (addIdx hm i d hd).val = j.val := congrArg Fin.val hij
  by_cases hc : i.val + d < m
  · have hv := addIdx_val_lt hm i d hd hc
    have hj : j.val = i.val + d := by rw [← hval, hv]
    have hnot : ¬ j.val + (m - d) < m := by omega
    rw [addIdx_val_ge hm j (m - d) (by omega) hnot]
    have hsum : j.val + (m - d) = i.val + m := by omega
    rw [hsum, Nat.add_sub_cancel]
  · have hv := addIdx_val_ge hm i d hd hc
    have hj : j.val = i.val + d - m := by rw [← hval, hv]
    have hcond : j.val + (m - d) < m := by omega
    rw [addIdx_val_lt hm j (m - d) (by omega) hcond]
    omega

def arcCycle {n m : Nat} (f : Fin m -> Fin n) (hm : 0 < m) (i : Fin m)
    (d : Nat) (hd : d < m) : Fin (d + 1) -> Fin n :=
  fun k => f (addIdx hm i k.val (by have hk := k.isLt; omega))

theorem arcCycle_isCycle {n : Nat} (G : SimpleGraph n) {m : Nat} (hm : 0 < m)
    (f : Fin m -> Fin n) (hcyc : IsCycle G m hm f)
    (i : Fin m) {d : Nat} (hd : d < m)
    (hchord : G.adj (f (addIdx hm i d hd)) (f i) = true) :
    IsCycle G (d + 1) (by omega) (arcCycle f hm i d hd) := by
  unfold IsCycle arcCycle
  constructor
  · intro a b hab
    dsimp at hab
    apply Fin.ext
    exact addIdx_inj_on hm i (by have := a.isLt; omega) (by have := b.isLt; omega) (hcyc.1 hab)
  · intro k
    by_cases hk : k.val < d
    · have hknext : nxt (by omega : 0 < d + 1) k = ⟨k.val + 1, by omega⟩ := by
        apply Fin.ext
        rw [nxt_val_lt (by omega) k (by omega)]
      rw [hknext]
      have hklt : k.val < m := by omega
      have hnext := nxt_addIdx hm i (k := k.val) (by omega : k.val + 1 < m)
      have h := hcyc.2 (addIdx hm i k.val hklt)
      rw [hnext] at h
      exact h
    · have hkval : k.val = d := by omega
      have hk0 : nxt (by omega : 0 < d + 1) k = ⟨0, by omega⟩ := by
        apply Fin.ext
        rw [nxt_val_zero (by omega) k (by omega)]
      rw [hk0]
      have hz : addIdx hm i 0 (by omega) = i := addIdx_zero hm i (by omega)
      rw [hz]
      have hkadd : addIdx hm i k.val (by have := k.isLt; omega) = addIdx hm i d hd := by
        apply Fin.ext
        unfold addIdx
        split <;> split <;> simp [hkval] <;> omega
      rw [hkadd]
      exact hchord

def quad {n : Nat} (a x b y : Fin n) : Fin 4 -> Fin n :=
  fun q => if q.val = 0 then a else if q.val = 1 then x
    else if q.val = 2 then b else y

theorem quad_injective {n : Nat} {a x b y : Fin n}
    (hax : a ≠ x) (hab : a ≠ b) (hay : a ≠ y)
    (hxb : x ≠ b) (hxy : x ≠ y) (hby : b ≠ y) :
    Function.Injective (quad a x b y) := by
  intro q1 q2 h
  have h1v := q1.isLt
  have h2v := q2.isLt
  have hq1 : q1.val = 0 ∨ q1.val = 1 ∨ q1.val = 2 ∨ q1.val = 3 := by omega
  have hq2 : q2.val = 0 ∨ q2.val = 1 ∨ q2.val = 2 ∨ q2.val = 3 := by omega
  rcases hq1 with h1 | h1 | h1 | h1 <;>
  rcases hq2 with h2 | h2 | h2 | h2
  all_goals
    try (apply Fin.ext; omega)
  all_goals
    exfalso
    have e1 : q1 = ⟨q1.val, h1v⟩ := Fin.ext rfl
    have e2 : q2 = ⟨q2.val, h2v⟩ := Fin.ext rfl
    rw [e1, e2] at h
    simp [quad, h1, h2] at h
    first
      | exact hax h
      | exact hax h.symm
      | exact hab h
      | exact hab h.symm
      | exact hay h
      | exact hay h.symm
      | exact hxb h
      | exact hxb h.symm
      | exact hxy h
      | exact hxy h.symm
      | exact hby h
      | exact hby h.symm

theorem four_cycle_implies_diag {n : Nat} (G : SimpleGraph n)
    (h4 : AllFourCliques G)
    {a x b y : Fin n}
    (hax : a ≠ x) (hab : a ≠ b) (hay : a ≠ y)
    (hxb : x ≠ b) (hxy : x ≠ y) (hby : b ≠ y)
    (e_ax : G.adj a x = true) (e_xb : G.adj x b = true)
    (e_by : G.adj b y = true) (e_ya : G.adj y a = true) :
    G.adj x y = true := by
  let q := quad a x b y
  have hinj : Function.Injective q :=
    quad_injective hax hab hay hxb hxy hby
  have hcyc : IsCycle G 4 (by omega) q := by
    constructor
    · exact hinj
    · intro t
      have ht := t.isLt
      have htcases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 := by omega
      rcases htcases with ht0 | ht1 | ht2 | ht3
      · have et : t = ⟨0, by omega⟩ := Fin.ext ht0
        rw [et]
        simp [q, quad, nxt]
        exact e_ax
      · have et : t = ⟨1, by omega⟩ := Fin.ext ht1
        rw [et]
        simp [q, quad, nxt]
        exact e_xb
      · have et : t = ⟨2, by omega⟩ := Fin.ext ht2
        rw [et]
        simp [q, quad, nxt]
        exact e_by
      · have et : t = ⟨3, by omega⟩ := Fin.ext ht3
        rw [et]
        simp [q, quad, nxt]
        exact e_ya
  have hcl := h4 q hcyc
  have h13 : (⟨1, by omega⟩ : Fin 4) ≠ ⟨3, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have := hcl ⟨1, by omega⟩ ⟨3, by omega⟩ h13
  have e1 : q ⟨1, by omega⟩ = x := by
    change (if (1 : Nat) = 0 then a else if (1 : Nat) = 1 then x
      else if (1 : Nat) = 2 then b else y) = x
    simp
  have e3 : q ⟨3, by omega⟩ = y := by
    change (if (3 : Nat) = 0 then a else if (3 : Nat) = 1 then x
      else if (3 : Nat) = 2 then b else y) = y
    have h0 : (3 : Nat) ≠ 0 := by decide
    have h1 : (3 : Nat) ≠ 1 := by decide
    have h2 : (3 : Nat) ≠ 2 := by decide
    simp [h0, h1, h2]
  rw [e1, e3] at this
  exact this

theorem addIdx_shift {m : Nat} (hm : 0 < m) (i j k : Fin m) {d t : Nat}
    (hd : d < m) (ht : t < m) (hdt : d <= t)
    (hij : addIdx hm i d hd = j)
    (hik : addIdx hm i t ht = k) :
    addIdx hm j (t - d) (by omega) = k := by
  apply Fin.ext
  have hvalj : (addIdx hm i d hd).val = j.val := congrArg Fin.val hij
  have hvalk : (addIdx hm i t ht).val = k.val := congrArg Fin.val hik
  by_cases hdcond : i.val + d < m
  · have hvj := addIdx_val_lt hm i d hd hdcond
    have hjv : j.val = i.val + d := by rw [← hvalj, hvj]
    by_cases htcond : i.val + t < m
    · have hvk := addIdx_val_lt hm i t ht htcond
      have hkv : k.val = i.val + t := by rw [← hvalk, hvk]
      have hcond : j.val + (t - d) < m := by omega
      rw [addIdx_val_lt hm j (t - d) (by omega) hcond]
      omega
    · have hvk := addIdx_val_ge hm i t ht htcond
      have hkv : k.val = i.val + t - m := by rw [← hvalk, hvk]
      have hcond : ¬ j.val + (t - d) < m := by omega
      rw [addIdx_val_ge hm j (t - d) (by omega) hcond]
      omega
  · have hvj := addIdx_val_ge hm i d hd hdcond
    have hjv : j.val = i.val + d - m := by rw [← hvalj, hvj]
    have htcond : ¬ i.val + t < m := by omega
    have hvk := addIdx_val_ge hm i t ht htcond
    have hkv : k.val = i.val + t - m := by rw [← hvalk, hvk]
    have hcond : j.val + (t - d) < m := by omega
    rw [addIdx_val_lt hm j (t - d) (by omega) hcond]
    omega

theorem exists_dist {m : Nat} (hm : 0 < m) (i k : Fin m) :
    ∃ (t : Nat) (ht : t < m), addIdx hm i t ht = k := by
  by_cases h : i = k
  · subst h
    exact ⟨0, hm, addIdx_zero hm i hm⟩
  · obtain ⟨d, hd, _, hdeq⟩ := exists_addIdx_eq hm i k h
    exact ⟨d, hd, hdeq⟩

theorem chord_cycle_clique {n : Nat} (G : SimpleGraph n) {m : Nat}
    (hm : 0 < m) (hm4 : 4 <= m) (f : Fin m -> Fin n)
    (hcyc : IsCycle G m hm f) (h4 : AllFourCliques G)
    (ih : forall (p : Nat), 3 <= p -> p < m -> forall (hp0 : 0 < p),
      forall (g : Fin p -> Fin n), IsCycle G p hp0 g -> IsClique G g)
    {i j : Fin m} (hij : i ≠ j)
    (hnot1 : j ≠ nxt hm i) (hnot2 : i ≠ nxt hm j)
    (hadj : G.adj (f i) (f j) = true) :
    IsClique G f := by
  obtain ⟨d, hd, hdpos, hdeq⟩ := exists_addIdx_eq hm i j hij
  have hdm : 1 < m := by omega
  have hne1 : d ≠ 1 := by
    intro hd1
    cases hd1
    have h1 : addIdx hm i 1 hd = nxt hm i := addIdx_one_eq_nxt hm i hdm
    have hjeq : j = nxt hm i := by rw [← hdeq, h1]
    exact hnot1 hjeq
  have hnem1 : d ≠ m - 1 := by
    intro hdm1
    cases hdm1
    have hpred := nxt_addIdx_pred hm i (by omega : 2 <= m)
    rw [hdeq] at hpred
    exact hnot2 hpred.symm
  have hd_le : d <= m - 2 := by omega
  -- First arc from i to j (length d+1)
  have hchord1 : G.adj (f (addIdx hm i d hd)) (f i) = true := by
    rw [hdeq, G.symm (f j) (f i)]
    exact hadj
  have hcyc1 := arcCycle_isCycle G hm f hcyc i hd hchord1
  have hcl1 := ih (d + 1) (by omega) (by omega) (by omega)
    (arcCycle f hm i d hd) hcyc1
  -- Second arc from j back to i (length (m-d)+1)
  have hback0 := addIdx_back hm i j hd hdpos hdeq
  have hback : addIdx hm j (m - d) (by omega : m - d < m) = i := by
    apply Fin.ext
    exact congrArg Fin.val hback0
  have hchord2 : G.adj (f (addIdx hm j (m - d) (by omega : m - d < m))) (f j) = true := by
    rw [hback]
    exact hadj
  have hcyc2 := arcCycle_isCycle G hm f hcyc j (by omega : m - d < m) hchord2
  have hcl2 := ih (m - d + 1) (by omega) (by omega) (by omega)
    (arcCycle f hm j (m - d) (by omega)) hcyc2
  -- Cross-edge lemma between an interior-or-endpoint vertex on arc1 and one on arc2
  have cross : forall (u v : Fin m) (tu sv : Nat) (htu : tu < m) (hsv : sv < m),
      addIdx hm i tu htu = u -> addIdx hm i sv hsv = v ->
      u ≠ v -> tu <= d -> d < sv -> G.adj (f u) (f v) = true := by
    intro u v tu sv htu hsv hku hkv huv htud hdsv
    have hshiftv : addIdx hm j (sv - d) (by omega) = v :=
      addIdx_shift hm i j v hd hsv (by omega) hdeq hkv
    let b2 : Fin (m - d + 1) := ⟨sv - d, by omega⟩
    have hb2 : arcCycle f hm j (m - d) (by omega) b2 = f v := by
      simpa [arcCycle, b2] using congrArg f hshiftv
    have hvj : v ≠ j := by
      intro h
      have h1 : addIdx hm i sv hsv = addIdx hm i d hd := by
        rw [hkv, h, ← hdeq]
      have hinj := addIdx_inj_on hm i hsv hd h1
      omega
    have hvi : v ≠ i := by
      intro h
      have h1 : addIdx hm i sv hsv = addIdx hm i 0 hm := by
        rw [hkv, h, addIdx_zero hm i hm]
      have hinj := addIdx_inj_on hm i hsv hm h1
      omega
    by_cases hu0 : tu = 0
    · -- u = i
      have hui : u = i := by
        cases hu0
        exact hku.symm.trans (addIdx_zero hm i htu)
      let a2 : Fin (m - d + 1) := ⟨m - d, by omega⟩
      have ha2 : arcCycle f hm j (m - d) (by omega) a2 = f i := by
        simpa [arcCycle, a2] using congrArg f hback
      have hneq : a2 ≠ b2 := by
        intro h; have hv := congrArg Fin.val h; simp [a2, b2] at hv; omega
      have hedge := hcl2 a2 b2 hneq
      rw [ha2, hb2] at hedge
      rw [hui]
      exact hedge
    · by_cases hud : tu = d
      · -- u = j
        have huj : u = j := by
          cases hud
          exact hku.symm.trans hdeq
        let a2 : Fin (m - d + 1) := ⟨0, by omega⟩
        have ha2 : arcCycle f hm j (m - d) (by omega) a2 = f j := by
          have hz : addIdx hm j 0 (by omega) = j := addIdx_zero hm j (by omega)
          simpa [arcCycle, a2] using congrArg f hz
        have hneq : a2 ≠ b2 := by
          intro h; have hv := congrArg Fin.val h; simp [a2, b2] at hv; omega
        have hedge := hcl2 a2 b2 hneq
        rw [ha2, hb2] at hedge
        rw [huj]
        exact hedge
      · -- both interior: apply the 4-cycle lemma
        have ht_pos : 0 < tu := by omega
        have ht_lt : tu < d := by omega
        have hsv_gt : d < sv := hdsv
        -- distinct vertices of the 4-cycle
        have hui_ne : i ≠ u := by
          intro h
          have h1 : addIdx hm i tu htu = addIdx hm i 0 hm := by
            calc addIdx hm i tu htu = u := hku
              _ = i := h.symm
              _ = addIdx hm i 0 hm := (addIdx_zero hm i hm).symm
          have hinj := addIdx_inj_on hm i htu hm h1
          omega
        have huj_ne : u ≠ j := by
          intro h
          have h1 : addIdx hm i tu htu = addIdx hm i d hd := by
            rw [hku, h]
            exact hdeq.symm
          have hinj := addIdx_inj_on hm i htu hd h1
          omega
        have hvi_ne : v ≠ i := hvi
        have hvj_ne : v ≠ j := hvj
        have hiy_ne : i ≠ v := fun h => hvi h.symm
        have hby_ne : j ≠ v := fun h => hvj h.symm
        have hij_ne : i ≠ j := hij
        have hux_ne : u ≠ v := huv
        -- edges of the 4-cycle
        let a1 : Fin (d + 1) := ⟨tu, by omega⟩
        have ha1 : arcCycle f hm i d hd a1 = f u := by
          simpa [arcCycle, a1] using congrArg f hku
        let a0 : Fin (d + 1) := ⟨0, by omega⟩
        have ha0 : arcCycle f hm i d hd a0 = f i := by
          have hz : addIdx hm i 0 (by omega) = i := addIdx_zero hm i (by omega)
          simpa [arcCycle, a0] using congrArg f hz
        let ad : Fin (d + 1) := ⟨d, by omega⟩
        have had : arcCycle f hm i d hd ad = f j := by
          have h2 : addIdx hm i d (by omega) = j := by
            apply Fin.ext; exact congrArg Fin.val hdeq
          simpa [arcCycle, ad] using congrArg f h2
        have ha1_ne0 : a1 ≠ a0 := by
          intro h; have hv := congrArg Fin.val h; simp [a1, a0] at hv; omega
        have ha1_ned : a1 ≠ ad := by
          intro h; have hv := congrArg Fin.val h; simp [a1, ad] at hv; omega
        have e_ax : G.adj (f i) (f u) = true := by
          have hedge := hcl1 a0 a1 ha1_ne0.symm
          rw [ha0, ha1] at hedge
          exact hedge
        have e_xb : G.adj (f u) (f j) = true := by
          have hedge := hcl1 a1 ad ha1_ned
          rw [ha1, had] at hedge
          exact hedge
        let b0 : Fin (m - d + 1) := ⟨0, by omega⟩
        have hb0 : arcCycle f hm j (m - d) (by omega) b0 = f j := by
          have hz : addIdx hm j 0 (by omega) = j := addIdx_zero hm j (by omega)
          simpa [arcCycle, b0] using congrArg f hz
        let be : Fin (m - d + 1) := ⟨m - d, by omega⟩
        have hbe : arcCycle f hm j (m - d) (by omega) be = f i := by
          simpa [arcCycle, be] using congrArg f hback
        have hb2_ne_b0 : b2 ≠ b0 := by
          intro h; have hv := congrArg Fin.val h; simp [b2, b0] at hv; omega
        have hb2_ne_be : b2 ≠ be := by
          intro h; have hv := congrArg Fin.val h; simp [b2, be] at hv; omega
        have e_by : G.adj (f j) (f v) = true := by
          have hedge := hcl2 b0 b2 hb2_ne_b0.symm
          rw [hb0, hb2] at hedge
          exact hedge
        have e_ya : G.adj (f v) (f i) = true := by
          have hedge := hcl2 b2 be hb2_ne_be
          rw [hb2, hbe] at hedge
          exact hedge
        have hmap : ∀ {a b : Fin m}, a ≠ b → f a ≠ f b :=
          fun h hf => h (hcyc.1 hf)
        exact four_cycle_implies_diag G h4
          (hmap hui_ne) (hmap hij_ne) (hmap hiy_ne)
          (hmap huj_ne) (hmap hux_ne) (hmap hby_ne)
          e_ax e_xb e_by e_ya
  -- Now prove `IsClique G f`
  intro k l hkl
  obtain ⟨t, ht, hk⟩ := exists_dist hm i k
  obtain ⟨s, hs, hl⟩ := exists_dist hm i l
  by_cases htd : t <= d
  · by_cases hsd : s <= d
    · -- both on arc1
      let a1 : Fin (d + 1) := ⟨t, by omega⟩
      let b1 : Fin (d + 1) := ⟨s, by omega⟩
      have ha1 : arcCycle f hm i d hd a1 = f k := by
        simpa [arcCycle, a1] using congrArg f hk
      have hb1 : arcCycle f hm i d hd b1 = f l := by
        simpa [arcCycle, b1] using congrArg f hl
      have hne : a1 ≠ b1 := by
        intro h
        have hts : t = s := congrArg Fin.val h
        apply hkl
        rw [← hk, ← hl]
        cases hts
        rfl
      have hedge := hcl1 a1 b1 hne
      rw [ha1, hb1] at hedge
      exact hedge
    · -- k on arc1, l on arc2
      exact cross k l t s ht hs hk hl hkl htd (by omega)
  · -- k on arc2
    by_cases hsd : s <= d
    · -- l on arc1, k on arc2: symmetric
      have hsym := cross l k s t hs ht hl hk (fun h => hkl h.symm) hsd (by omega)
      rw [G.symm (f k) (f l)]
      exact hsym
    · -- both on arc2
      have hkshift : addIdx hm j (t - d) (by omega) = k :=
        addIdx_shift hm i j k hd ht (by omega) hdeq hk
      have hlshift : addIdx hm j (s - d) (by omega) = l :=
        addIdx_shift hm i j l hd hs (by omega) hdeq hl
      let a2 : Fin (m - d + 1) := ⟨t - d, by omega⟩
      let b2 : Fin (m - d + 1) := ⟨s - d, by omega⟩
      have ha2 : arcCycle f hm j (m - d) (by omega) a2 = f k := by
        simpa [arcCycle, a2] using congrArg f hkshift
      have hb2 : arcCycle f hm j (m - d) (by omega) b2 = f l := by
        simpa [arcCycle, b2] using congrArg f hlshift
      have hne : a2 ≠ b2 := by
        intro h
        have hts : t - d = s - d := congrArg Fin.val h
        have hts' : t = s := by omega
        apply hkl
        rw [← hk, ← hl]
        cases hts'
        rfl
      have hedge := hcl2 a2 b2 hne
      rw [ha2, hb2] at hedge
      exact hedge

/-! ## Single Universal Nested Coordinate Family (All Complex / Arbitrary-Field `t₀ ∉ {0, 1, -1}`) -/

/-- Candidate coordinate for vertex `u_i` with bit `b ∈ {false, true}` in the
single universal nested coordinate family (`r ≥ 3`). Together with `pos(z) = 0`,
these `2r + 1` values form a bijection onto `{0, 1, ..., 2r}`. -/
def nestPosVal (r : Nat) (i : Fin r) (b : Bool) : Nat :=
  if i.val = 0 then
    (if b then r + 1 else 2)
  else if i.val + 1 = r then
    (if b then r + 2 else 1)
  else
    (if b then 2 * r + 1 - i.val else i.val + 2)

/-- Coordinate of `u_i` under bit vector `eps : Fin r -> Bool` in the nested family. -/
def nestPos (r : Nat) (eps : Fin r -> Bool) (i : Fin r) : Nat :=
  nestPosVal r i (eps i)

theorem nestPosVal_eq_zero {r : Nat} (i : Fin r) (b : Bool) (h0 : i.val = 0) :
    nestPosVal r i b = (if b then r + 1 else 2) := by
  unfold nestPosVal
  simp [h0]

theorem nestPosVal_eq_last {r : Nat} (i : Fin r) (b : Bool)
    (h0 : i.val = 0 -> False) (hl : i.val + 1 = r) :
    nestPosVal r i b = (if b then r + 2 else 1) := by
  have h0' : ¬ (i.val = 0) := fun h => h0 h
  unfold nestPosVal
  simp [h0', hl]

theorem nestPosVal_eq_mid {r : Nat} (i : Fin r) (b : Bool)
    (h0 : i.val = 0 -> False) (hl : i.val + 1 = r -> False) :
    nestPosVal r i b = (if b then 2 * r + 1 - i.val else i.val + 2) := by
  have h0' : ¬ (i.val = 0) := fun h => h0 h
  have hl' : ¬ (i.val + 1 = r) := fun h => hl h
  unfold nestPosVal
  simp [h0', hl']

theorem nestPosVal_pos {r : Nat} (hr : 3 <= r) (i : Fin r) (b : Bool) :
    1 <= nestPosVal r i b := by
  have hi := i.isLt
  unfold nestPosVal
  split
  · split <;> omega
  · split
    · split <;> omega
    · split <;> omega

theorem nestPosVal_le {r : Nat} (hr : 3 <= r) (i : Fin r) (b : Bool) :
    nestPosVal r i b <= 2 * r := by
  have hi := i.isLt
  unfold nestPosVal
  split
  · split <;> omega
  · split
    · split <;> omega
    · split <;> omega

/-- All `2r` candidate values of `nestPosVal` are pairwise distinct for `r ≥ 3`. -/
theorem nestPosVal_injective {r : Nat} (hr : 3 <= r)
    {i j : Fin r} {b c : Bool}
    (heq : nestPosVal r i b = nestPosVal r j c) : i = j ∧ b = c := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi0 : i.val = 0
  · rw [nestPosVal_eq_zero i b hi0] at heq
    by_cases hj0 : j.val = 0
    · rw [nestPosVal_eq_zero j c hj0] at heq
      cases b <;> cases c <;> simp at heq
      · exact ⟨Fin.ext (by omega), rfl⟩
      · omega
      · omega
      · exact ⟨Fin.ext (by omega), rfl⟩
    · by_cases hjl : j.val + 1 = r
      · rw [nestPosVal_eq_last j c (fun h => hj0 h) hjl] at heq
        cases b <;> cases c <;> simp at heq <;> omega
      · rw [nestPosVal_eq_mid j c (fun h => hj0 h) (fun h => hjl h)] at heq
        cases b <;> cases c <;> simp at heq <;> omega
  · by_cases hil : i.val + 1 = r
    · rw [nestPosVal_eq_last i b (fun h => hi0 h) hil] at heq
      by_cases hj0 : j.val = 0
      · rw [nestPosVal_eq_zero j c hj0] at heq
        cases b <;> cases c <;> simp at heq <;> omega
      · by_cases hjl : j.val + 1 = r
        · rw [nestPosVal_eq_last j c (fun h => hj0 h) hjl] at heq
          cases b <;> cases c <;> simp at heq <;>
            first | exact ⟨Fin.ext (by omega), rfl⟩ | omega
        · rw [nestPosVal_eq_mid j c (fun h => hj0 h) (fun h => hjl h)] at heq
          cases b <;> cases c <;> simp at heq <;> omega
    · rw [nestPosVal_eq_mid i b (fun h => hi0 h) (fun h => hil h)] at heq
      by_cases hj0 : j.val = 0
      · rw [nestPosVal_eq_zero j c hj0] at heq
        cases b <;> cases c <;> simp at heq <;> omega
      · by_cases hjl : j.val + 1 = r
        · rw [nestPosVal_eq_last j c (fun h => hj0 h) hjl] at heq
          cases b <;> cases c <;> simp at heq <;> omega
        · rw [nestPosVal_eq_mid j c (fun h => hj0 h) (fun h => hjl h)] at heq
          cases b <;> cases c <;> simp at heq
          · exact ⟨Fin.ext (by omega), rfl⟩
          · omega
          · omega
          · exact ⟨Fin.ext (by omega), rfl⟩

/-- Surjectivity onto `{1, ..., 2r}`: together with `z ↦ 0`, the `2r + 1`
coordinates of the nested family form a bijection onto `{0, 1, ..., 2r}`. -/
theorem nestPosVal_surjective {r : Nat} (hr : 3 <= r) (v : Nat)
    (hv1 : 1 <= v) (hv2 : v <= 2 * r) :
    ∃ (i : Fin r) (b : Bool), nestPosVal r i b = v := by
  by_cases h1 : v = 1
  · refine ⟨⟨r - 1, by omega⟩, false, ?_⟩
    rw [nestPosVal_eq_last ⟨r - 1, by omega⟩ false (by simp; omega) (by simp; omega)]
    simp [h1]
  · by_cases h2 : v = 2
    · refine ⟨⟨0, by omega⟩, false, ?_⟩
      rw [nestPosVal_eq_zero ⟨0, by omega⟩ false rfl]
      simp [h2]
    · by_cases hlow : v <= r
      · refine ⟨⟨v - 2, by omega⟩, false, ?_⟩
        rw [nestPosVal_eq_mid ⟨v - 2, by omega⟩ false (by simp; omega) (by simp; omega)]
        simp; omega
      · by_cases hr1 : v = r + 1
        · refine ⟨⟨0, by omega⟩, true, ?_⟩
          rw [nestPosVal_eq_zero ⟨0, by omega⟩ true rfl]
          simp [hr1]
        · by_cases hr2 : v = r + 2
          · refine ⟨⟨r - 1, by omega⟩, true, ?_⟩
            rw [nestPosVal_eq_last ⟨r - 1, by omega⟩ true (by simp; omega) (by simp; omega)]
            simp [hr2]
          · refine ⟨⟨2 * r + 1 - v, by omega⟩, true, ?_⟩
            rw [nestPosVal_eq_mid ⟨2 * r + 1 - v, by omega⟩ true
                (by simp; omega) (by simp; omega)]
            simp; omega

/-- For every `r ≥ 3` and `eps : Fin r -> Bool`, `0` and all `nestPos r eps i`
are pairwise distinct. -/
theorem nestPos_and_zero_pairwise_distinct {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool) :
    (forall i : Fin r, nestPos r eps i ≠ 0) ∧
    (forall i j : Fin r, i ≠ j -> nestPos r eps i ≠ nestPos r eps j) := by
  constructor
  · intro i h0
    have hpos := nestPosVal_pos hr i (eps i)
    unfold nestPos at h0
    omega
  · intro i j hij heq
    have hpair := nestPosVal_injective hr heq
    exact hij hpair.1

/-! ### Exact ascent indicators for the nested coordinate family -/

/-- Edge `z -> u_0`: `0 < nestPos(u_0)` always holds. -/
theorem nest_asc_init {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool) (i : Fin r) :
    0 < nestPos r eps i := by
  have hpos := nestPosVal_pos hr i (eps i)
  unfold nestPos
  omega

/-- Edge `u_0 -> u_1`: ascent iff `¬ (eps_0 = true ∧ eps_1 = false)`. -/
theorem nest_asc_first {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool)
    (i j : Fin r) (hi0 : i.val = 0) (hj1 : j.val = 1) :
    nestPos r eps i < nestPos r eps j ↔ ¬ (eps i = true ∧ eps j = false) := by
  unfold nestPos
  rw [nestPosVal_eq_zero i (eps i) hi0,
      nestPosVal_eq_mid j (eps j) (by omega) (by omega)]
  simp only [hj1]
  cases eps i <;> cases eps j <;> simp <;> omega

/-- Interior nested edges `u_i -> u_{i+1}` (`1 ≤ i ≤ r - 3`): ascent iff `eps_i = false`. -/
theorem nest_asc_mid {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool)
    (i j : Fin r) (hi0 : i.val = 0 -> False) (hij : j.val = i.val + 1)
    (hjlt : j.val + 1 < r) :
    nestPos r eps i < nestPos r eps j ↔ eps i = false := by
  unfold nestPos
  rw [nestPosVal_eq_mid i (eps i) hi0 (by omega),
      nestPosVal_eq_mid j (eps j) (by omega) (by omega)]
  cases eps i <;> cases eps j <;> simp [hij] <;> omega

/-- Penultimate edge `u_{r-2} -> u_{r-1}`: ascent iff `eps_{r-2} = false ∧ eps_{r-1} = true`. -/
theorem nest_asc_penult {r : Nat} (hr : 3 <= r) (eps : Fin r -> Bool)
    (i j : Fin r) (hi0 : i.val = 0 -> False) (hij : j.val = i.val + 1)
    (hjlast : j.val + 1 = r) :
    nestPos r eps i < nestPos r eps j ↔ (eps i = false ∧ eps j = true) := by
  unfold nestPos
  rw [nestPosVal_eq_mid i (eps i) hi0 (by omega),
      nestPosVal_eq_last j (eps j) (by omega) hjlast]
  have hival : i.val = r - 2 := by omega
  cases eps i <;> cases eps j <;> simp [hival] <;> omega

/-- Final edge `u_{r-1} -> z`: never an ascent since `nestPos ≥ 1 > 0`. -/
theorem nest_asc_final {r : Nat} (_hr : 3 <= r) (eps : Fin r -> Bool) (j : Fin r) :
    ¬ (nestPos r eps j < 0) := by
  omega

/-! ### Rank-1 nested transfer matrix `M_3` and its exact powers -/

def scaleMat {R : Type} [CommRing R] (c : R) (A : Mat2 R) : Mat2 R :=
  { a00 := c * A.a00, a01 := c * A.a01, a10 := c * A.a10, a11 := c * A.a11 }

/-- Initial transition matrix `M_1 = [[t, -t], [1, -t]]` on `u_0 -> u_1`. -/
def nestM1 {R : Type} [CommRing R] (t : R) : Mat2 R :=
  { a00 := t, a01 := -t, a10 := 1, a11 := -t }

/-- Rank-1 nested transition matrix `M_3 = [[t, -t], [1, -1]]` on `u_i -> u_{i+1}`. -/
def nestM3 {R : Type} [CommRing R] (t : R) : Mat2 R :=
  { a00 := t, a01 := -t, a10 := 1, a11 := -1 }

/-- Initial row vector `v_0 = (t, -t)` for `z -> u_0`. -/
def nestV0 {R : Type} [CommRing R] (t : R) : R × R := (t, -t)

/-- Terminal column vector `w = (1 - t, 0)^T` for `u_{r-2} -> u_{r-1} -> z`. -/
def nestW {R : Type} [CommRing R] (t : R) : R × R := (1 - t, 0)

theorem scaleMat_one {R : Type} [CommRing R] (A : Mat2 R) :
    scaleMat (1 : R) A = A := by
  apply Mat2.ext' <;> simp [scaleMat] <;> grind

theorem scaleMat_mul_left {R : Type} [CommRing R] (c : R) (A B : Mat2 R) :
    Mat2.mul (scaleMat c A) B = scaleMat c (Mat2.mul A B) := by
  apply Mat2.ext' <;> simp [scaleMat, Mat2.mul] <;> grind

theorem scaleMat_scaleMat {R : Type} [CommRing R] (c d : R) (A : Mat2 R) :
    scaleMat c (scaleMat d A) = scaleMat (c * d) A := by
  apply Mat2.ext' <;> simp [scaleMat] <;> grind

/-- Exact rank-1 square identity: `M_3^2 = (t - 1) M_3`. -/
theorem nestM3_sq {R : Type} [CommRing R] (t : R) :
    Mat2.mul (nestM3 t) (nestM3 t) = scaleMat (t - 1) (nestM3 t) := by
  apply Mat2.ext' <;> simp [Mat2.mul, scaleMat, nestM3] <;> grind

/-- Exact inductive closed form: `M_3^(k + 1) = (t - 1)^k M_3` for all `k : Nat`. -/
theorem nestM3_pow_succ {R : Type} [CommRing R] (t : R) (k : Nat) :
    Mat2.pow (nestM3 t) (k + 1) = scaleMat ((t - 1) ^ k) (nestM3 t) := by
  induction k with
  | zero =>
      rw [pow_succ_mat, pow_zero_mat, one_mul, Semiring.pow_zero, scaleMat_one]
  | succ k ih =>
      rw [pow_succ_mat, ih, scaleMat_mul_left, nestM3_sq, scaleMat_scaleMat,
          Semiring.pow_succ]

/-- Equivalent form: `M_3^k = (t - 1)^(k - 1) M_3` for all `k ≥ 1`. -/
theorem nestM3_pow {R : Type} [CommRing R] (t : R) (k : Nat) (hk : 1 <= k) :
    Mat2.pow (nestM3 t) k = scaleMat ((t - 1) ^ (k - 1)) (nestM3 t) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simpa using nestM3_pow_succ t m

/-- Initial collapse: `v_0 M_1 = (t(t - 1), 0)`. -/
theorem nestV0_mul_M1 {R : Type} [CommRing R] (t : R) :
    rowMul (nestV0 t) (nestM1 t) = (t * (t - 1), 0) := by
  apply Prod.ext <;> simp [rowMul, nestV0, nestM1] <;> grind

/-! ### Combinatorial alternating sums `nestF` and `nestS` and their exact closed forms -/

def nestFirstAsc (a b : Bool) : Nat := if (a = true ∧ b = false) then 0 else 1
def nestMidAsc (a : Bool) : Nat := if a = false then 1 else 0
def nestTermAsc (a b : Bool) : Nat := if (a = false ∧ b = true) then 1 else 0

/-- Prefix ascent count along `z -> u_0 -> ... -> u_{n-1}` in the nested family. -/
def nestPrefixExp : (n : Nat) -> (Fin n -> Bool) -> Nat
  | 0, _ => 0
  | 1, _ => 1
  | 2, g => 1 + nestFirstAsc (g ⟨0, by omega⟩) (g ⟨1, by omega⟩)
  | m + 3, g =>
      nestPrefixExp (m + 2) (fun i : Fin (m + 2) => g (Fin.castSucc i)) +
      nestMidAsc (g (Fin.castSucc (Fin.last (m + 1))))

theorem nestPrefixExp_snoc_one (g : Fin 1 -> Bool) (b : Bool) :
    nestPrefixExp 2 (snoc g b) =
      nestPrefixExp 1 g + nestFirstAsc (g (Fin.last 0)) b := by
  simp [nestPrefixExp, snoc, Fin.last]

theorem nestPrefixExp_snoc_ge2 (n : Nat) (g : Fin (n + 2) -> Bool) (b : Bool) :
    nestPrefixExp (n + 3) (snoc g b) =
      nestPrefixExp (n + 2) g + nestMidAsc (g (Fin.last (n + 1))) := by
  rw [show nestPrefixExp (n + 3) (snoc g b) =
      nestPrefixExp (n + 2) (fun i : Fin (n + 2) => snoc g b (Fin.castSucc i)) +
      nestMidAsc (snoc g b (Fin.castSucc (Fin.last (n + 1)))) from rfl]
  have hprefix : (fun i : Fin (n + 2) => snoc g b (Fin.castSucc i)) = g := by
    funext i
    exact snoc_castSucc g b i
  rw [hprefix, snoc_castSucc]

def nestPrefWeight (R : Type) [CommRing R] (t : R) (n : Nat) (b : Bool)
    (g : Fin n -> Bool) : R :=
  t ^ nestPrefixExp (n + 1) (snoc g b)

theorem nestPrefWeight_snoc_zero (R : Type) [CommRing R] (t : R) (b a : Bool)
    (g : Fin 0 -> Bool) :
    nestPrefWeight R t 1 b (snoc g a) =
      nestPrefWeight R t 0 a g * t ^ nestFirstAsc a b := by
  unfold nestPrefWeight
  have hlast : (snoc g a) (Fin.last 0) = a := snoc_last g a
  rw [nestPrefixExp_snoc_one (snoc g a) b, hlast, Semiring.pow_add]

theorem nestPrefWeight_snoc_succ (R : Type) [CommRing R] (t : R) (n : Nat) (b a : Bool)
    (g : Fin (n + 1) -> Bool) :
    nestPrefWeight R t (n + 2) b (snoc g a) =
      nestPrefWeight R t (n + 1) a g * t ^ nestMidAsc a := by
  unfold nestPrefWeight
  have hlast : (snoc g a) (Fin.last (n + 1)) = a := snoc_last g a
  rw [nestPrefixExp_snoc_ge2 n (snoc g a) b, hlast, Semiring.pow_add]

/-- Prefix transfer vector for the nested coordinate family. -/
def nestPvec (R : Type) [CommRing R] (t : R) : Nat -> Bool -> R
  | 0, b => bitSign R b * t
  | 1, b =>
      nestPvec R t 0 false * (bitSign R b * t ^ nestFirstAsc false b) +
      nestPvec R t 0 true * (bitSign R b * t ^ nestFirstAsc true b)
  | n + 2, b =>
      nestPvec R t (n + 1) false * (bitSign R b * t ^ nestMidAsc false) +
      nestPvec R t (n + 1) true * (bitSign R b * t ^ nestMidAsc true)

theorem nestPvec_eq_explicit (R : Type) [CommRing R] (t : R) (n : Nat) (b : Bool) :
    nestPvec R t n b =
      bitSign R b * altSum R n (fun g => nestPrefWeight R t n b g) := by
  induction n generalizing b with
  | zero =>
      simp [nestPvec, altSum, nestPrefWeight, nestPrefixExp,
        Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
  | succ n ih =>
      cases n with
      | zero =>
          unfold nestPvec
          rw [ih false, ih true]
          have hAlt :
              altSum R 1 (fun g => nestPrefWeight R t 1 b g) =
                (altSum R 0 (fun g => nestPrefWeight R t 0 false g)) * t ^ nestFirstAsc false b -
                (altSum R 0 (fun g => nestPrefWeight R t 0 true g)) * t ^ nestFirstAsc true b := by
            rw [show altSum R 1 (fun g => nestPrefWeight R t 1 b g) =
                altSum R 0 (fun g' => nestPrefWeight R t 1 b (snoc g' false) -
                  nestPrefWeight R t 1 b (snoc g' true)) from rfl]
            have h : (fun g' : Fin 0 -> Bool =>
                nestPrefWeight R t 1 b (snoc g' false) -
                nestPrefWeight R t 1 b (snoc g' true)) =
                (fun g' => nestPrefWeight R t 0 false g' * t ^ nestFirstAsc false b -
                  nestPrefWeight R t 0 true g' * t ^ nestFirstAsc true b) := by
              funext g'
              rw [nestPrefWeight_snoc_zero, nestPrefWeight_snoc_zero]
            rw [h, altSum_sub, altSum_mul_right, altSum_mul_right]
          rw [hAlt]
          simp only [bitSign_false, bitSign_true]
          grind
      | succ m =>
          unfold nestPvec
          rw [ih false, ih true]
          have hAlt :
              altSum R (m + 2) (fun g => nestPrefWeight R t (m + 2) b g) =
                (altSum R (m + 1) (fun g => nestPrefWeight R t (m + 1) false g)) * t ^ nestMidAsc false -
                (altSum R (m + 1) (fun g => nestPrefWeight R t (m + 1) true g)) * t ^ nestMidAsc true := by
            rw [show altSum R (m + 2) (fun g => nestPrefWeight R t (m + 2) b g) =
                altSum R (m + 1) (fun g' => nestPrefWeight R t (m + 2) b (snoc g' false) -
                  nestPrefWeight R t (m + 2) b (snoc g' true)) from rfl]
            have h : (fun g' : Fin (m + 1) -> Bool =>
                nestPrefWeight R t (m + 2) b (snoc g' false) -
                nestPrefWeight R t (m + 2) b (snoc g' true)) =
                (fun g' => nestPrefWeight R t (m + 1) false g' * t ^ nestMidAsc false -
                  nestPrefWeight R t (m + 1) true g' * t ^ nestMidAsc true) := by
              funext g'
              rw [nestPrefWeight_snoc_succ, nestPrefWeight_snoc_succ]
            rw [h, altSum_sub, altSum_mul_right, altSum_mul_right]
          rw [hAlt]
          simp only [bitSign_false, bitSign_true]
          grind

theorem nestPvec_vec_zero (R : Type) [CommRing R] (t : R) :
    vecOfFun (nestPvec R t 0) = nestV0 t := by
  apply Prod.ext <;> simp [vecOfFun, nestPvec, nestV0, bitSign] <;> grind

theorem nestPvec_vec_one (R : Type) [CommRing R] (t : R) :
    vecOfFun (nestPvec R t 1) = rowMul (nestV0 t) (nestM1 t) := by
  apply Prod.ext <;>
    simp [vecOfFun, nestPvec, nestV0, rowMul, nestM1, bitSign, nestFirstAsc,
      Semiring.pow_zero, Semiring.pow_succ] <;> grind

theorem nestPvec_vec_step (R : Type) [CommRing R] (t : R) (s : Nat) :
    vecOfFun (nestPvec R t (s + 2)) =
      rowMul (vecOfFun (nestPvec R t (s + 1))) (nestM3 t) := by
  apply Prod.ext <;>
    simp [vecOfFun, nestPvec, rowMul, nestM3, bitSign, nestMidAsc,
      Semiring.pow_zero, Semiring.pow_succ] <;> grind

theorem nestPvec_vec_pow (R : Type) [CommRing R] (t : R) (s : Nat) :
    vecOfFun (nestPvec R t (s + 1)) =
      rowMul (rowMul (nestV0 t) (nestM1 t)) (Mat2.pow (nestM3 t) s) := by
  induction s with
  | zero =>
      rw [Mat2.pow, rowMul_one]
      exact nestPvec_vec_one R t
  | succ s ih =>
      rw [nestPvec_vec_step R t s, ih, pow_succ_mat]
      exact rowMul_mul (rowMul (nestV0 t) (nestM1 t)) (Mat2.pow (nestM3 t) s) (nestM3 t)

/-- Total ascent count along `z -> u_0 -> ... -> u_{r-1} -> z` in the nested family. -/
def nestCycleExp : (r : Nat) -> (Fin r -> Bool) -> Nat
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 0
  | s + 3, eps =>
      nestPrefixExp (s + 2) (fun i : Fin (s + 2) => eps (Fin.castSucc i)) +
      nestTermAsc (eps (Fin.castSucc (Fin.last (s + 1)))) (eps (Fin.last (s + 2)))

/-- `nestF_r(t) = sum_{eps in {0,1}^r} (-1)^|eps| t^{asc(D_C(eps))}` for the nested family. -/
def nestF (R : Type) [CommRing R] (t : R) (r : Nat) : R :=
  altSum R r (fun eps => t ^ nestCycleExp r eps)

/-- Complementary dual sum `sum (-1)^|eps| t^{r+1 - asc}` for the nested family. -/
def nestFdual (R : Type) [CommRing R] (t : R) (r : Nat) : R :=
  altSum R r (fun eps => t ^ (r + 1 - nestCycleExp r eps))

/-- Full symmetric sum `nestS_r(t) = nestF_r(t) + nestFdual_r(t)`. -/
def nestS (R : Type) [CommRing R] (t : R) (r : Nat) : R :=
  nestF R t r + nestFdual R t r

theorem pow_nestCycleExp_snoc_snoc (R : Type) [CommRing R] (t : R) (s : Nat)
    (g' : Fin (s + 1) -> Bool) (a b : Bool) :
    t ^ nestCycleExp (s + 3) (snoc (snoc g' a) b) =
      nestPrefWeight R t (s + 1) a g' * t ^ nestTermAsc a b := by
  have hcyc : nestCycleExp (s + 3) (snoc (snoc g' a) b) =
      nestPrefixExp (s + 2) (snoc g' a) + nestTermAsc a b := by
    rw [show nestCycleExp (s + 3) (snoc (snoc g' a) b) =
        nestPrefixExp (s + 2) (fun i : Fin (s + 2) => snoc (snoc g' a) b (Fin.castSucc i)) +
        nestTermAsc (snoc (snoc g' a) b (Fin.castSucc (Fin.last (s + 1))))
          (snoc (snoc g' a) b (Fin.last (s + 2))) from rfl]
    have hop : (fun i : Fin (s + 2) => snoc (snoc g' a) b (Fin.castSucc i)) = snoc g' a := by
      funext i
      exact snoc_castSucc (snoc g' a) b i
    rw [hop, snoc_castSucc, snoc_last, snoc_last]
  rw [hcyc, Semiring.pow_add]
  unfold nestPrefWeight
  rfl

theorem nestF_eq_contract_s (R : Type) [CommRing R] (t : R) (s : Nat) :
    nestF R t (s + 3) =
      nestPvec R t (s + 1) false *
        (t ^ nestTermAsc false false - t ^ nestTermAsc false true) +
      nestPvec R t (s + 1) true *
        (t ^ nestTermAsc true false - t ^ nestTermAsc true true) := by
  let bf : R := t ^ nestTermAsc false false - t ^ nestTermAsc false true
  let bt : R := t ^ nestTermAsc true false - t ^ nestTermAsc true true
  let Af : R := altSum R (s + 1) (fun g => nestPrefWeight R t (s + 1) false g)
  let At : R := altSum R (s + 1) (fun g => nestPrefWeight R t (s + 1) true g)
  have hstep : nestF R t (s + 3) =
      altSum R (s + 1) (fun g' : Fin (s + 1) -> Bool =>
        (nestPrefWeight R t (s + 1) false g' * bf) -
        (nestPrefWeight R t (s + 1) true g' * bt)) := by
    unfold nestF
    rw [show altSum R (s + 3) (fun eps => t ^ nestCycleExp (s + 3) eps) =
        altSum R (s + 1) (fun g' : Fin (s + 1) -> Bool =>
          (t ^ nestCycleExp (s + 3) (snoc (snoc g' false) false) -
           t ^ nestCycleExp (s + 3) (snoc (snoc g' false) true)) -
          (t ^ nestCycleExp (s + 3) (snoc (snoc g' true) false) -
           t ^ nestCycleExp (s + 3) (snoc (snoc g' true) true))) from rfl]
    apply altSum_congr
    intro g'
    rw [pow_nestCycleExp_snoc_snoc, pow_nestCycleExp_snoc_snoc,
        pow_nestCycleExp_snoc_snoc, pow_nestCycleExp_snoc_snoc]
    simp only [bf, bt]
    grind
  rw [hstep]
  have hlin : altSum R (s + 1) (fun g' : Fin (s + 1) -> Bool =>
        (nestPrefWeight R t (s + 1) false g' * bf) -
        (nestPrefWeight R t (s + 1) true g' * bt)) = Af * bf - At * bt := by
    rw [altSum_sub, altSum_mul_right, altSum_mul_right]
  rw [hlin]
  have hPf : nestPvec R t (s + 1) false = Af := by
    rw [nestPvec_eq_explicit R t (s + 1) false]
    simp [Af, bitSign] <;> grind
  have hPt : nestPvec R t (s + 1) true = -At := by
    rw [nestPvec_eq_explicit R t (s + 1) true]
    simp [At, bitSign] <;> grind
  rw [hPf, hPt]
  simp only [bf, bt, nestTermAsc]
  grind

theorem nestF_eq_pvec_false (R : Type) [CommRing R] (t : R) (r : Nat) (hr : 3 <= r) :
    nestF R t r = nestPvec R t (r - 2) false * (1 - t) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
  rw [nestF_eq_contract_s R t s]
  have hsub : s + 3 - 2 = s + 1 := by omega
  rw [hsub]
  simp only [nestTermAsc]
  grind

theorem nestF_eq_matrix (R : Type) [CommRing R] (t : R) (r : Nat) (hr : 3 <= r) :
    nestF R t r =
      dotVec (rowMul (rowMul (nestV0 t) (nestM1 t)) (Mat2.pow (nestM3 t) (r - 3))) (nestW t) := by
  rw [nestF_eq_pvec_false R t r hr]
  have hr2 : r - 2 = (r - 3) + 1 := by omega
  rw [hr2]
  have hp := congrArg Prod.fst (nestPvec_vec_pow R t (r - 3))
  have hfst : nestPvec R t ((r - 3) + 1) false =
      (rowMul (rowMul (nestV0 t) (nestM1 t)) (Mat2.pow (nestM3 t) (r - 3))).1 := by
    simpa [vecOfFun] using hp
  rw [hfst]
  simp [dotVec, nestW]
  grind

/-- Exact closed form at `r = 3` (`m = 6`): `F_3(t) = -t (t - 1)^2`. -/
theorem nestF_closed_three (R : Type) [CommRing R] (t : R) :
    nestF R t 3 = -(t * (t - 1) ^ 2) := by
  rw [nestF_eq_matrix R t 3 (by omega), show 3 - 3 = 0 by omega,
      pow_zero_mat, rowMul_one, nestV0_mul_M1]
  unfold dotVec nestW
  simp only
  grind

/-- Exact closed form for all `r ≥ 4` (`m ≥ 7`): `F_r(t) = -t^2 (t - 1)^(r - 2)`. -/
theorem nestF_closed_ge4 (R : Type) [CommRing R] (t : R) (r : Nat) (hr : 4 <= r) :
    nestF R t r = -(t ^ 2 * (t - 1) ^ (r - 2)) := by
  rw [nestF_eq_matrix R t r (by omega), nestM3_pow t (r - 3) (by omega), nestV0_mul_M1]
  unfold dotVec rowMul scaleMat nestM3 nestW
  simp only
  have hexp : r - 2 = (r - 3 - 1) + 1 + 1 := by omega
  rw [hexp, Semiring.pow_succ (t - 1) ((r - 3 - 1) + 1), Semiring.pow_succ (t - 1) (r - 3 - 1)]
  grind

theorem nestFirstAsc_le_one (a b : Bool) : nestFirstAsc a b ≤ 1 := by
  unfold nestFirstAsc; split <;> omega

theorem nestMidAsc_le_one (a : Bool) : nestMidAsc a ≤ 1 := by
  unfold nestMidAsc; split <;> omega

theorem nestTermAsc_le_one (a b : Bool) : nestTermAsc a b ≤ 1 := by
  unfold nestTermAsc; split <;> omega

theorem nestPrefixExp_le : (n : Nat) -> (g : Fin n -> Bool) -> nestPrefixExp n g ≤ n
  | 0, _ => by simp [nestPrefixExp]
  | 1, _ => by simp [nestPrefixExp]
  | 2, g => by
      unfold nestPrefixExp
      have h := nestFirstAsc_le_one (g ⟨0, by omega⟩) (g ⟨1, by omega⟩)
      omega
  | m + 3, g => by
      unfold nestPrefixExp
      have ih := nestPrefixExp_le (m + 2) (fun i : Fin (m + 2) => g (Fin.castSucc i))
      have hm := nestMidAsc_le_one (g (Fin.castSucc (Fin.last (m + 1))))
      omega

theorem nestCycleExp_le (r : Nat) (hr : 3 <= r) (eps : Fin r -> Bool) :
    nestCycleExp r eps ≤ r + 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
  have hpre := nestPrefixExp_le (s + 2) (fun i : Fin (s + 2) => eps (Fin.castSucc i))
  have hterm := nestTermAsc_le_one
    (eps (Fin.castSucc (Fin.last (s + 1)))) (eps (Fin.last (s + 2)))
  have hcyc : nestCycleExp (s + 3) eps =
      nestPrefixExp (s + 2) (fun i : Fin (s + 2) => eps (Fin.castSucc i)) +
      nestTermAsc (eps (Fin.castSucc (Fin.last (s + 1)))) (eps (Fin.last (s + 2))) := rfl
  omega

theorem nestFdual_eq_inv {K : Type} [Field K] (t : K) (ht : t ≠ 0)
    (r : Nat) (hr : 3 <= r) :
    nestFdual K t r = t ^ (r + 1) * nestF K t⁻¹ r := by
  unfold nestFdual nestF
  have hterm : ∀ eps : Fin r -> Bool,
      t ^ (r + 1 - nestCycleExp r eps) = t ^ (r + 1) * (t⁻¹) ^ (nestCycleExp r eps) := by
    intro eps
    exact (pow_mul_inv_pow_eq t ht (r + 1) (nestCycleExp r eps)
      (nestCycleExp_le r hr eps)).symm
  calc altSum K r (fun eps => t ^ (r + 1 - nestCycleExp r eps))
      = altSum K r (fun eps => t ^ (r + 1) * (t⁻¹) ^ (nestCycleExp r eps)) := by
        apply altSum_congr; intro eps; exact hterm eps
    _ = t ^ (r + 1) * altSum K r (fun eps => (t⁻¹) ^ (nestCycleExp r eps)) := by
        rw [altSum_mul_left]

theorem nestS_eq_field {K : Type} [Field K] (t : K) (ht : t ≠ 0)
    (r : Nat) (hr : 3 <= r) :
    nestS K t r = nestF K t r + t ^ (r + 1) * nestF K t⁻¹ r := by
  unfold nestS
  rw [nestFdual_eq_inv t ht r hr]

theorem neg_one_pow_add_two (R : Type) [CommRing R] (n : Nat) :
    (-1 : R) ^ (n + 2) = (-1 : R) ^ n := by
  rw [pow_add_comm R (-1) n 2]
  have h2 : (-1 : R) ^ 2 = 1 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, pow_add_comm R (-1) 1 1, pow_one_comm]
    grind
  rw [h2, Semiring.mul_one]

/-- Exact symmetric sum at `r = 3` (`m = 6`): `S_3(t) = -2t(t - 1)^2`. -/
theorem nestS_closed_three {K : Type} [Field K] (t : K) (ht : t ≠ 0) :
    nestS K t 3 = -(2 * t * (t - 1) ^ 2) := by
  rw [nestS_eq_field t ht 3 (by omega), nestF_closed_three K t, nestF_closed_three K t⁻¹,
      inv_sub_one_pow t ht 2]
  have hinv3 : (t⁻¹) * (t⁻¹) ^ 2 = (t⁻¹) ^ 3 := by
    rw [show (3 : Nat) = 1 + 2 by omega, pow_add_comm K (t⁻¹) 1 2, pow_one_comm]
  have hmain := pow_mul_inv_pow_eq t ht 4 3 (by omega)
  have hexp : 4 - 3 = 1 := by omega
  rw [hexp, pow_one_comm] at hmain
  have h2 : (-1 : K) ^ 2 = 1 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, pow_add_comm K (-1) 1 1, pow_one_comm]
    grind
  have hl : t ^ (3 + 1) * (-(t⁻¹ * ((-1) ^ 2 * (t - 1) ^ 2 * (t⁻¹) ^ 2))) =
      -((t ^ 4 * (t⁻¹) ^ 3) * ((-1) ^ 2 * (t - 1) ^ 2)) := by
    rw [← hinv3]
    have h4 : (3 : Nat) + 1 = 4 := rfl
    rw [h4]
    grind
  rw [hl, hmain, h2]
  grind

/-- Exact symmetric sum for ALL `r ≥ 4` (`m ≥ 7`):
`S_r(t) = -t (t - 1)^(r - 2) (t + (-1)^r)`. -/
theorem nestS_closed_ge4 {K : Type} [Field K] (t : K) (ht : t ≠ 0)
    (r : Nat) (hr : 4 <= r) :
    nestS K t r = -(t * (t - 1) ^ (r - 2) * (t + (-1) ^ r)) := by
  rw [nestS_eq_field t ht r (by omega), nestF_closed_ge4 K t r hr,
      nestF_closed_ge4 K t⁻¹ r hr, inv_sub_one_pow t ht (r - 2)]
  have hinvr : (t⁻¹) ^ 2 * (t⁻¹) ^ (r - 2) = (t⁻¹) ^ r := by
    rw [← pow_add_comm K (t⁻¹) 2 (r - 2)]
    have hsum : 2 + (r - 2) = r := by omega
    rw [hsum]
  have hmain := pow_mul_inv_pow_eq t ht (r + 1) r (by omega)
  have hexp : r + 1 - r = 1 := by omega
  rw [hexp, pow_one_comm] at hmain
  have hneg : (-1 : K) ^ (r - 2) = (-1 : K) ^ r := by
    have h := neg_one_pow_add_two K (r - 2)
    have hr' : (r - 2) + 2 = r := by omega
    rw [hr'] at h
    exact h.symm
  have hl : t ^ (r + 1) * (-((t⁻¹) ^ 2 * ((-1) ^ (r - 2) * (t - 1) ^ (r - 2) * (t⁻¹) ^ (r - 2)))) =
      -((t ^ (r + 1) * (t⁻¹) ^ r) * ((-1) ^ (r - 2) * (t - 1) ^ (r - 2))) := by
    rw [← hinvr]
    grind
  rw [hl, hmain, hneg]
  grind

/-! ### Universal field nonvanishing (holds over `ℂ` and every field with `2 ≠ 0`, no order axioms needed) -/

theorem neg_one_pow_ring_cases (R : Type) [CommRing R] (r : Nat) :
    (-1 : R) ^ r = 1 ∨ (-1 : R) ^ r = -1 := by
  induction r with
  | zero => left; rw [Semiring.pow_zero]
  | succ r ih =>
      rw [Semiring.pow_succ]
      rcases ih with h | h
      · right; rw [h]; grind
      · left; rw [h]; grind

theorem neg_one_pow_ring_odd (R : Type) [CommRing R] (r : Nat) (hodd : r % 2 = 1) :
    (-1 : R) ^ r = -1 := by
  have hr : r = 2 * (r / 2) + 1 := by omega
  rw [hr]
  clear hr hodd
  induction (r / 2) with
  | zero => rw [show 2 * 0 + 1 = 1 by omega, pow_one_comm]
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, neg_one_pow_add_two, ih]

/-- Over ANY field `K` with `2 ≠ 0` (in particular `ℂ`), `nestS K t 3 ≠ 0`
whenever `t ∉ {0, 1}`. -/
theorem nestS_ne_zero_three_field {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (t : K) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    nestS K t 3 ≠ 0 := by
  rw [nestS_closed_three t h0]
  have htm : t - 1 ≠ 0 := by intro h; apply h1; grind
  have hprod : 2 * t * (t - 1) ^ 2 ≠ 0 :=
    mul_ne_zero_field (mul_ne_zero_field h2 h0) (pow_ne_zero_field htm 2)
  intro hneg
  apply hprod
  grind

/-- Over ANY field `K` (no characteristic or order restriction), for every `r ≥ 4`,
`nestS K t r ≠ 0` whenever `t ∉ {0, 1, -1}`. -/
theorem nestS_ne_zero_ge4_field {K : Type} [Field K]
    (r : Nat) (hr : 4 <= r) (t : K) (h0 : t ≠ 0) (h1 : t ≠ 1) (hm1 : t ≠ -1) :
    nestS K t r ≠ 0 := by
  rw [nestS_closed_ge4 t h0 r hr]
  have htm : t - 1 ≠ 0 := by intro h; apply h1; grind
  have hlast : t + (-1 : K) ^ r ≠ 0 := by
    rcases neg_one_pow_ring_cases K r with hp | hp
    · rw [hp]; intro h; apply hm1; grind
    · rw [hp]; intro h; apply h1; grind
  have hprod : t * (t - 1) ^ (r - 2) * (t + (-1) ^ r) ≠ 0 :=
    mul_ne_zero_field (mul_ne_zero_field h0 (pow_ne_zero_field htm (r - 2))) hlast
  intro hneg
  apply hprod
  grind

/-- Even-cycle strengthening (`m = r + 3` even, i.e., odd `r ≥ 3`): over ANY field `K`
with `2 ≠ 0`, `nestS K t r ≠ 0` whenever `t ∉ {0, 1}` (even `t = -1` does not vanish!). -/
theorem nestS_ne_zero_odd_r_field {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (r : Nat) (hr : 3 <= r) (hodd : r % 2 = 1) (t : K) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    nestS K t r ≠ 0 := by
  by_cases h3 : r = 3
  · subst h3
    exact nestS_ne_zero_three_field h2 t h0 h1
  · have hr4 : 4 <= r := by omega
    rw [nestS_closed_ge4 t h0 r hr4, neg_one_pow_ring_odd K r hodd]
    have htm : t - 1 ≠ 0 := by intro h; apply h1; grind
    have hlast : t + (-1 : K) ≠ 0 := by intro h; apply h1; grind
    have hprod : t * (t - 1) ^ (r - 2) * (t + (-1 : K)) ≠ 0 :=
      mul_ne_zero_field (mul_ne_zero_field h0 (pow_ne_zero_field htm (r - 2))) hlast
    intro hneg
    apply hprod
    grind

/-- Universal nonvanishing for ALL `r ≥ 3` over ANY field `K` with `2 ≠ 0`
(including `ℂ`): `t ∉ {0, 1, -1} → nestS K t r ≠ 0`. -/
theorem nestS_ne_zero_all_r_field {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (r : Nat) (hr : 3 <= r) (t : K) (h0 : t ≠ 0) (h1 : t ≠ 1) (hm1 : t ≠ -1) :
    nestS K t r ≠ 0 := by
  by_cases h3 : r = 3
  · subst h3
    exact nestS_ne_zero_three_field h2 t h0 h1
  · exact nestS_ne_zero_ge4_field r (by omega) t h0 h1 hm1

/-- Common nonzero extraction factor `y₀^(n - k) * (t₀ - 1)^2` in Lemma `lem:four`
over any field `K` (including `ℂ`) whenever `y₀ ≠ 0` and `t₀ ≠ 1`. -/
theorem extraction_factor_ne_zero_field {K : Type} [Field K]
    (y0 t0 : K) (hy0 : y0 ≠ 0) (ht1 : t0 ≠ 1) (d : Nat) :
    y0 ^ d * (t0 - 1) ^ 2 ≠ 0 := by
  have htm : t0 - 1 ≠ 0 := by intro h; apply ht1; grind
  exact mul_ne_zero_field (pow_ne_zero_field hy0 d) (pow_ne_zero_field htm 2)

/-! ### Algebraic Bézout identity for the alternative two-family proof (Remark) -/

/-- Exact polynomial Bézout identity in any commutative ring for odd `r = 2q + 1 ≥ 5`. -/
theorem bezout_identity_odd {R : Type} [CommRing R] (t : R) (q : Nat) (hq : 2 <= q) :
    (t - 1) * (-(t * (t - 1) ^ (q + 1) * (t ^ (q - 1) + (-1) ^ (q + 1)))) +
      t * (t * (t - 1) ^ (q + 2) * (t ^ (q - 2) + (-1) ^ q)) =
    (-1) ^ q * t * (t - 1) ^ (q + 2) * (t + 1) := by
  have hq1 : q - 1 = (q - 2) + 1 := by omega
  have hp1 : t ^ (q - 1) = t ^ (q - 2) * t := by
    rw [hq1, Semiring.pow_succ]
  have hp2 : (t - 1) ^ (q + 2) = (t - 1) ^ (q + 1) * (t - 1) := by
    rw [show q + 2 = (q + 1) + 1 by omega, Semiring.pow_succ]
  have hsgn : (-1 : R) ^ (q + 1) = -((-1 : R) ^ q) := by
    rw [Semiring.pow_succ]
    grind
  rw [hp1, hp2, hsgn]
  grind

/-- Exact polynomial Bézout identity in any commutative ring for even `r = 2q ≥ 4`. -/
theorem bezout_identity_even {R : Type} [CommRing R] (t : R) (q : Nat) (hq : 2 <= q) :
    (t - 1) * (t * (t - 1) ^ q * (t ^ (q - 1) + (-1) ^ q)) +
      t * (-(t * (t - 1) ^ (q + 1) * (t ^ (q - 2) + (-1) ^ (q + 1)))) =
    (-1) ^ q * t * (t - 1) ^ (q + 1) * (t + 1) := by
  have hq1 : q - 1 = (q - 2) + 1 := by omega
  have hp1 : t ^ (q - 1) = t ^ (q - 2) * t := by
    rw [hq1, Semiring.pow_succ]
  have hp2 : (t - 1) ^ (q + 1) = (t - 1) ^ q * (t - 1) := by
    rw [Semiring.pow_succ]
  have hsgn : (-1 : R) ^ (q + 1) = -((-1 : R) ^ q) := by
    rw [Semiring.pow_succ]
    grind
  rw [hp1, hp2, hsgn]
  grind
