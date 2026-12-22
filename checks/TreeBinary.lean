import Std

/-!
Arithmetic kernel of the binary-tree construction. Layers are indexed by
absolute depth. The link from graph distances to path sums, the derivation
of the slot inequalities, and the induction on the tree are on paper.
This file uses only the standard library. No external tactic oracle.
-/
namespace TreeBinary

/-- A failed test one power higher passes the required divisibility to
the sum. The two path tails may be different multiples of 2k. -/
theorem carry {a b k : Nat} (ha : k ∣ a) {u v : Nat}
    (hu : 2*k ∣ u) (hv : 2*k ∣ v) (hit : a + u = b + v) :
    2*k ∣ a + b := by
  have h : 2*k ∣ a+b+v := by
    rw [Nat.add_assoc, ← hit, ← Nat.add_assoc, ← Nat.two_mul]
    exact Nat.dvd_add (Nat.mul_dvd_mul_left _ ha) hu
  exact (Nat.dvd_add_iff_left hv).mpr h

/-- All terms at path offset e>=1 are multiples of the comparison modulus.
Here k=j-F-1, and e is written t+1. -/
theorem tail_power {k t z : Nat} (hz : 2^(k+(t+1)) ∣ z) :
    2*2^k ∣ z := by
  rw [Nat.mul_comm, ← Nat.pow_succ]
  apply Nat.dvd_trans _ hz
  exact Nat.pow_dvd_pow 2 (by omega)

theorem sum_tail {m : Nat} (L : List Nat) (h : ∀ z ∈ L, m ∣ z) : m ∣ L.sum := by
  induction L with
  | nil => exact Nat.dvd_zero _
  | cons x l ih =>
    simp only [List.sum_cons]
    exact Nat.dvd_add (h _ (by simp)) (ih (fun z hz => h _ (by simp [hz])))

/-- A possible parity 1 in one component gives at least two slots on that
side in the exceptional case. If no slot is available on the other side,
three slots suffice, including when one must first cross a gap of one. -/
def Room (s t : Nat) : Prop :=
  2 ≤ s ∧ (1 ≤ t ∨ 3 ≤ s)

/-- Select at most three new marks. 'same' says that the two layer profiles
strictly above the active level coincide. The paths of length one and all
longer paths are treated together. -/
theorem select (a b s t x y : Nat) (same : Prop) (free : 1 ≤ s+t)
    (room : same → x % 2 ≠ y % 2 → Room s t ∨ Room t s) :
    ∃ p q : Nat, p ≤ s ∧ q ≤ t ∧ p+q ≤ 3 ∧
      ((same → x % 2 ≠ y % 2 → False) → p+q ≤ 1) ∧
      (same → a+p ≠ b+q) ∧
      (∀ u v : Nat, u%2 = x%2 → v%2 = y%2 → a+p+u ≠ b+q+v) := by
  by_cases special : same ∧ x % 2 ≠ y % 2
  · have h := room special.1 special.2
    unfold Room at h
    by_cases ha : (a+x)%2 ≠ (b+y)%2 ∧ a ≠ b
    · exact ⟨0,0,by omega,by omega,by omega,by omega,by omega,by omega⟩
    by_cases hh : a = b
    · by_cases hs : 2 ≤ s
      · exact ⟨2,0,by omega,by omega,by omega,by intro z; exact False.elim (z special.1 special.2),by omega,by omega⟩
      · exact ⟨0,2,by omega,by omega,by omega,by intro z; exact False.elim (z special.1 special.2),by omega,by omega⟩
    by_cases hs : 1 ≤ s ∧ a + 1 ≠ b
    · exact ⟨1,0,by omega,by omega,by omega,by omega,by omega,by omega⟩
    by_cases ht : 1 ≤ t ∧ b + 1 ≠ a
    · exact ⟨0,1,by omega,by omega,by omega,by omega,by omega,by omega⟩
    by_cases hl : 3 ≤ s
    · exact ⟨3,0,by omega,by omega,by omega,by intro z; exact False.elim (z special.1 special.2),by omega,by omega⟩
    · exact ⟨0,3,by omega,by omega,by omega,by intro z; exact False.elim (z special.1 special.2),by omega,by omega⟩
  · have hh : same → x%2 = y%2 := by
      intro h
      exact Classical.byContradiction fun e => special ⟨h,e⟩
    by_cases ha : (a+x)%2 ≠ (b+y)%2
    · exact ⟨0,0,by omega,by omega,by omega,by omega,by intro hc; specialize hh hc; omega,by omega⟩
    by_cases hs : 1 ≤ s
    · exact ⟨1,0,by omega,by omega,by omega,by omega,by intro hc; specialize hh hc; omega,by omega⟩
    · exact ⟨0,1,by omega,by omega,by omega,by omega,by intro hc; specialize hh hc; omega,by omega⟩

/-- Relative cost on an arm disjoint from the reference path.
At a costly fork both child arms have at least two credits. -/
theorem off_path (i j p q : Nat) (hi : p+2 ≤ i) (hj : q+2 ≤ j) :
    p + q + 2 + 2 ≤ i+j+1 := by omega

theorem on_path (i j p q : Nat) (hi : p ≤ i) (hj : q+2 ≤ j) :
    p+q+2 ≤ i+j := by omega

end TreeBinary
#print axioms TreeBinary.carry
#print axioms TreeBinary.tail_power
#print axioms TreeBinary.sum_tail
#print axioms TreeBinary.select
#print axioms TreeBinary.off_path
#print axioms TreeBinary.on_path

namespace TreeBinary.Centre

/-- A binary split at one higher precision. -/
theorem next_digit (a b : Nat) (total : (a+b)%4=0) (even : a%2=0) :
    a%4=b%4 := by omega

/-- Congruence used for the third central arm, when toggling two bits
on the last consumed level. -/
theorem shift (a b c : Nat) (change : (a+2)%4=b%4) :
    (a+c)%4 ≠ (b+c)%4 := by omega

/-- Slope s=0 or s=1 of the child responses. In either case the affine
form (second coordinate + s times first coordinate) is constant mod 2.
The first coordinate is allowed to take either parity. -/
theorem slope (x y a b : Nat) (h : x%2 ≠ y%2) :
    ∃ s : Nat, s ≤ 1 ∧ (a+s*x)%2 = (b+s*y)%2 := by
  by_cases hh : a%2=b%2
  · exact ⟨0,by decide,by simp [hh]⟩
  · exact ⟨1,by decide,by simp only [Nat.one_mul]; omega⟩

theorem pigeon (s t u : Nat) (hs : s ≤ 1) (ht : t ≤ 1) (hu : u ≤ 1) :
    s=t ∨ t=u ∨ s=u := by omega

/-- A common slope and unequal intercepts rule out a common response. -/
theorem disjoint (a b x y s i j : Nat)
    (ha : (a+s*x)%2=i) (hb : (b+s*y)%2=j) (h : i ≠ j) :
    x ≠ y ∨ a ≠ b := by
  by_cases hx : x=y
  · right
    intro eq
    subst y b
    exact h (ha.symm.trans hb)
  · exact Or.inl hx

/-- If the two level-2 matches covered all children, summing the
level-2 path equations would force two equal parities. -/
theorem orient (a b x y z w : Nat)
    (hi : (x+y)%4=(z+w)%4) (lo : a%2 ≠ b%2) :
    ¬(a+x=b+z ∧ a+y=b+w) ∧ ¬(a+x=b+w ∧ a+y=b+z) := by omega

/-- If both parity classes of children appear, a two-by-two equality
relation is contained in one matching. This also covers a single match. -/
theorem matching (x y z w : Nat) (h : x%2 ≠ y%2) (g : z%2 ≠ w%2) :
    (x ≠ z ∧ y ≠ w) ∨ (x ≠ w ∧ y ≠ z) := by omega

/-- The only two possible depth-one bits cannot distinguish three
branches whose deeper count sequences agree. -/
theorem obstruction (a b c : Bool) : a=b ∨ b=c ∨ a=c := by
  cases a <;> cases b <;> cases c <;> decide

end TreeBinary.Centre
#print axioms TreeBinary.Centre.next_digit
#print axioms TreeBinary.Centre.shift
#print axioms TreeBinary.Centre.slope
#print axioms TreeBinary.Centre.pigeon
#print axioms TreeBinary.Centre.disjoint
#print axioms TreeBinary.Centre.orient
#print axioms TreeBinary.Centre.matching
#print axioms TreeBinary.Centre.obstruction

namespace TreeBinary.Perfect
/-- A complete binary tree carrying one Boolean per vertex.
The index is its height, including the height-zero case. -/
inductive Marked : Nat → Type where
  | tip : Bool → Marked 0
  | fork {h : Nat} : Bool → Marked h → Marked h → Marked (h+1)

def bit {h : Nat} : Marked h → Bool
  | .tip b => b
  | .fork b _ _ => b

def layer {h : Nat} (T : Marked h) (j : Nat) : Nat :=
  match T, j with
  | .tip b, 0 => b.toNat
  | .tip _, _+1 => 0
  | .fork b _ _, 0 => b.toNat
  | .fork _ A B, i+1 => layer A i + layer B i

/-- Necessary local test from (1) at t=1 at every fork. -/
def Pass {h : Nat} : Marked h → Prop
  | .tip _ => True
  | .fork _ A B => Pass A ∧ Pass B ∧ layer A ≠ layer B

theorem zero {h : Nat} (T : Marked h) : layer T 0 = (bit T).toNat := by
  cases T <;> rfl

theorem profile {h : Nat} (T : Marked h) (ok : Pass T) (i : Nat) :
    layer T (i+1) = if i<h then 2^i else 0 := by
  induction T generalizing i with
  | tip b => simp [layer]
  | @fork h b A B ihA ihB =>
    obtain ⟨ha,hb,hne⟩ := ok
    cases i with
    | zero =>
      have diff : bit A ≠ bit B := by
        intro e
        apply hne
        funext i
        cases i with
        | zero => rw [zero,zero,e]
        | succ j => rw [ihA ha,ihB hb]
      change layer A 0 + layer B 0 = _
      rw [zero,zero]
      simp only [Nat.zero_lt_succ, if_true, Nat.pow_zero]
      cases a : bit A <;> cases b : bit B <;> simp_all
    | succ j =>
      change layer A (j+1) + layer B (j+1) = _
      simp only [ihA ha,ihB hb, Nat.succ_lt_succ_iff]
      split
      · rw [Nat.pow_succ, Nat.mul_two]
      · rfl

theorem same {h : Nat} {A B : Marked h} (ha : Pass A) (hb : Pass B)
    (e : bit A = bit B) : layer A = layer B := by
  funext i
  cases i with
  | zero => rw [zero,zero,e]
  | succ j => rw [profile A ha, profile B hb]

/-- No three equal-height perfect branches can satisfy the child-root
test everywhere, for arbitrary Boolean markings and unbounded heights. -/
theorem impossible {h : Nat} (A B C : Marked h)
    (ha : Pass A) (hb : Pass B) (hc : Pass C) :
    layer A = layer B ∨ layer B = layer C ∨ layer A = layer C := by
  rcases Centre.obstruction (bit A) (bit B) (bit C) with e|e|e
  · exact Or.inl (same ha hb e)
  · exact Or.inr (Or.inl (same hb hc e))
  · exact Or.inr (Or.inr (same ha hc e))

end TreeBinary.Perfect
#print axioms TreeBinary.Perfect.zero
#print axioms TreeBinary.Perfect.profile
#print axioms TreeBinary.Perfect.same
#print axioms TreeBinary.Perfect.impossible

namespace TreeBinary.Arms

/-- The two parity classes of the proposed arm positions. -/
def pos (a i : Nat) := 1 + i % 2 + (2*(a+1))*(i/2)

/-- Formula (10) is injective in the label and in the depth of the last
common ancestor. Written additively to avoid truncated subtraction. -/
theorem spacing (a i j b c : Nat) (hb : b ≤ a) (hc : c ≤ a)
    (eq : pos a i + 2*c = pos a j + 2*b) : i = j ∧ b = c := by
  unfold pos at eq
  have step : ∀ x y : Nat, x < y →
      2*(a+1)*x + 2*(a+1) ≤ 2*(a+1)*y := by
    intro x y h
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ h
  have same : i/2 = j/2 := by
    by_cases hl : i/2 < j/2
    · have := step _ _ hl
      omega
    by_cases hr : j/2 < i/2
    · have := step _ _ hr
      omega
    omega
  rw [same] at eq
  omega

theorem self_nearer (x s j : Nat) (hx : 0 < x) (hs : 0 < s) (hle : j ≤ s)
    (hj : 0 < j) : x - j + (j - x) < x+s := by omega

theorem pow_bound (h : Nat) : h+1 ≤ 2^h := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ]; omega

/-- Number of unmarked vertices in the exact construction of Theorem D.
A counts arms, P terminal parents, U vertices above the arms. -/
theorem budget (a h L A P U : Nat) (hu : 2*a+1 ≤ U) (ha : 2 ≤ A)
    (hp : 1 ≤ P) (hl : 1 ≤ L) :
    A*2^h + 2*(a+L+h) ≤ (U + A*(L+2^(h+1)-2)) + 1 + P := by
  have ht := pow_bound h
  have hb : 2*(L+2^h-2) ≤ A*(L+2^h-2) :=
    Nat.mul_le_mul_right _ ha
  have eq : L+2^(h+1)-2 = 2^h+(L+2^h-2) := by
    rw [Nat.pow_succ]; omega
  rw [eq,Nat.mul_add A]
  omega

end TreeBinary.Arms
#print axioms TreeBinary.Arms.spacing
#print axioms TreeBinary.Arms.self_nearer
#print axioms TreeBinary.Arms.pow_bound
#print axioms TreeBinary.Arms.budget

namespace TreeBinary.Centre

/-- At F=4, the correcting layer F-2 is also the layer used for the
length-one test. Here s,t are root child counts and a,b are the two
corrections from depth four. A unary root has even correction since
its only child carries the whole even total. -/
theorem coincident (a b s t : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (ha : s = 1 → a % 2 = 0) (hb : t = 1 → b % 2 = 0) :
    ∃ i j : Nat, i ≤ s ∧ j ≤ t ∧ i+j ≤ 2 ∧ i ≠ j ∧
      (i+a)%2 ≠ (j+b)%2 := by
  by_cases h : a%2 = b%2
  · exact ⟨0,1,by omega,by omega,by omega,by omega,by omega⟩
  by_cases h' : 2 ≤ t
  · exact ⟨0,2,by omega,by omega,by omega,by omega,by omega⟩
  · exact ⟨2,0,by omega,by omega,by omega,by omega,by omega⟩

end TreeBinary.Centre
#print axioms TreeBinary.Centre.coincident
