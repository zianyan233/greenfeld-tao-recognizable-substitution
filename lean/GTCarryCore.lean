module

public import Init.Data.Fin.Lemmas
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Div.Basic

@[expose] public section

/-!
Finite algebraic core for the rectangular substitution in the
Greenfeld--Tao Q10.9 note. The one-dimensional digit laws are explicit
inputs. Neither the source tiling gadgets nor substitutions on orbit
closures are formalized here.
-/

namespace GTCarry

structure DigitLaw (q : Nat) where
  digit : Int → Nat
  positive : ∀ z, 0 < digit z
  bounded : ∀ z, digit z < q
  dropZero : ∀ z : Int, digit ((q : Int) * z) = digit z
  nonzero : ∀ (z : Int) (r : Nat), 0 < r → r < q →
    digit ((q : Int) * z + (r : Int)) = r

def affine (n : Nat) (x y : Int) : Int := x + (n : Int) * y

def numerator (n a b c : Nat) : Nat := a + n * b + c

def carry (q n a b c : Nat) : Nat := numerator n a b c / q

def remainder (q n a b c : Nat) : Nat := numerator n a b c % q

theorem carry_bound {q n a b c : Nat} (hq : 0 < q)
    (ha : a < q) (hb : b < q) (hc : c ≤ n + 1) :
    carry q n a b c ≤ n + 1 := by
  have ha' : a ≤ q - 1 := Nat.le_sub_one_of_lt ha
  have hb' : b ≤ q - 1 := Nat.le_sub_one_of_lt hb
  have hsplit : (q - 1) + 1 = q := Nat.sub_add_cancel (Nat.succ_le_of_lt hq)
  have hm : n * b ≤ n * (q - 1) := Nat.mul_le_mul_left n hb'
  have htotal : numerator n a b c ≤ q * (n + 1) := calc
    numerator n a b c ≤ (q - 1) + n * (q - 1) + (n + 1) :=
      Nat.add_le_add (Nat.add_le_add ha' hm) hc
    _ = (q - 1) * (n + 1) + (n + 1) := by
      rw [Nat.mul_succ (q - 1) n, Nat.mul_comm n (q - 1),
        Nat.add_comm (q - 1) ((q - 1) * n)]
    _ = ((q - 1) + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
    _ = q * (n + 1) := by rw [hsplit]
  exact Nat.div_le_of_le_mul htotal

theorem remainder_bound {q : Nat} (hq : 0 < q) (n a b c : Nat) :
    remainder q n a b c < q :=
  Nat.mod_lt (numerator n a b c) hq

private theorem add_exchange (a b c d : Int) :
    (a + b) + (c + d) = (a + c) + (b + d) := calc
  (a + b) + (c + d) = a + (b + (c + d)) := Int.add_assoc a b (c + d)
  _ = a + (c + (b + d)) := congrArg (fun t : Int => a + t) (Int.add_left_comm b c d)
  _ = (a + c) + (b + d) := (Int.add_assoc a c (b + d)).symm

private theorem scaled_affine (q n : Nat) (a b x y : Int) :
    affine n ((q : Int) * x + a) ((q : Int) * y + b) =
      (q : Int) * affine n x y + (a + (n : Int) * b) := by
  have hcross : (n : Int) * ((q : Int) * y) = (q : Int) * ((n : Int) * y) := calc
    (n : Int) * ((q : Int) * y) = ((n : Int) * (q : Int)) * y :=
      (Int.mul_assoc (n : Int) (q : Int) y).symm
    _ = ((q : Int) * (n : Int)) * y :=
      congrArg (fun t : Int => t * y) (Int.mul_comm (n : Int) (q : Int))
    _ = (q : Int) * ((n : Int) * y) := Int.mul_assoc (q : Int) (n : Int) y
  calc
    affine n ((q : Int) * x + a) ((q : Int) * y + b) =
        ((q : Int) * x + a) + ((n : Int) * ((q : Int) * y) + (n : Int) * b) := by
      unfold affine
      rw [Int.mul_add (n : Int) ((q : Int) * y) b]
    _ = ((q : Int) * x + a) + ((q : Int) * ((n : Int) * y) + (n : Int) * b) := by
      rw [hcross]
    _ = ((q : Int) * x + (q : Int) * ((n : Int) * y)) + (a + (n : Int) * b) :=
      add_exchange _ _ _ _
    _ = (q : Int) * affine n x y + (a + (n : Int) * b) := by
      unfold affine
      rw [Int.mul_add (q : Int) x ((n : Int) * y)]

theorem child_argument (q n a b c : Nat) (x y : Int) :
    affine n ((q : Int) * x + (a : Int)) ((q : Int) * y + (b : Int)) + (c : Int) =
      (q : Int) * (affine n x y + (carry q n a b c : Int)) +
        (remainder q n a b c : Int) := by
  have hNat : q * carry q n a b c + remainder q n a b c = numerator n a b c :=
    Nat.div_add_mod (numerator n a b c) q
  have hInt : (q : Int) * (carry q n a b c : Int) + (remainder q n a b c : Int) =
      (a : Int) + (n : Int) * (b : Int) + (c : Int) := by
    simpa only [numerator, Int.natCast_add, Int.natCast_mul] using
      congrArg (fun z : Nat => (z : Int)) hNat
  calc
    affine n ((q : Int) * x + (a : Int)) ((q : Int) * y + (b : Int)) + (c : Int) =
        ((q : Int) * affine n x y + ((a : Int) + (n : Int) * (b : Int))) + (c : Int) :=
      congrArg (fun t : Int => t + (c : Int)) (scaled_affine q n (a : Int) (b : Int) x y)
    _ = (q : Int) * affine n x y + ((a : Int) + (n : Int) * (b : Int) + (c : Int)) :=
      Int.add_assoc _ _ _
    _ = (q : Int) * affine n x y +
        ((q : Int) * (carry q n a b c : Int) + (remainder q n a b c : Int)) := by
      rw [hInt]
    _ = (q : Int) * (affine n x y + (carry q n a b c : Int)) +
        (remainder q n a b c : Int) := by
      rw [Int.mul_add (q : Int) (affine n x y) (carry q n a b c : Int), Int.add_assoc]

theorem child_digit {q : Nat} (D : DigitLaw q) (hq : 0 < q)
    (n a b c : Nat) (x y : Int) :
    D.digit (affine n ((q : Int) * x + (a : Int)) ((q : Int) * y + (b : Int)) +
        (c : Int)) =
      if remainder q n a b c = 0 then
        D.digit (affine n x y + (carry q n a b c : Int))
      else remainder q n a b c := by
  rw [child_argument]
  by_cases hr : remainder q n a b c = 0
  · simpa [hr] using D.dropZero (affine n x y + (carry q n a b c : Int))
  · have hrp : 0 < remainder q n a b c := Nat.pos_of_ne_zero hr
    simpa only [if_neg hr] using
      D.nonzero (affine n x y + (carry q n a b c : Int))
        (remainder q n a b c) hrp (remainder_bound hq n a b c)

theorem child_residue (q n a b : Nat) (x y : Int) :
    (affine n ((q : Int) * x + (a : Int)) ((q : Int) * y + (b : Int)) %
      (q : Int)).toNat = remainder q n a b 0 := by
  have hAff :
      affine n ((q : Int) * x + (a : Int)) ((q : Int) * y + (b : Int)) =
        (q : Int) * affine n x y + ((a : Int) + (n : Int) * (b : Int)) :=
    scaled_affine q n (a : Int) (b : Int) x y
  have hCast : (remainder q n a b 0 : Int) =
      ((a : Int) + (n : Int) * (b : Int)) % (q : Int) := by
    calc
      (remainder q n a b 0 : Int) = (((a + n * b) % q : Nat) : Int) := rfl
      _ = ((a : Int) + (n : Int) * (b : Int)) % (q : Int) := by
        simpa only [Int.natCast_add, Int.natCast_mul] using Int.natCast_emod (a + n * b) q
  calc
    (affine n ((q : Int) * x + (a : Int)) ((q : Int) * y + (b : Int)) %
        (q : Int)).toNat = (((a : Int) + (n : Int) * (b : Int)) % (q : Int)).toNat := by
      rw [hAff, Int.mul_add_emod_self_left]
    _ = (remainder q n a b 0 : Int).toNat := congrArg Int.toNat hCast.symm
    _ = remainder q n a b 0 := Int.toNat_natCast _

abbrev State (q n : Nat) := Fin q × (Fin (n + 2) → Fin q)

def boundedResidue {q : Nat} (hq : 0 < q) (z : Int) : Fin q :=
  ⟨(z % (q : Int)).toNat, by
    have hq' : (0 : Int) < (q : Int) := Int.natCast_pos.mpr hq
    have hz₀ : 0 ≤ z % (q : Int) := Int.emod_nonneg z (Int.ne_of_gt hq')
    have hz₁ : z % (q : Int) < (q : Int) := Int.emod_lt_of_pos z hq'
    have hcast : ((z % (q : Int)).toNat : Int) = z % (q : Int) :=
      Int.toNat_of_nonneg hz₀
    rw [← hcast] at hz₁
    exact Int.ofNat_lt.mp hz₁⟩

def atSite {q n : Nat} (D : DigitLaw q) (hq : 0 < q) (x y : Int) : State q n :=
  (boundedResidue hq (affine n x y), fun c =>
    ⟨D.digit (affine n x y + (c.val : Int)), D.bounded _⟩)

def carryIndex {q n : Nat} (hq : 0 < q) (a b : Fin q) (c : Fin (n + 2)) :
    Fin (n + 2) :=
  ⟨carry q n a.val b.val c.val,
    Nat.lt_add_one_of_le (carry_bound hq a.isLt b.isLt (Nat.le_of_lt_add_one c.isLt))⟩

def child {q n : Nat} (hq : 0 < q) (a b : Fin q) (w : State q n) : State q n :=
  (⟨remainder q n a.val b.val 0, remainder_bound hq n a.val b.val 0⟩,
    fun c =>
      if remainder q n a.val b.val c.val = 0 then w.2 (carryIndex hq a b c)
      else ⟨remainder q n a.val b.val c.val, remainder_bound hq n a.val b.val c.val⟩)

theorem site_digit_positive {q n : Nat} (D : DigitLaw q) (hq : 0 < q)
    (x y : Int) (c : Fin (n + 2)) : 0 < ((atSite D hq x y).2 c).val :=
  D.positive _

theorem child_correct {q n : Nat} (D : DigitLaw q) (hq : 0 < q)
    (a b : Fin q) (x y : Int) :
    child hq a b (atSite (n := n) D hq x y) =
      atSite (n := n) D hq ((q : Int) * x + (a.val : Int)) ((q : Int) * y + (b.val : Int)) := by
  apply Prod.ext
  · apply Fin.ext
    exact (child_residue q n a.val b.val x y).symm
  · funext c
    apply Fin.ext
    change (if remainder q n a.val b.val c.val = 0 then
        (⟨D.digit (affine n x y + (carry q n a.val b.val c.val : Int)),
          D.bounded _⟩ : Fin q)
      else ⟨remainder q n a.val b.val c.val, remainder_bound hq n a.val b.val c.val⟩).val =
        D.digit (affine n ((q : Int) * x + (a.val : Int)) ((q : Int) * y + (b.val : Int)) +
          (c.val : Int))
    have hd := (child_digit D hq n a.val b.val c.val x y).symm
    by_cases hr : remainder q n a.val b.val c.val = 0
    · rw [if_pos hr] at hd ⊢
      exact hd
    · rw [if_neg hr] at hd ⊢
      exact hd

end GTCarry

#print axioms GTCarry.carry_bound
#print axioms GTCarry.remainder_bound
#print axioms GTCarry.child_argument
#print axioms GTCarry.child_digit
#print axioms GTCarry.child_residue
#print axioms GTCarry.site_digit_positive
#print axioms GTCarry.child_correct
