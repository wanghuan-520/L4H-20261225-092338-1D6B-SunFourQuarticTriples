import Mathlib
namespace Quartic

def Rep (n x y z w : ℕ) := 5*n=5*(6*x^4+y^2)+6*z^4+w^2

lemma sq16 (x : ℕ) : (x^2%16=0 ∧ 4 ∣ x) ∨ x^2%16=1 ∨ x^2%16=4 ∨ x^2%16=9 := by
  have e : x^2%16=(x%16)^2%16 := Nat.pow_mod _ _ _
  have t : ∀ i : Fin 16, (i.val^2%16=0 ∧ i.val%4=0) ∨ i.val^2%16=1 ∨
      i.val^2%16=4 ∨ i.val^2%16=9 := by decide
  have h := t ⟨x%16,by omega⟩
  dsimp at h
  omega

lemma fourth (x : ℕ) : (x^4%16=0 ∧ 2 ∣ x) ∨ x^4%16=1 := by
  have e : x^4%16=(x%16)^4%16 := Nat.pow_mod _ _ _
  have t : ∀ i : Fin 16, (i.val^4%16=0 ∧ i.val%2=0) ∨ i.val^4%16=1 := by decide
  have h := t ⟨x%16,by omega⟩
  dsimp at h
  omega

lemma descend {n x y z w : ℕ} (e : Rep (16*n) x y z w) :
    ∃ a b c d, Rep n a b c d ∧ x=2*a ∧ y=4*b ∧ z=2*c ∧ w=4*d := by
  unfold Rep at e
  have hx := fourth x
  have hy := sq16 y
  have hz := fourth z
  have hw := sq16 w
  have d : 2 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z ∧ 4 ∣ w := by
    have k : (30*(x^4%16)+5*(y^2%16)+6*(z^4%16)+w^2%16)%16=0 := by omega
    clear e
    omega
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ := d
  refine ⟨a,b,c,d,?_,rfl,rfl,rfl,rfl⟩
  unfold Rep
  rw [mul_pow,mul_pow,mul_pow,mul_pow] at e
  omega

lemma seed (x y z w : ℕ) (h : Rep 13 x y z w) : x=1 ∧ y=2 ∧ z=1 ∧ w=3 := by
  unfold Rep at h
  have hx : x < 2 := by
    by_contra! a
    have := Nat.pow_le_pow_left a 4
    omega
  have hy : y < 4 := by
    by_contra! a
    have := Nat.pow_le_pow_left a 2
    omega
  have hz : z < 2 := by
    by_contra! a
    have := Nat.pow_le_pow_left a 4
    omega
  have hw : w < 9 := by
    by_contra! a
    have := Nat.pow_le_pow_left a 2
    omega
  have test : ∀ a : Fin 2, ∀ b : Fin 4, ∀ c : Fin 2, ∀ d : Fin 9,
      5*13=5*(6*a.val^4+b.val^2)+6*c.val^4+d.val^2 →
      a.val=1 ∧ b.val=2 ∧ c.val=1 ∧ d.val=3 := by decide +kernel
  exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h

theorem single (k x y z w : ℕ) :
    Rep (16^k*13) x y z w ↔ x=2^k ∧ y=4^k*2 ∧ z=2^k ∧ w=4^k*3 := by
  induction k generalizing x y z w with
  | zero =>
    simp only [pow_zero,one_mul]
    exact ⟨seed x y z w,by rintro ⟨rfl,rfl,rfl,rfl⟩; unfold Rep; norm_num⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc,pow_succ',pow_succ']
    constructor
    · intro h
      obtain ⟨a,b,c,d,g,rfl,rfl,rfl,rfl⟩ := descend h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := (ih a b c d).mp g
      simp [mul_assoc]
    rintro ⟨rfl,rfl,rfl,rfl⟩
    have e := (ih (2^k) (4^k*2) (2^k) (4^k*3)).mpr ⟨rfl,rfl,rfl,rfl⟩
    unfold Rep at e ⊢
    linear_combination 16*e
end Quartic
#print axioms Quartic.single

