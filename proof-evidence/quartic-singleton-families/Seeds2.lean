import Family

namespace QuarticSeeds

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def isRep (n x y z w : ℕ) : Prop := 5*n=5*(2*x^4+1*y^2)+1*z^4+w^2

theorem unique60 : ∀ x y z w : ℕ, isRep 60 x y z w ↔ x=1 ∧ y=0 ∧ z=1 ∧ w=17 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 3 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 8 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 5 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 18 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 3, ∀ b : Fin 8, ∀ c : Fin 5, ∀ d : Fin 18,
        5*60=5*(2*a.val^4+1*b.val^2)+1*c.val^4+d.val^2 →
        a.val=1 ∧ b.val=0 ∧ c.val=1 ∧ d.val=17 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

end QuarticSeeds
