import Family

namespace QuarticSeeds

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def isRep (n x y z w : ℕ) : Prop := 5*n=5*(1*x^4+2*y^2)+4*z^4+w^2

theorem unique11 : ∀ x y z w : ℕ, isRep 11 x y z w ↔ x=1 ∧ y=1 ∧ z=1 ∧ w=6 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 2 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 3 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 2 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 8 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 2, ∀ d : Fin 8,
        5*11=5*(1*a.val^4+2*b.val^2)+4*c.val^4+d.val^2 →
        a.val=1 ∧ b.val=1 ∧ c.val=1 ∧ d.val=6 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique12 : ∀ x y z w : ℕ, isRep 12 x y z w ↔ x=0 ∧ y=2 ∧ z=1 ∧ w=4 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 2 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 3 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 2 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 8 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 2, ∀ d : Fin 8,
        5*12=5*(1*a.val^4+2*b.val^2)+4*c.val^4+d.val^2 →
        a.val=0 ∧ b.val=2 ∧ c.val=1 ∧ d.val=4 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique15 : ∀ x y z w : ℕ, isRep 15 x y z w ↔ x=0 ∧ y=1 ∧ z=2 ∧ w=1 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 2 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 3 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 3 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 9 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 3, ∀ d : Fin 9,
        5*15=5*(1*a.val^4+2*b.val^2)+4*c.val^4+d.val^2 →
        a.val=0 ∧ b.val=1 ∧ c.val=2 ∧ d.val=1 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique30 : ∀ x y z w : ℕ, isRep 30 x y z w ↔ x=1 ∧ y=0 ∧ z=2 ∧ w=9 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 3 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 4 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 3 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 13 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 3, ∀ b : Fin 4, ∀ c : Fin 3, ∀ d : Fin 13,
        5*30=5*(1*a.val^4+2*b.val^2)+4*c.val^4+d.val^2 →
        a.val=1 ∧ b.val=0 ∧ c.val=2 ∧ d.val=9 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique57 : ∀ x y z w : ℕ, isRep 57 x y z w ↔ x=0 ∧ y=4 ∧ z=1 ∧ w=11 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 3 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 6 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 3 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 17 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 3, ∀ b : Fin 6, ∀ c : Fin 3, ∀ d : Fin 17,
        5*57=5*(1*a.val^4+2*b.val^2)+4*c.val^4+d.val^2 →
        a.val=0 ∧ b.val=4 ∧ c.val=1 ∧ d.val=11 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique62 : ∀ x y z w : ℕ, isRep 62 x y z w ↔ x=1 ∧ y=4 ∧ z=2 ∧ w=9 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 3 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 6 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 3 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 18 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 3, ∀ b : Fin 6, ∀ c : Fin 3, ∀ d : Fin 18,
        5*62=5*(1*a.val^4+2*b.val^2)+4*c.val^4+d.val^2 →
        a.val=1 ∧ b.val=4 ∧ c.val=2 ∧ d.val=9 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique270 : ∀ x y z w : ℕ, isRep 270 x y z w ↔ x=3 ∧ y=2 ∧ z=2 ∧ w=29 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 5 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 12 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 5 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 37 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 5, ∀ b : Fin 12, ∀ c : Fin 5, ∀ d : Fin 37,
        5*270=5*(1*a.val^4+2*b.val^2)+4*c.val^4+d.val^2 →
        a.val=3 ∧ b.val=2 ∧ c.val=2 ∧ d.val=29 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

end QuarticSeeds
