import Family

namespace QuarticSeeds

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def isRep (n x y z w : ℕ) : Prop := 5*n=5*(6*x^4+1*y^2)+6*z^4+w^2

theorem unique1 : ∀ x y z w : ℕ, isRep 1 x y z w ↔ x=0 ∧ y=1 ∧ z=0 ∧ w=0 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 1 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 2 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 1 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 3 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 1, ∀ b : Fin 2, ∀ c : Fin 1, ∀ d : Fin 3,
        5*1=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=0 ∧ b.val=1 ∧ c.val=0 ∧ d.val=0 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique2 : ∀ x y z w : ℕ, isRep 2 x y z w ↔ x=0 ∧ y=0 ∧ z=1 ∧ w=2 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 1 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 2 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 2 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 4 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 1, ∀ b : Fin 2, ∀ c : Fin 2, ∀ d : Fin 4,
        5*2=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=0 ∧ b.val=0 ∧ c.val=1 ∧ d.val=2 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique5 : ∀ x y z w : ℕ, isRep 5 x y z w ↔ x=0 ∧ y=0 ∧ z=0 ∧ w=5 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 1 := by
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
    have hw : w < 6 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 1, ∀ b : Fin 3, ∀ c : Fin 2, ∀ d : Fin 6,
        5*5=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=0 ∧ b.val=0 ∧ c.val=0 ∧ d.val=5 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique8 : ∀ x y z w : ℕ, isRep 8 x y z w ↔ x=1 ∧ y=0 ∧ z=1 ∧ w=2 := by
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
    have hw : w < 7 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 2, ∀ d : Fin 7,
        5*8=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=1 ∧ b.val=0 ∧ c.val=1 ∧ d.val=2 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique13 : ∀ x y z w : ℕ, isRep 13 x y z w ↔ x=1 ∧ y=2 ∧ z=1 ∧ w=3 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 2 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 4 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 2 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 9 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 2, ∀ b : Fin 4, ∀ c : Fin 2, ∀ d : Fin 9,
        5*13=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=1 ∧ b.val=2 ∧ c.val=1 ∧ d.val=3 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique19 : ∀ x y z w : ℕ, isRep 19 x y z w ↔ x=0 ∧ y=4 ∧ z=1 ∧ w=3 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 2 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 5 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 2 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 10 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 2, ∀ b : Fin 5, ∀ c : Fin 2, ∀ d : Fin 10,
        5*19=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=0 ∧ b.val=4 ∧ c.val=1 ∧ d.val=3 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique23 : ∀ x y z w : ℕ, isRep 23 x y z w ↔ x=0 ∧ y=3 ∧ z=1 ∧ w=8 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 2 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 5 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 3 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 11 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 2, ∀ b : Fin 5, ∀ c : Fin 3, ∀ d : Fin 11,
        5*23=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=8 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique40 : ∀ x y z w : ℕ, isRep 40 x y z w ↔ x=1 ∧ y=2 ∧ z=1 ∧ w=12 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 2 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 7 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 3 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 15 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 2, ∀ b : Fin 7, ∀ c : Fin 3, ∀ d : Fin 15,
        5*40=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=1 ∧ b.val=2 ∧ c.val=1 ∧ d.val=12 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique43 : ∀ x y z w : ℕ, isRep 43 x y z w ↔ x=1 ∧ y=4 ∧ z=2 ∧ w=3 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 2 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 7 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 3 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 15 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 2, ∀ b : Fin 7, ∀ c : Fin 3, ∀ d : Fin 15,
        5*43=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=1 ∧ b.val=4 ∧ c.val=2 ∧ d.val=3 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique82 : ∀ x y z w : ℕ, isRep 82 x y z w ↔ x=0 ∧ y=4 ∧ z=1 ∧ w=18 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 2 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 10 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 3 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 21 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 2, ∀ b : Fin 10, ∀ c : Fin 3, ∀ d : Fin 21,
        5*82=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=0 ∧ b.val=4 ∧ c.val=1 ∧ d.val=18 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique139 : ∀ x y z w : ℕ, isRep 139 x y z w ↔ x=1 ∧ y=7 ∧ z=2 ∧ w=18 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 3 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 12 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 4 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 27 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 3, ∀ b : Fin 12, ∀ c : Fin 4, ∀ d : Fin 27,
        5*139=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=1 ∧ b.val=7 ∧ c.val=2 ∧ d.val=18 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique278 : ∀ x y z w : ℕ, isRep 278 x y z w ↔ x=0 ∧ y=15 ∧ z=2 ∧ w=13 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 3 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 17 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 4 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 38 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 3, ∀ b : Fin 17, ∀ c : Fin 4, ∀ d : Fin 38,
        5*278=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=0 ∧ b.val=15 ∧ c.val=2 ∧ d.val=13 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique392 : ∀ x y z w : ℕ, isRep 392 x y z w ↔ x=1 ∧ y=0 ∧ z=3 ∧ w=38 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 3 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 20 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 5 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 45 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 3, ∀ b : Fin 20, ∀ c : Fin 5, ∀ d : Fin 45,
        5*392=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=1 ∧ b.val=0 ∧ c.val=3 ∧ d.val=38 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique1358 : ∀ x y z w : ℕ, isRep 1358 x y z w ↔ x=0 ∧ y=21 ∧ z=2 ∧ w=67 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 4 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 37 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 6 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 83 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 4, ∀ b : Fin 37, ∀ c : Fin 6, ∀ d : Fin 83,
        5*1358=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=0 ∧ b.val=21 ∧ c.val=2 ∧ d.val=67 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

theorem unique2120 : ∀ x y z w : ℕ, isRep 2120 x y z w ↔ x=1 ∧ y=18 ∧ z=3 ∧ w=92 := by
  intro x y z w
  constructor
  · intro h
    unfold isRep at h
    have hx : x < 5 := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 4
      omega
    have hy : y < 47 := by
      by_contra! hy
      have := Nat.pow_le_pow_left hy 2
      omega
    have hz : z < 7 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz 4
      omega
    have hw : w < 103 := by
      by_contra! hw
      have := Nat.pow_le_pow_left hw 2
      omega
    have test : ∀ a : Fin 5, ∀ b : Fin 47, ∀ c : Fin 7, ∀ d : Fin 103,
        5*2120=5*(6*a.val^4+1*b.val^2)+6*c.val^4+d.val^2 →
        a.val=1 ∧ b.val=18 ∧ c.val=3 ∧ d.val=92 := by decide +kernel
    exact test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [isRep]

end QuarticSeeds
