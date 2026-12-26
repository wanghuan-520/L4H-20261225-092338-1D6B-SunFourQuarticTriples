import Seeds4

namespace Quartic

theorem scale_unique {n a b c d : ℕ}
    (hseed : ∀ x y z w, Rep n x y z w ↔ x = a ∧ y = b ∧ z = c ∧ w = d)
    (k x y z w : ℕ) :
    Rep (16^k * n) x y z w ↔
      x = 2^k * a ∧ y = 4^k * b ∧ z = 2^k * c ∧ w = 4^k * d := by
  induction k generalizing x y z w with
  | zero =>
    simpa only [pow_zero, one_mul] using hseed x y z w
  | succ k ih =>
    simp only [pow_succ', mul_assoc]
    constructor
    · intro h
      obtain ⟨a', b', c', d', h', rfl, rfl, rfl, rfl⟩ := descend h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := (ih a' b' c' d').mp h'
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      have h := (ih (2^k*a) (4^k*b) (2^k*c) (4^k*d)).mpr ⟨rfl, rfl, rfl, rfl⟩
      unfold Rep at h ⊢
      linear_combination 16*h

def singletonSeeds : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 0, 1, 0, 0), (2, 0, 0, 1, 2), (5, 0, 0, 0, 5),
   (8, 1, 0, 1, 2), (13, 1, 2, 1, 3), (19, 0, 4, 1, 3),
   (23, 0, 3, 1, 8), (40, 1, 2, 1, 12), (43, 1, 4, 2, 3),
   (82, 0, 4, 1, 18), (139, 1, 7, 2, 18), (278, 0, 15, 2, 13),
   (392, 1, 0, 3, 38), (1358, 0, 21, 2, 67), (2120, 1, 18, 3, 92)]

theorem singleton_families {n a b c d : ℕ}
    (seed_mem : (n, a, b, c, d) ∈ singletonSeeds) (k x y z w : ℕ) :
    Rep (16^k * n) x y z w ↔
      x = 2^k * a ∧ y = 4^k * b ∧ z = 2^k * c ∧ w = 4^k * d := by
  apply scale_unique
  simp only [singletonSeeds, List.mem_cons, List.not_mem_nil, or_false] at seed_mem
  rcases seed_mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals
    injection h with hn hh
    injection hh with ha hh
    injection hh with hb hh
    injection hh with hc hd
    subst n a b c d
    first
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique1
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique2
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique5
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique8
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique13
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique19
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique23
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique40
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique43
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique82
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique139
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique278
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique392
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique1358
    | simpa only [Rep, QuarticSeeds.isRep, one_mul] using QuarticSeeds.unique2120

end Quartic

#print axioms Quartic.singleton_families
