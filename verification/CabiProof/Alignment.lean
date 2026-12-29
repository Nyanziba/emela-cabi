import CabiProof.Extracted

namespace CabiProof

inductive CabiErr where
  | invalidAlign (a : Int)
  | negativeOffset (v : Int)
  | sizeOverflow (l r : Int)
  | emptyAggregate
  | zeroArrayLen (len : Int)
  deriving Repr, DecidableEq

/-- Overflow-safe `align_up` mirroring `src/layout.emel`. -/
def alignUp (n a : Int) : Except CabiErr Int :=
  if isPowerOfTwo a = false then .error (.invalidAlign a)
  else if n < 0 then .error (.negativeOffset n)
  else if n > maxInt - (a - 1) then .error (.sizeOverflow n a)
  else .ok (((n + (a - 1)) / a) * a)

theorem wrap_exact (x : Int) (lo : -2147483648 ≤ x) (hi : x ≤ maxInt) :
    wrap x = x := by
  unfold wrap
  unfold maxInt at hi
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem unsafe_align_wraps :
    wrap (((2147483640 + 15) / 16) * 16) = -2147483648 ∧
    alignUp 2147483640 16 = .error (.sizeOverflow 2147483640 16) := by
  constructor
  · decide
  · unfold alignUp isPowerOfTwo maxInt
    simp

private theorem pow2_pos (a : Int) (h : isPowerOfTwo a = true) : 0 < a := by
  unfold isPowerOfTwo at h
  by_cases hle : a ≤ 0
  · rw [ite_eq_left hle] at h; cases h
  · omega

theorem alignUp_spec (n a res : Int) (h : alignUp n a = .ok res) :
    0 < a ∧ 0 ≤ n ∧ n ≤ res ∧ res ≤ maxInt ∧ res % a = 0 ∧ res - n < a := by
  unfold alignUp at h
  by_cases hpow : isPowerOfTwo a = false
  · rw [ite_eq_left hpow] at h; cases h
  · rw [ite_eq_right hpow] at h
    by_cases hn : n < 0
    · rw [ite_eq_left hn] at h; cases h
    · rw [ite_eq_right hn] at h
      by_cases hcap : n > maxInt - (a - 1)
      · rw [ite_eq_left hcap] at h; cases h
      · rw [ite_eq_right hcap] at h
        cases h
        have ha : 0 < a := pow2_pos a (by cases hp : isPowerOfTwo a <;> simp_all)
        have hdiv : ((n + (a - 1)) / a) * a % a = 0 := Int.mul_emod_left _ _
        have hmod_nn : 0 ≤ (n + (a - 1)) % a := Int.emod_nonneg _ (by omega)
        have hmod_lt : (n + (a - 1)) % a < a := Int.emod_lt_of_pos _ ha
        have heq : a * ((n + (a - 1)) / a) + (n + (a - 1)) % a = n + (a - 1) :=
          Int.mul_ediv_add_emod (n + (a - 1)) a
        have hcomm : ((n + (a - 1)) / a) * a = a * ((n + (a - 1)) / a) := Int.mul_comm _ _
        exact ⟨ha, by omega, by omega, by omega, hdiv, by omega⟩

theorem alignUp_idempotent (n a res : Int)
    (h : alignUp n a = .ok res)
    (hres_cap : res ≤ maxInt - (a - 1)) :
    alignUp res a = .ok res := by
  obtain ⟨ha, _, _, _, hmod, _⟩ := alignUp_spec n a res h
  have hpow : ¬ (isPowerOfTwo a = false) := by
    unfold alignUp at h
    by_cases hp : isPowerOfTwo a = false
    · rw [ite_eq_left hp] at h; cases h
    · exact hp
  have hmod' : (res + (a - 1)) % a = a - 1 := by
    rw [Int.add_emod, hmod, Int.zero_add,
      Int.emod_eq_of_lt (by omega : 0 ≤ a - 1) (by omega : a - 1 < a),
      Int.emod_eq_of_lt (by omega : 0 ≤ a - 1) (by omega : a - 1 < a)]
  have heq : a * ((res + (a - 1)) / a) + (res + (a - 1)) % a = res + (a - 1) :=
    Int.mul_ediv_add_emod (res + (a - 1)) a
  have hcomm : ((res + (a - 1)) / a) * a = a * ((res + (a - 1)) / a) := Int.mul_comm _ _
  have hres_eq : ((res + (a - 1)) / a) * a = res := by omega
  unfold alignUp
  rw [ite_eq_right hpow, ite_eq_right (by omega : ¬ res < 0),
    ite_eq_right (by omega : ¬ res > maxInt - (a - 1))]
  exact congrArg Except.ok hres_eq

theorem alignUp_checked_add_safe (n a : Int) (ha : isPowerOfTwo a = true)
    (hn : 0 ≤ n) (hcap : n ≤ maxInt - (a - 1)) :
    wrap (n + (a - 1)) = n + (a - 1) := by
  have hpos : 0 < a := pow2_pos a ha
  exact wrap_exact (n + (a - 1)) (by omega) (by omega)

end CabiProof
