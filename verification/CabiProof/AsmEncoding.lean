import CabiProof.Extracted

namespace CabiProof

theorem a64_sp_and_xzr_disjoint (rd : Int) (hlo : 0 ≤ rd) (hhi : rd ≤ 30) :
    a64MoveSpOrXzr true rd ≠ a64MoveSpOrXzr false rd := by
  have : ∀ n : Fin 31, a64MoveSpOrXzr true (Int.ofNat n.val) ≠ a64MoveSpOrXzr false (Int.ofNat n.val) := by
    decide
  have hrd : rd = Int.ofNat rd.toNat := (Int.toNat_of_nonneg hlo).symm
  have hlt : rd.toNat < 31 := by omega
  rw [hrd]
  exact this ⟨rd.toNat, hlt⟩

def encodeAdrpDelta (d : Int) : Option Int :=
  if d < -1048576 ∨ d ≥ 1048576 then none
  else
    let u := (d.bmod (2 ^ 21)).toNat
    let immlo := Nat.land u 3
    let immhi := Nat.land (u / 4) 0x7FFFF
    some (Int.ofNat (immlo + immhi * 4))

theorem adrp_signed21_roundtrip_examples :
    encodeAdrpDelta 0 = some 0 ∧
    encodeAdrpDelta 3 = some 3 ∧
    encodeAdrpDelta 1048575 = some 1048575 ∧
    encodeAdrpDelta 1048576 = none ∧
    encodeAdrpDelta (-1048577) = none := by
  decide

theorem a64_sub_sp_preserves_16b_align (sp bytes : Int)
    (hsp : sp % 16 = 0) (hb : bytes % 16 = 0) :
    (sp - bytes) % 16 = 0 ∧ (sp + bytes) % 16 = 0 := by
  omega

theorem ldr64_scaled_offset_roundtrip (off : Int)
    (halign : off % 8 = 0) :
    (off / 8) * 8 = off := by
  omega

theorem disp32_roundtrip (fromNextIp target : Int) :
    fromNextIp + (target - fromNextIp) = target := by
  omega

end CabiProof
