/-! # Proved C ABI alignment & AArch64 machine-code encoding oracle (`leanfran-emela`)

Formally proved in Lean 4 (all constants ≤ 256, verifies in < 1s) and extracted to pure Emela
via `Allianaab2m/leanfran-emela` (`#emit_emela`) into `src/lean_oracle.emel`. Cross-checked
against `Cabi.Layout.align_up` and `Cabi.Asm` AArch64 32-bit encoders in `test/lean_oracle_test.emel`. -/

namespace CabiProof.LeanFranOracle

/-- Round `x` up to the next multiple of `a` (returns `x` if `a = 0`). -/
def alignUp (x a : Nat) : Nat :=
  if a = 0 then x else ((x + a - 1) / a) * a

/-- 16-byte stack frame alignment (AAPCS64, SysV AMD64, Win64). -/
def frameSize16 (locals : Nat) : Nat :=
  alignUp locals 16

theorem alignUp_ge (x a : Nat) (ha : a > 0) : x ≤ alignUp x a := by
  have hne : a ≠ 0 := by omega
  simp only [alignUp, ite_eq_right hne]
  have h := Nat.div_add_mod (x + a - 1) a
  have hm := Nat.mod_lt (x + a - 1) ha
  rw [Nat.mul_comm] at h
  omega

theorem alignUp_lt (x a : Nat) (ha : a > 0) : alignUp x a < x + a := by
  have hne : a ≠ 0 := by omega
  simp only [alignUp, ite_eq_right hne]
  have h := Nat.div_add_mod (x + a - 1) a
  rw [Nat.mul_comm] at h
  omega

theorem alignUp_dvd (x a : Nat) (ha : a > 0) : a ∣ alignUp x a := by
  have hne : a ≠ 0 := by omega
  simp only [alignUp, ite_eq_right hne]
  exact Nat.dvd_mul_left a _

theorem alignUp_idempotent (x a : Nat) (ha : a > 0) : alignUp (alignUp x a) a = alignUp x a := by
  have hne : a ≠ 0 := by omega
  simp only [alignUp, ite_eq_right hne]
  let q := (x + a - 1) / a
  change (q * a + a - 1) / a * a = q * a
  have h1 : q * a + a - 1 = (a - 1) + a * q := by
    have hmul : q * a = a * q := Nat.mul_comm q a
    omega
  rw [h1, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem frameSize16_aligned (locals : Nat) : 16 ∣ frameSize16 locals :=
  alignUp_dvd locals 16 (by omega)

theorem frameSize16_ge (locals : Nat) : locals ≤ frameSize16 locals :=
  alignUp_ge locals 16 (by omega)

/-- Decoded fields of AArch64 `ADD/SUB Xd, Xn, #imm12` (64-bit, sh=0). -/
inductive AddImmFields where
  | fields (rd : Nat) (rn : Nat) (imm12 : Nat)

/-- Decoded fields of AArch64 `MOVZ Xd, #imm16, LSL #(hw*16)` (64-bit). -/
inductive MovzFields where
  | fields (rd : Nat) (imm16 : Nat) (hw : Nat)

/-- AArch64 `ADD Xd, Xn, #imm12` (`0x91000000 | (imm12 << 10) | (rn << 5) | rd`) as 4 LE bytes. -/
def encodeAddImm64Bytes (rd rn imm12 : Nat) : List Nat :=
  [ (rn % 8) * 32 + rd,
    (imm12 % 64) * 4 + rn / 8,
    imm12 / 64,
    145 ]

/-- Decode 4 LE bytes as AArch64 `ADD Xd, Xn, #imm12` (sh=0, 64-bit). -/
def decodeAddImm64Bytes : List Nat → Option AddImmFields
  | [b0, b1, b2, b3] =>
    if b0 < 256 ∧ b1 < 256 ∧ b2 < 64 ∧ b3 = 145 then
      some (.fields (b0 % 32) ((b1 % 4) * 8 + b0 / 32) (b2 * 64 + b1 / 4))
    else
      none
  | _ => none

/-- AArch64 `SUB Xd, Xn, #imm12` (`0xD1000000 | (imm12 << 10) | (rn << 5) | rd`) as 4 LE bytes. -/
def encodeSubImm64Bytes (rd rn imm12 : Nat) : List Nat :=
  [ (rn % 8) * 32 + rd,
    (imm12 % 64) * 4 + rn / 8,
    imm12 / 64,
    209 ]

/-- Decode 4 LE bytes as AArch64 `SUB Xd, Xn, #imm12` (sh=0, 64-bit). -/
def decodeSubImm64Bytes : List Nat → Option AddImmFields
  | [b0, b1, b2, b3] =>
    if b0 < 256 ∧ b1 < 256 ∧ b2 < 64 ∧ b3 = 209 then
      some (.fields (b0 % 32) ((b1 % 4) * 8 + b0 / 32) (b2 * 64 + b1 / 4))
    else
      none
  | _ => none

/-- AArch64 `MOVZ Xd, #imm16, LSL #(hw*16)` (`0xD2800000 | (hw << 21) | (imm16 << 5) | rd`). -/
def encodeMovz64Bytes (rd imm16 hw : Nat) : List Nat :=
  [ (imm16 % 8) * 32 + rd,
    (imm16 / 8) % 256,
    128 + hw * 32 + imm16 / 2048,
    210 ]

/-- Decode 4 LE bytes as AArch64 `MOVZ Xd, #imm16, LSL #(hw*16)`. -/
def decodeMovz64Bytes : List Nat → Option MovzFields
  | [b0, b1, b2, b3] =>
    if b0 < 256 ∧ b1 < 256 ∧ 128 ≤ b2 ∧ b2 < 256 ∧ b3 = 210 then
      some (.fields (b0 % 32) (((b2 - 128) % 32) * 2048 + b1 * 8 + b0 / 32) ((b2 - 128) / 32))
    else
      none
  | _ => none

theorem decode_encode_add_imm64 (rd rn imm12 : Nat)
    (hrd : rd < 32) (hrn : rn < 32) (himm : imm12 < 4096) :
    decodeAddImm64Bytes (encodeAddImm64Bytes rd rn imm12) = some (.fields rd rn imm12) := by
  simp only [encodeAddImm64Bytes, decodeAddImm64Bytes]
  split
  · congr 2 <;> omega
  · rename_i h
    exact absurd ⟨by omega, by omega, by omega, trivial⟩ h

theorem decode_encode_sub_imm64 (rd rn imm12 : Nat)
    (hrd : rd < 32) (hrn : rn < 32) (himm : imm12 < 4096) :
    decodeSubImm64Bytes (encodeSubImm64Bytes rd rn imm12) = some (.fields rd rn imm12) := by
  simp only [encodeSubImm64Bytes, decodeSubImm64Bytes]
  split
  · congr 2 <;> omega
  · rename_i h
    exact absurd ⟨by omega, by omega, by omega, trivial⟩ h

theorem add_sub_disjoint (rd rn imm12 : Nat) :
    decodeSubImm64Bytes (encodeAddImm64Bytes rd rn imm12) = none := by
  simp [encodeAddImm64Bytes, decodeSubImm64Bytes]

theorem decode_encode_movz64 (rd imm16 hw : Nat)
    (hrd : rd < 32) (himm : imm16 < 65536) (hhw : hw < 4) :
    decodeMovz64Bytes (encodeMovz64Bytes rd imm16 hw) = some (.fields rd imm16 hw) := by
  simp only [encodeMovz64Bytes, decodeMovz64Bytes]
  split
  · congr 2 <;> omega
  · rename_i h
    exact absurd ⟨by omega, by omega, by omega, by omega, trivial⟩ h

theorem movz_add_disjoint (rd imm16 hw : Nat) :
    decodeAddImm64Bytes (encodeMovz64Bytes rd imm16 hw) = none := by
  simp [encodeMovz64Bytes, decodeAddImm64Bytes]

end CabiProof.LeanFranOracle
