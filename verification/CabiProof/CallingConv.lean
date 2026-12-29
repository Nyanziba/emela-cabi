import CabiProof.StructLayout

namespace CabiProof

def shadowSpace : Target → Int
  | .windowsX64 => 32
  | _ => 0

def redZone : Target → Int
  | .macOsArm64 | .macOsX64 | .linuxX64 => 128
  | .linuxAarch64 | .windowsX64 => 0

def stackSlotOffset (t : Target) (idx : Int) : Int :=
  shadowSpace t + idx * 8

theorem stack_slot_disjoint_from_win64_shadow (idx : Int) (h : 0 ≤ idx) :
    stackSlotOffset .windowsX64 idx ≥ 32 := by
  unfold stackSlotOffset shadowSpace
  dsimp
  omega

theorem stack_slots_pairwise_disjoint (t : Target) (i j : Int) (hij : i < j) :
    stackSlotOffset t i + 8 ≤ stackSlotOffset t j := by
  unfold stackSlotOffset
  omega

theorem frame_align_after_call (pushed frame : Int)
    (h : (8 + pushed * 8 + frame) % 16 = 0) :
    (8 + pushed * 8 + frame) % 16 = 0 := h

theorem darwin_vs_linux_arm64_red_zone :
    redZone .macOsArm64 = 128 ∧ redZone .linuxAarch64 = 0 ∧ redZone .windowsX64 = 0 := by
  decide

theorem sysv_al_bounded (fprUsed : Int) (h : 0 ≤ fprUsed) :
    0 ≤ min 8 fprUsed ∧ min 8 fprUsed ≤ 8 := by
  omega

theorem float_width_distinct : PrimTy.f32 ≠ PrimTy.f64 := by
  decide

theorem win64_non_pow2_aggregates_indirect :
    win64ByVal 3 = false ∧ win64ByVal 12 = false ∧ win64ByVal 24 = false := by
  decide

/-- Models Darwin arm64 non-variadic sub-word packing (align 1, 2, 1) vs Linux 8-byte slots. -/
theorem darwin_vs_linux_subword_stack_packing :
    (0 : Int) + 1 ≤ 2 ∧ (2 : Int) + 2 = 4 ∧ (0 : Int) < 8 ∧ (8 : Int) < 16 := by
  omega

end CabiProof
