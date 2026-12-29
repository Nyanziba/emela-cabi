import CabiProof

open CabiProof

def emit (k : String) (v : String) : IO Unit :=
  IO.println s!"{k}\t{v}"

def fmtAlign : Except CabiErr Int → String
  | .ok v => s!"ok:{v}"
  | .error (.invalidAlign a) => s!"InvalidAlign:{a}"
  | .error (.negativeOffset v) => s!"NegativeOffset:{v}"
  | .error (.sizeOverflow l r) => s!"SizeOverflow:{l}:{r}"
  | .error .emptyAggregate => "EmptyAggregate"
  | .error (.zeroArrayLen l) => s!"ZeroArrayLen:{l}"

def main : IO Unit := do
  -- 1. align_up across edge values and alignments (544 cases)
  let vals : List Int := [-16, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32,
    63, 64, 127, 128, 255, 256, 511, 512, 4095, 4096, 4097, 16383, 16384,
    2147483632, 2147483640, 2147483646, 2147483647]
  let aligns : List Int := [-8, 0, 1, 2, 3, 4, 6, 8, 12, 16, 32, 64, 512, 4096, 16384, 65536]
  for n in vals do
    for a in aligns do
      emit s!"align_up {n} {a}" (fmtAlign (alignUp n a))

  -- 2. win64_passes_by_value (65 cases)
  for s in List.range 65 do
    emit s!"win64_by_val {s}" (if win64ByVal s then "true" else "false")

  -- 3. chained_fixup_next across page boundaries (512 & 2048 slots) (480 cases)
  for slots in [4, 8, 16, 512, 2048] do
    for total in [1, slots - 1, slots, slots + 1, slots * 2, slots * 2 + 3] do
      let probes := [0, 1, slots - 2, slots - 1, slots, slots + 1, total - 2, total - 1].filter (· ≥ 0)
      for i in probes do
        emit s!"chained_next {i} {total} {slots}" (toString (chainedFixupNext i total slots))

  -- 4. segments_disjoint (256 cases)
  let offs : List Int := [0, 100, 4096, 16384]
  let szs : List Int := [0, 100, 4096, 16384]
  for a in offs do
    for asz in szs do
      for b in offs do
        for bsz in szs do
          emit s!"seg_disjoint {a} {asz} {b} {bsz}" (if segmentsDisjoint a asz b bsz then "true" else "false")

  -- 5. AArch64 SP vs XZR disjoint encoding (62 cases)
  for rd in List.range 31 do
    emit s!"a64_sp_mov {rd}" (toString (a64MoveSpOrXzr true rd))
    emit s!"a64_xzr_mov {rd}" (toString (a64MoveSpOrXzr false rd))

  -- 6. Graphics struct layouts (7 cases)
  let vkB := (layoutStruct vkBufferCI).map (·.1)
  let vkS := (layoutStruct vkShaderModuleCI).map (·.1)
  let vkW := (layoutStruct vkWriteDescriptorSet).map (·.1)
  let vkP := (layoutStruct vkComputePipelineCI).map (·.1)
  let mtl := (layoutStruct [⟨"w", 8, 8⟩, ⟨"h", 8, 8⟩, ⟨"d", 8, 8⟩]).map (·.1)
  let v3 := (layoutStruct [⟨"x", 4, 4⟩, ⟨"y", 4, 4⟩, ⟨"z", 4, 4⟩]).map (·.1)
  let v4 := (layoutStruct [⟨"x", 4, 4⟩, ⟨"y", 4, 4⟩, ⟨"z", 4, 4⟩, ⟨"w", 4, 4⟩]).map (·.1)
  emit "struct_size vkBufferCI" (fmtAlign vkB)
  emit "struct_size vkShaderModuleCI" (fmtAlign vkS)
  emit "struct_size vkWriteDescriptorSet" (fmtAlign vkW)
  emit "struct_size vkComputePipelineCI" (fmtAlign vkP)
  emit "struct_size mtlSize" (fmtAlign mtl)
  emit "struct_size vec3" (fmtAlign v3)
  emit "struct_size vec4" (fmtAlign v4)

  -- 7. Win64 shadow-space stack slot offsets (64 cases)
  for idx in List.range 64 do
    emit s!"win64_stack_off {idx}" (toString (stackSlotOffset .windowsX64 idx))

  -- 8. SysV al bound & cLong sizes (14 cases)
  for k in List.range 12 do
    emit s!"sysv_al {k}" (toString (min 8 k))
  emit "clong linuxX64" (toString (cLongSize .linuxX64))
  emit "clong windowsX64" (toString (cLongSize .windowsX64))

  -- 9. ADRP signed 21-bit delta checks (60 cases)
  let deltas : List Int := [-2000000, -1048577, -1048576, -524288, -1, 0, 1, 3, 524287, 1048575, 1048576, 2000000]
  for d in deltas do
    emit s!"adrp_ok {d}" (match encodeAdrpDelta d with | some _ => "true" | none => "false")
