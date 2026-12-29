import CabiProof.Alignment

namespace CabiProof

inductive Target where
  | macOsArm64
  | macOsX64
  | linuxX64
  | linuxAarch64
  | windowsX64
  deriving Repr, DecidableEq

inductive PrimTy where
  | i8 | u8 | i16 | u16 | i32 | u32 | i64 | u64 | cLong | cULong | f32 | f64 | cBool | ptr
  deriving Repr, DecidableEq

def cLongSize : Target → Int
  | .windowsX64 => 4
  | _ => 8

def primSizeAlign (t : Target) : PrimTy → Int × Int
  | .i8 | .u8 | .cBool => (1, 1)
  | .i16 | .u16 => (2, 2)
  | .i32 | .u32 | .f32 => (4, 4)
  | .i64 | .u64 | .f64 | .ptr => (8, 8)
  | .cLong | .cULong => (cLongSize t, cLongSize t)

structure FieldSpec where
  name : String
  size : Int
  align : Int
  deriving Repr, DecidableEq

structure PlacedField where
  name : String
  offset : Int
  size : Int
  align : Int
  deriving Repr, DecidableEq

def placeFields (cur maxAlign : Int) : List FieldSpec → Except CabiErr (Int × Int × List PlacedField)
  | [] => .ok (cur, maxAlign, [])
  | f :: rest => do
    let off ← alignUp cur f.align
    let (endCur, endAlign, placed) ← placeFields (off + f.size) (max maxAlign f.align) rest
    return (endCur, endAlign, ⟨f.name, off, f.size, f.align⟩ :: placed)

def layoutStruct (fields : List FieldSpec) : Except CabiErr (Int × Int × List PlacedField) :=
  match fields with
  | [] => .error .emptyAggregate
  | _ => do
    let (rawEnd, maxAlign, placed) ← placeFields 0 1 fields
    let total ← alignUp rawEnd maxAlign
    return (total, maxAlign, placed)

def pairwiseNonOverlap : List PlacedField → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.offset + a.size ≤ b.offset ∧ pairwiseNonOverlap (b :: rest)

def fieldsAligned : List PlacedField → Prop
  | [] => True
  | f :: rest => f.offset % f.align = 0 ∧ fieldsAligned rest

theorem placeFields_bounds (cur maxAlign rawEnd endAlign : Int)
    (fields : List FieldSpec) (placed : List PlacedField)
    (hcur : 0 ≤ cur)
    (hpos : ∀ f ∈ fields, 0 ≤ f.size ∧ 0 < f.align)
    (hrun : placeFields cur maxAlign fields = .ok (rawEnd, endAlign, placed)) :
    cur ≤ rawEnd ∧ maxAlign ≤ endAlign ∧ fieldsAligned placed ∧
    (∀ f ∈ placed, cur ≤ f.offset ∧ f.offset + f.size ≤ rawEnd) := by
  induction fields generalizing cur maxAlign placed with
  | nil =>
    simp [placeFields] at hrun
    obtain ⟨rfl, rfl, rfl⟩ := hrun
    exact ⟨by omega, by omega, trivial, by simp⟩
  | cons f rest ih =>
    unfold placeFields at hrun
    cases halign : alignUp cur f.align with
    | error e => simp [halign, Bind.bind, Except.bind] at hrun
    | ok off =>
      simp [halign, Bind.bind, Except.bind] at hrun
      cases hrest : placeFields (off + f.size) (max maxAlign f.align) rest with
      | error e => simp [hrest] at hrun
      | ok res =>
        rcases res with ⟨eCur, eAlign, tail⟩
        simp [hrest] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        have hf := hpos f (by simp)
        have hspec := alignUp_spec cur f.align off halign
        have hih := ih (off + f.size) (max maxAlign f.align) tail (by omega)
          (fun g hg => hpos g (by simp [hg])) hrest
        refine ⟨by omega, by omega, ⟨hspec.2.2.2.2.1, hih.2.2.1⟩, ?_⟩
        intro g hg
        simp at hg
        rcases hg with rfl | hg
        · dsimp; exact ⟨by omega, by omega⟩
        · have hg' := hih.2.2.2 g hg
          exact ⟨by omega, hg'.2⟩

theorem placeFields_nonOverlap (cur maxAlign rawEnd endAlign : Int)
    (fields : List FieldSpec) (placed : List PlacedField)
    (hcur : 0 ≤ cur)
    (hpos : ∀ f ∈ fields, 0 ≤ f.size ∧ 0 < f.align)
    (hrun : placeFields cur maxAlign fields = .ok (rawEnd, endAlign, placed)) :
    pairwiseNonOverlap placed := by
  induction fields generalizing cur maxAlign placed with
  | nil => simp [placeFields] at hrun; obtain ⟨_, _, rfl⟩ := hrun; trivial
  | cons f rest ih =>
    unfold placeFields at hrun
    cases halign : alignUp cur f.align with
    | error e => simp [halign, Bind.bind, Except.bind] at hrun
    | ok off =>
      simp [halign, Bind.bind, Except.bind] at hrun
      cases hrest : placeFields (off + f.size) (max maxAlign f.align) rest with
      | error e => simp [hrest] at hrun
      | ok res =>
        rcases res with ⟨eCur, eAlign, tail⟩
        simp [hrest] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        have hf := hpos f (by simp)
        have hspec := alignUp_spec cur f.align off halign
        have hb := placeFields_bounds (off + f.size) (max maxAlign f.align) rawEnd endAlign rest tail
          (by omega) (fun g hg => hpos g (by simp [hg])) hrest
        have ht := ih (off + f.size) (max maxAlign f.align) tail (by omega)
          (fun g hg => hpos g (by simp [hg])) hrest
        cases tail with
        | nil => trivial
        | cons b bs =>
          have hb_ge := (hb.2.2.2 b (by simp)).1
          exact ⟨hb_ge, ht⟩

theorem layoutStruct_sound (fields : List FieldSpec) (total maxAlign : Int)
    (placed : List PlacedField)
    (hpos : ∀ f ∈ fields, 0 ≤ f.size ∧ 0 < f.align)
    (hrun : layoutStruct fields = .ok (total, maxAlign, placed)) :
    total % maxAlign = 0 ∧ 0 ≤ total ∧ fieldsAligned placed ∧ pairwiseNonOverlap placed := by
  cases fields with
  | nil => simp [layoutStruct] at hrun
  | cons f rest =>
    unfold layoutStruct at hrun
    cases hp : placeFields 0 1 (f :: rest) with
    | error e => simp [hp, Bind.bind, Except.bind] at hrun
    | ok res =>
      rcases res with ⟨rawEnd, mAlign, p⟩
      simp [hp, Bind.bind, Except.bind] at hrun
      cases ha : alignUp rawEnd mAlign with
      | error e => simp [ha] at hrun
      | ok sz =>
        simp [ha] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        have hb := placeFields_bounds 0 1 rawEnd maxAlign (f :: rest) placed (by omega) hpos hp
        have hno := placeFields_nonOverlap 0 1 rawEnd maxAlign (f :: rest) placed (by omega) hpos hp
        have hs := alignUp_spec rawEnd maxAlign total ha
        exact ⟨hs.2.2.2.2.1, by omega, hb.2.2.1, hno⟩

def vkBufferCI : List FieldSpec := [
  ⟨"sType", 4, 4⟩, ⟨"pNext", 8, 8⟩, ⟨"flags", 4, 4⟩, ⟨"size", 8, 8⟩,
  ⟨"usage", 4, 4⟩, ⟨"sharingMode", 4, 4⟩, ⟨"queueFamilyIndexCount", 4, 4⟩,
  ⟨"pQueueFamilyIndices", 8, 8⟩
]

def vkShaderModuleCI : List FieldSpec := [
  ⟨"sType", 4, 4⟩, ⟨"pNext", 8, 8⟩, ⟨"flags", 4, 4⟩, ⟨"codeSize", 8, 8⟩, ⟨"pCode", 8, 8⟩
]

def vkWriteDescriptorSet : List FieldSpec := [
  ⟨"sType", 4, 4⟩, ⟨"pNext", 8, 8⟩, ⟨"dstSet", 8, 8⟩, ⟨"dstBinding", 4, 4⟩,
  ⟨"dstArrayElement", 4, 4⟩, ⟨"descriptorCount", 4, 4⟩, ⟨"descriptorType", 4, 4⟩,
  ⟨"pImageInfo", 8, 8⟩, ⟨"pBufferInfo", 8, 8⟩, ⟨"pTexelBufferView", 8, 8⟩
]

def vkComputePipelineCI : List FieldSpec := [
  ⟨"sType", 4, 4⟩, ⟨"pNext", 8, 8⟩, ⟨"flags", 4, 4⟩, ⟨"stage", 48, 8⟩,
  ⟨"layout", 8, 8⟩, ⟨"basePipelineHandle", 8, 8⟩, ⟨"basePipelineIndex", 4, 4⟩
]

theorem graphics_structs_exact :
    layoutStruct vkBufferCI = .ok (56, 8, [
      ⟨"sType", 0, 4, 4⟩, ⟨"pNext", 8, 8, 8⟩, ⟨"flags", 16, 4, 4⟩, ⟨"size", 24, 8, 8⟩,
      ⟨"usage", 32, 4, 4⟩, ⟨"sharingMode", 36, 4, 4⟩, ⟨"queueFamilyIndexCount", 40, 4, 4⟩,
      ⟨"pQueueFamilyIndices", 48, 8, 8⟩
    ]) ∧
    layoutStruct vkShaderModuleCI = .ok (40, 8, [
      ⟨"sType", 0, 4, 4⟩, ⟨"pNext", 8, 8, 8⟩, ⟨"flags", 16, 4, 4⟩,
      ⟨"codeSize", 24, 8, 8⟩, ⟨"pCode", 32, 8, 8⟩
    ]) ∧
    layoutStruct vkWriteDescriptorSet = .ok (64, 8, [
      ⟨"sType", 0, 4, 4⟩, ⟨"pNext", 8, 8, 8⟩, ⟨"dstSet", 16, 8, 8⟩, ⟨"dstBinding", 24, 4, 4⟩,
      ⟨"dstArrayElement", 28, 4, 4⟩, ⟨"descriptorCount", 32, 4, 4⟩, ⟨"descriptorType", 36, 4, 4⟩,
      ⟨"pImageInfo", 40, 8, 8⟩, ⟨"pBufferInfo", 48, 8, 8⟩, ⟨"pTexelBufferView", 56, 8, 8⟩
    ]) ∧
    (layoutStruct vkComputePipelineCI).map (·.1) = .ok 96 ∧
    (layoutStruct [⟨"w", 8, 8⟩, ⟨"h", 8, 8⟩, ⟨"d", 8, 8⟩]).map (·.1) = .ok 24 ∧
    (layoutStruct [⟨"x", 4, 4⟩, ⟨"y", 4, 4⟩, ⟨"z", 4, 4⟩]).map (·.1) = .ok 12 ∧
    (layoutStruct [⟨"x", 4, 4⟩, ⟨"y", 4, 4⟩, ⟨"z", 4, 4⟩, ⟨"w", 4, 4⟩]).map (·.1) = .ok 16 := by
  simp [layoutStruct, placeFields, vkBufferCI, vkShaderModuleCI, vkWriteDescriptorSet,
    vkComputePipelineCI, alignUp, isPowerOfTwo, maxInt, Bind.bind, Except.bind, Pure.pure,
    Except.pure]
  repeat' constructor
  all_goals decide

theorem lp64_vs_llp64_clong :
    cLongSize .windowsX64 = 4 ∧ cLongSize .linuxX64 = 8 ∧ cLongSize .macOsArm64 = 8 := by
  decide

theorem win64_pow2_struct_rule :
    win64ByVal 1 = true ∧ win64ByVal 2 = true ∧ win64ByVal 4 = true ∧ win64ByVal 8 = true ∧
    win64ByVal 3 = false ∧ win64ByVal 12 = false ∧ win64ByVal 16 = false ∧ win64ByVal 24 = false := by
  decide

end CabiProof
