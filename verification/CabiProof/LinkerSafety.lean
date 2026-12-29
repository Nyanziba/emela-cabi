import CabiProof.Extracted

namespace CabiProof

theorem chained_fixup_terminates_at_page_boundary (i total slots : Int)
    (hpage : (i + 1) % slots = 0) :
    chainedFixupNext i total slots = 0 := by
  unfold chainedFixupNext
  exact ite_eq_left (Or.inr hpage)

theorem chained_fixup_terminates_at_end (i total slots : Int)
    (hend : i + 1 ≥ total) :
    chainedFixupNext i total slots = 0 := by
  unfold chainedFixupNext
  exact ite_eq_left (Or.inl hend)

theorem chained_fixup_advances_within_page (i total slots : Int)
    (hlt : i + 1 < total) (hmid : (i + 1) % slots ≠ 0) :
    chainedFixupNext i total slots = 2 := by
  unfold chainedFixupNext
  exact ite_eq_right (fun h => by
    rcases h with h1 | h2
    · omega
    · exact hmid h2)

theorem segments_disjoint_symm (aOff aSize bOff bSize : Int) :
    segmentsDisjoint aOff aSize bOff bSize = segmentsDisjoint bOff bSize aOff aSize := by
  unfold segmentsDisjoint
  by_cases h1 : aOff + aSize ≤ bOff <;> by_cases h2 : bOff + bSize ≤ aOff <;> simp [h1, h2]

theorem macho_three_segments_disjoint (tSz dOff dSz lOff : Int)
    (h1 : tSz ≤ dOff) (h2 : dOff + dSz ≤ lOff) :
    segmentsDisjoint 0 tSz dOff dSz = true ∧
    segmentsDisjoint dOff dSz lOff 1 = true := by
  unfold segmentsDisjoint
  constructor <;> simp <;> omega

theorem elf64_load_congruence (base rxOff rwOff pAlign : Int)
    (hbase : base % pAlign = 0)
    (hrx : rxOff % pAlign = 0) (hrw : rwOff % pAlign = 0) :
    rxOff % pAlign = (base + rxOff) % pAlign ∧
    rwOff % pAlign = (base + rwOff) % pAlign := by
  constructor
  · rw [Int.add_emod, hbase, hrx, Int.zero_add, Int.zero_emod]
  · rw [Int.add_emod, hbase, hrw, Int.zero_add, Int.zero_emod]

theorem pe32_dd_in_bounds (rva sz sizeOfImage : Int)
    (h : rva + sz ≤ sizeOfImage) (hsz : 0 ≤ sz) :
    rva ≤ sizeOfImage ∧ rva + sz ≤ sizeOfImage := by
  omega

theorem ordinal_bounds_valid (ord count : Int) (h1 : 1 ≤ ord) (h2 : ord ≤ count) :
    0 < ord ∧ ord ≤ count := by
  omega

end CabiProof
