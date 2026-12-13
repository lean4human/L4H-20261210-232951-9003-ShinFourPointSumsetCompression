import ShinCompression.Row39

namespace ShinCompression

private theorem checkedRows (a : Fin 39)
    (block : Fin ((79 - 2 * (a.val + 1) + 7) / 8)) :
    checkBlock (a.val + 1) block.val = true := by
  fin_cases a
  · exact checkRow01 block
  · exact checkRow02 block
  · exact checkRow03 block
  · exact checkRow04 block
  · exact checkRow05 block
  · exact checkRow06 block
  · exact checkRow07 block
  · exact checkRow08 block
  · exact checkRow09 block
  · exact checkRow10 block
  · exact checkRow11 block
  · exact checkRow12 block
  · exact checkRow13 block
  · exact checkRow14 block
  · exact checkRow15 block
  · exact checkRow16 block
  · exact checkRow17 block
  · exact checkRow18 block
  · exact checkRow19 block
  · exact checkRow20 block
  · exact checkRow21 block
  · exact checkRow22 block
  · exact checkRow23 block
  · exact checkRow24 block
  · exact checkRow25 block
  · exact checkRow26 block
  · exact checkRow27 block
  · exact checkRow28 block
  · exact checkRow29 block
  · exact checkRow30 block
  · exact checkRow31 block
  · exact checkRow32 block
  · exact checkRow33 block
  · exact checkRow34 block
  · exact checkRow35 block
  · exact checkRow36 block
  · exact checkRow37 block
  · exact checkRow38 block
  · exact checkRow39 block

theorem checkedCount (a b c : ℕ) (ha : 0 < a) (hab : a < b)
    (habc : a + b ≤ c) (hc : c ≤ 79) : sumCount a b c ≠ 347 := by
  let gap := b - (a + 1)
  have hgap : gap < 79 - 2 * a := by dsimp [gap]; omega
  have ha39 : a - 1 < 39 := by omega
  have ha' : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hblock : gap / 8 < (79 - 2 * (a - 1 + 1) + 7) / 8 := by omega
  have hrow := checkedRows ⟨a - 1, ha39⟩ ⟨gap / 8, hblock⟩
  change checkBlock (a - 1 + 1) (gap / 8) = true at hrow
  rw [ha'] at hrow
  have hi : gap % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb : a + 1 + (8 * (gap / 8) + gap % 8) = b := by
    dsimp [gap]
    omega
  have hpair := (List.all_eq_true.mp hrow) (gap % 8) (List.mem_range.mpr hi)
  simp only [hb] at hpair
  have hoffset : c - (a + b) < 80 - (a + b) := by omega
  have hc' : a + b + (c - (a + b)) = c := by omega
  have htriple := (List.all_eq_true.mp hpair) _ (List.mem_range.mpr hoffset)
  simpa only [hc', bne_iff_ne] using htriple

end ShinCompression
