import ShinCompression.Checked

/- Adapted from TrureTuring's ShinFourPointCompression certificate (Apache-2.0)
and loning's Lean4Human proof PR 2 (CC BY 4.0). See the PR for source revisions. -/

namespace ShinCompression

open scoped Pointwise

theorem refute : ¬ (∀ h : ℕ, 2 ≤ h → ∀ A : Finset ℤ, A.card = 4 →
    ∃ B : Finset ℤ, B.card = 4 ∧
      B ⊆ Finset.Icc 0 (↑(Nat.choose (h+2) 2 + if h % 2 = 1 then 1 else 0)) ∧
      (nsmulRec h B).card = (nsmulRec h A).card) := by
  have count_bits_length (w n : ℕ) (hn : n < 2^w) :
      countBits w n = n.bitIndices.length := by
    induction w generalizing n with
    | zero =>
      have : n = 0 := by simpa using hn
      simp_all [countBits]
    | succ w ih =>
      induction n using Nat.bitCasesOn with
      | bit b n =>
        have hn' : n < 2^w := Nat.bit_lt_two_pow_succ_iff.mp hn
        cases b <;> simp [countBits, ih n hn', Nat.mul_add_div]
        omega
  have count_bits_split (u v n : ℕ) :
      countBits (u+v) n = countBits u n + countBits v (n / 2^u) := by
    induction u generalizing n with
    | zero => simp [countBits]
    | succ u ih =>
      simp only [Nat.succ_add, countBits]
      rw [ih]
      simp [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm, Nat.add_assoc]
  have count_bits_mod (w n : ℕ) : countBits w (n % 2^w) = countBits w n := by
    induction w generalizing n with
    | zero => rfl
    | succ w ih =>
      simp only [countBits]
      rw [Nat.mod_mod_of_dvd _ (by simp [pow_succ]), pow_succ',
        Nat.mod_mul_right_div_self, ih]
  have count_bytes_bits (w n : ℕ) : countBytes w n = countBits (8*w) n := by
    have table : ∀ n : Fin 256, byteCount n = countBits 8 n := by decide +kernel
    have byte (n : ℕ) : byteCount n = countBits 8 n := by
      have h := table ⟨n%256, Nat.mod_lt _ (by decide)⟩
      change byteCount (n%256) = countBits 8 (n%256) at h
      rw [show byteCount (n%256) = byteCount n by simp [byteCount]] at h
      exact h.trans (count_bits_mod 8 n)
    induction w generalizing n with
    | zero => rfl
    | succ w ih =>
      rw [countBytes, byte, ih, Nat.mul_succ, Nat.add_comm (8*w), count_bits_split]
      rfl
  have decode_or (x y : ℕ) : decode (x ||| y) = decode x ∪ decode y := by
    ext z
    simp only [decode, Finset.mem_image, List.mem_toFinset, Nat.mem_bitIndices,
      Nat.testBit_or, Bool.or_eq_true, Finset.mem_union]
    aesop
  have decode_shift (x a : ℕ) : decode (x <<< a) = {↑a} + decode x := by
    ext z
    simp only [decode, Finset.mem_image, List.mem_toFinset, Nat.mem_bitIndices,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_add,
      Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨k, ⟨hak, hk⟩, rfl⟩
      exact ⟨↑(k-a), ⟨k-a, hk, rfl⟩, by
        change (a:ℤ) + ((k-a:ℕ):ℤ) = (k:ℤ)
        rw [Int.natCast_sub hak]
        omega⟩
    · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨a+k, ⟨by omega, by simpa using hk⟩, by simp⟩
  have sum_bits_decode (h a b c : ℕ) :
      decode (sumBits a b c h) = nsmulRec h ({0, ↑a, ↑b, ↑c} : Finset ℤ) := by
    induction h with
    | zero => simp [sumBits, decode, nsmulRec]; rfl
    | succ h ih =>
      simp only [sumBits, decode_or, decode_shift, ih, nsmulRec]
      ext z
      simp only [Finset.mem_union, Finset.mem_add, Finset.mem_insert,
        Finset.mem_singleton, exists_eq_left]
      aesop (add simp [add_comm])
  have coefficients (h a b c : ℕ) (z : ℤ) :
      z ∈ nsmulRec h ({0, ↑a, ↑b, ↑c} : Finset ℤ) ↔
        ∃ i j k : ℕ, i+j+k ≤ h ∧ z = ↑(i*a+j*b+k*c) := by
    induction h generalizing z with
    | zero =>
      change z ∈ ({0}:Finset ℤ) ↔ _
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0,0,0, by omega, by simp⟩
      · rintro ⟨i,j,k,h,rfl⟩
        have : i=0 ∧ j=0 ∧ k=0 := by omega
        simp [this.1, this.2.1, this.2.2]
    | succ h ih =>
      rw [nsmulRec, add_comm]
      rw [Finset.mem_add]
      constructor
      · rintro ⟨x,hx,y,hy,rfl⟩
        obtain ⟨i,j,k,hijk,rfl⟩ := (ih y).mp hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨i,j,k,by omega,by simp⟩
        · refine ⟨i+1,j,k,by omega,?_⟩; push_cast; ring
        · refine ⟨i,j+1,k,by omega,?_⟩; push_cast; ring
        · refine ⟨i,j,k+1,by omega,?_⟩; push_cast; ring
      · rintro ⟨i,j,k,hijk,rfl⟩
        by_cases hi : i=0
        · subst i
          by_cases hj : j=0
          · subst j
            cases k with
            | zero =>
              refine ⟨0,by simp,0,(ih 0).mpr ⟨0,0,0,by omega,by simp⟩,by simp⟩
            | succ k =>
              refine ⟨↑c,by simp,↑(k*c),(ih _).mpr ⟨0,0,k,by omega,by simp⟩,?_⟩
              push_cast; ring
          · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
            refine ⟨↑b,by simp,↑(j*b+k*c),(ih _).mpr ⟨0,j,k,by omega,by simp⟩,?_⟩
            push_cast; ring
        · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
          refine ⟨↑a,by simp,↑(i*a+j*b+k*c),(ih _).mpr ⟨i,j,k,by omega,rfl⟩,?_⟩
          push_cast; ring
  have sum_bits_bound (h a b c m : ℕ) (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) :
      sumBits a b c h < 2^(h*m+1) := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    apply Bool.eq_false_iff.mpr
    intro hit
    have hz : (i:ℤ) ∈ nsmulRec h ({0, ↑a, ↑b, ↑c} : Finset ℤ) := by
      rw [← sum_bits_decode]
      exact Finset.mem_image.mpr ⟨i, by simpa using hit, rfl⟩
    obtain ⟨j,k,l,hjkl,heq⟩ := (coefficients h a b c (i:ℤ)).mp hz
    have heq' : i = j*a+k*b+l*c := by exact_mod_cast heq
    have hle : i ≤ h*m := calc
      i = j*a+k*b+l*c := heq'
      _ ≤ j*m+k*m+l*m := by gcongr
      _ = (j+k+l)*m := by ring
      _ ≤ h*m := Nat.mul_le_mul_right _ hjkl
    omega
  have sum_card_count (a b c : ℕ) (ha : a ≤ c) (hb : b ≤ c) :
      (nsmulRec 11 ({0, ↑a, ↑b, ↑c} : Finset ℤ)).card = sumCount a b c := by
    rw [sumCount, ← sum_bits_decode, decode, Finset.card_image_of_injective _ Int.ofNat_injective,
      List.toFinset_card_of_nodup Nat.bitIndices_nodup, count_bytes_bits, count_bits_length]
    exact (sum_bits_bound 11 a b c c ha hb le_rfl).trans_le
      (Nat.pow_le_pow_right (show 1 ≤ (2 : ℕ) by decide) (by omega))
  have translate_card (h : ℕ) (A : Finset ℤ) (t : ℤ) :
      (nsmulRec h ({t} + A)).card = (nsmulRec h A).card := by
    change (h • ({t} + A)).card = (h • A).card
    rw [nsmul_add, Finset.nsmul_singleton, Finset.card_singleton_add]
  have normalize_four (B : Finset ℤ) (hB : B.card = 4)
      (hbound : B ⊆ Finset.Icc 0 79) :
      ∃ a b c : ℕ, 0<a ∧ a<b ∧ b<c ∧ c ≤ 79 ∧
        ∀ h, (nsmulRec h B).card =
          (nsmulRec h ({0, ↑a, ↑b, ↑c} : Finset ℤ)).card := by
    let f := B.orderEmbOfFin hB
    have hf (i : Fin 4) : f i ∈ B := B.orderEmbOfFin_mem hB i
    have h01 : f 0 < f 1 := f.strictMono (by decide)
    have h12 : f 1 < f 2 := f.strictMono (by decide)
    have h23 : f 2 < f 3 := f.strictMono (by decide)
    have hb0 := Finset.mem_Icc.mp (hbound (hf 0))
    have hb3 := Finset.mem_Icc.mp (hbound (hf 3))
    let a := (f 1 - f 0).toNat
    let b := (f 2 - f 0).toNat
    let c := (f 3 - f 0).toNat
    have ha : (a:ℤ) = f 1 - f 0 := Int.toNat_of_nonneg (by omega)
    have hb : (b:ℤ) = f 2 - f 0 := Int.toNat_of_nonneg (by omega)
    have hc : (c:ℤ) = f 3 - f 0 := Int.toNat_of_nonneg (by omega)
    have hset : B = {f 0, f 1, f 2, f 3} := by
      rw [← B.image_orderEmbOfFin_univ hB]
      rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
      simp [f]
    have htranslate : B = {f 0} + {0, (a:ℤ), (b:ℤ), (c:ℤ)} := by
      rw [hset]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_add, exists_eq_left]
      rw [ha,hb,hc]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, Or.inl rfl, by omega⟩
        · exact ⟨f 1-f 0, Or.inr (Or.inl rfl), by omega⟩
        · exact ⟨f 2-f 0, Or.inr (Or.inr (Or.inl rfl)), by omega⟩
        · exact ⟨f 3-f 0, Or.inr (Or.inr (Or.inr rfl)), by omega⟩
      · rintro ⟨y, (rfl | rfl | rfl | rfl), hy⟩
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
    refine ⟨a,b,c,by omega,by omega,by omega,by omega,?_⟩
    intro h
    rw [htranslate]
    exact translate_card h _ _
  have reflect_card (a b c : ℕ) (ha : a ≤ c) (hb : b ≤ c) :
      (nsmulRec 11 ({0, ↑a, ↑b, ↑c} : Finset ℤ)).card =
        (nsmulRec 11 ({0, ↑(c - b), ↑(c - a), ↑c} : Finset ℤ)).card := by
    -- Under reflection the three nonzero coefficients become j, i, and
    -- 11 - (i + j + k), the number of zero summands in the original sum.
    have reflect_subset (x y : ℕ) (hx : x ≤ c) (hy : y ≤ c) :
        (nsmulRec 11 ({0, ↑x, ↑y, ↑c} : Finset ℤ)).image
            (fun z : ℤ => 11 * ↑c - z) ⊆
          nsmulRec 11 ({0, ↑(c - y), ↑(c - x), ↑c} : Finset ℤ) := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i, j, k, hijk, hw⟩ := (coefficients 11 x y c w).mp hw
      apply (coefficients 11 (c - y) (c - x) c _).mpr
      refine ⟨j, i, 11 - (i + j + k), by omega, ?_⟩
      rw [hw]
      simp only [Nat.cast_add, Nat.cast_mul, Int.natCast_sub hx, Int.natCast_sub hy,
        Int.natCast_sub hijk, Nat.cast_ofNat]
      ring
    have hinj : Function.Injective (fun z : ℤ => 11 * ↑c - z) := by
      intro x y hxy
      exact sub_right_injective hxy
    apply le_antisymm
    · have h := Finset.card_le_card (reflect_subset a b ha hb)
      rwa [Finset.card_image_of_injective _ hinj] at h
    · have h := Finset.card_le_card (reflect_subset (c - b) (c - a) (by omega) (by omega))
      rw [Finset.card_image_of_injective _ hinj] at h
      simpa only [show c - (c - a) = a by omega, show c - (c - b) = b by omega] using h
  have witness : (nsmulRec 11 ({0,7,17,80} : Finset ℤ)).card = 347 := by
    have heq := sum_card_count 7 17 80 (by decide) (by decide)
    calc
      _ = sumCount 7 17 80 := by simpa only [Nat.cast_ofNat] using heq
      _ = 347 := by decide +kernel
  intro H
  obtain ⟨B, hB, hbound, hcard⟩ := H 11 (by decide) {0,7,17,80} (by decide +kernel)
  change B ⊆ Finset.Icc 0 79 at hbound
  obtain ⟨a, b, c, ha, hab, hbc, hc, hnorm⟩ := normalize_four B hB hbound
  have hcount : (nsmulRec 11 ({0, ↑a, ↑b, ↑c} : Finset ℤ)).card = 347 :=
    (hnorm 11).symm.trans (hcard.trans witness)
  by_cases hcanonical : a + b ≤ c
  · exact checkedCount a b c ha hab hcanonical hc
      ((sum_card_count a b c (by omega) (by omega)).symm.trans hcount)
  · have hreflect := reflect_card a b c (by omega) (by omega)
    have hcount' := hreflect.symm.trans hcount
    exact checkedCount (c - b) (c - a) c (by omega) (by omega) (by omega) hc
      ((sum_card_count (c - b) (c - a) c (by omega) (by omega)).symm.trans hcount')

end ShinCompression
