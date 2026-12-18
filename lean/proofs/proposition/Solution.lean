import Target

private def edgeDot {n d : ℕ} (p : Fin n → Fin d → ℝ) (v : Fin n × Fin d → ℝ) (u w : Fin n) : ℝ :=
  ∑ i : Fin d, (p u i - p w i) * (v (u, i) - v (w, i))

private lemma edgeDot_symm {n d : ℕ} (p : Fin n → Fin d → ℝ) (v : Fin n × Fin d → ℝ) (u w : Fin n) :
    edgeDot p v u w = edgeDot p v w u := by
  unfold edgeDot
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma edgeDot_self {n d : ℕ} (p : Fin n → Fin d → ℝ) (v : Fin n × Fin d → ℝ) (u : Fin n) :
    edgeDot p v u u = 0 := by
  simp [edgeDot]

private lemma rigidityMatrix_mulVec_eq {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ)
    (v : Fin n × Fin d → ℝ) (e : {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}) :
    (rigidityMatrix G p).mulVec v e = edgeDot p v e.val.1 e.val.2 := by
  have hne : e.val.2 ≠ e.val.1 := ne_of_gt e.property.1
  unfold Matrix.mulVec dotProduct rigidityMatrix edgeDot
  rw [Fintype.sum_prod_type]
  have hsum : ∀ u : Fin n,
      (∑ i : Fin d, (if u = e.val.1 then p e.val.1 i - p e.val.2 i
        else if u = e.val.2 then p e.val.2 i - p e.val.1 i else 0) * v (u, i)) =
      if u = e.val.1 then ∑ i : Fin d, (p e.val.1 i - p e.val.2 i) * v (e.val.1, i)
      else if u = e.val.2 then ∑ i : Fin d, (p e.val.2 i - p e.val.1 i) * v (e.val.2, i)
      else 0 := by
    intro u
    by_cases h1 : u = e.val.1
    · subst h1; simp
    · by_cases h2 : u = e.val.2
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hsum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.val.1)]
  simp only [↓reduceIte]
  have h2 : ∑ x ∈ Finset.univ.erase e.val.1,
      (if x = e.val.1 then ∑ i : Fin d, (p e.val.1 i - p e.val.2 i) * v (e.val.1, i)
       else if x = e.val.2 then ∑ i : Fin d, (p e.val.2 i - p e.val.1 i) * v (e.val.2, i)
       else 0) =
      ∑ i : Fin d, (p e.val.2 i - p e.val.1 i) * v (e.val.2, i) := by
    have hcongr : ∑ x ∈ Finset.univ.erase e.val.1,
        (if x = e.val.1 then ∑ i : Fin d, (p e.val.1 i - p e.val.2 i) * v (e.val.1, i)
         else if x = e.val.2 then ∑ i : Fin d, (p e.val.2 i - p e.val.1 i) * v (e.val.2, i)
         else 0) =
        ∑ x ∈ Finset.univ.erase e.val.1,
        (if x = e.val.2 then ∑ i : Fin d, (p e.val.2 i - p e.val.1 i) * v (e.val.2, i) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxne : x ≠ e.val.1 := Finset.ne_of_mem_erase hx
      simp [hxne]
    rw [hcongr, Finset.sum_ite_eq' (Finset.univ.erase e.val.1) e.val.2]
    simp [hne]
  rw [h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma mem_ker_rigidityMatrix {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ)
    (v : Fin n × Fin d → ℝ) :
    v ∈ LinearMap.ker (rigidityMatrix G p).mulVecLin ↔ ∀ u w, G.Adj u w → edgeDot p v u w = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  constructor
  · intro h u w hadj
    rcases lt_trichotomy u w with hlt | heq | hgt
    · have := h ⟨(u, w), ⟨hlt, hadj⟩⟩
      simpa [rigidityMatrix_mulVec_eq] using this
    · subst heq; exact edgeDot_self p v u
    · have := h ⟨(w, u), ⟨hgt, hadj.symm⟩⟩
      rw [edgeDot_symm]
      simpa [rigidityMatrix_mulVec_eq] using this
  · intro h e
    rw [rigidityMatrix_mulVec_eq]
    exact h e.val.1 e.val.2 e.property.2

private lemma exists_nonzero_affine_dep {n d : ℕ} (p : Fin n → Fin d → ℝ)
    (hp : inGeneralPosition p) (S : Finset (Fin n)) (hS : S.card = d + 2) :
    ∃ c : Fin n → ℝ,
      (∑ u ∈ S, c u = 0) ∧
      (∀ i : Fin d, ∑ u ∈ S, c u * p u i = 0) ∧
      (∀ u ∈ S, c u ≠ 0) := by
  let L : (↥S → ℝ) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) :=
    { toFun := fun f => (∑ u : ↥S, f u, fun i => ∑ u : ↥S, f u * p u.val i)
      map_add' := fun f g => by
        ext <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        ext <;> simp [mul_assoc, Finset.mul_sum] }
  have hlt : Module.finrank ℝ (ℝ × (Fin d → ℝ)) < Module.finrank ℝ (↥S → ℝ) := by
    simp [Module.finrank_prod, Fintype.card_coe, hS]
    omega
  have hnotinj : ¬ Function.Injective L := fun hinj =>
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hlt
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨f, hfker, hfne⟩
  rw [LinearMap.mem_ker] at hfker
  have hfsum : ∑ u : ↥S, f u = 0 := congrArg Prod.fst hfker
  have hfvec : ∀ i : Fin d, ∑ u : ↥S, f u * p u.val i = 0 := fun i =>
    congrFun (congrArg Prod.snd hfker) i
  have hSsum : ∑ u ∈ S, (if hu : u ∈ S then f ⟨u, hu⟩ else 0) = 0 := by
    rw [← Finset.sum_attach S]
    simpa using hfsum
  have hSvec : ∀ i : Fin d, ∑ u ∈ S, (if hu : u ∈ S then f ⟨u, hu⟩ else 0) * p u i = 0 := by
    intro i
    rw [← Finset.sum_attach S]
    simpa using hfvec i
  refine ⟨fun u => if hu : u ∈ S then f ⟨u, hu⟩ else 0, hSsum, hSvec, ?_⟩
  intro z hz hcz
  simp only [hz, ↓reduceDIte] at hcz
  let T := S.erase z
  have hTcard : T.card ≤ d + 1 := by
    rw [Finset.card_erase_of_mem hz, hS]; omega
  have hind : AffineIndependent ℝ (fun u : ↥T => p u.val) := hp T hTcard
  have hTsum : ∑ u : ↥T, f ⟨u.val, Finset.mem_of_mem_erase u.property⟩ = 0 := by
    have h1 := hSsum
    rw [← Finset.add_sum_erase _ _ hz] at h1
    simp only [hz, ↓reduceDIte, hcz, zero_add] at h1
    rw [← h1]
    symm
    rw [← Finset.sum_attach T]
    apply Finset.sum_congr rfl
    intro u _
    have huS : u.val ∈ S := Finset.mem_of_mem_erase u.property
    simp [huS]
  have hTvec : Finset.univ.weightedVSub (fun u : ↥T => p u.val)
      (fun u : ↥T => f ⟨u.val, Finset.mem_of_mem_erase u.property⟩) = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) hTsum]
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h1 := hSvec i
    rw [← Finset.add_sum_erase _ _ hz] at h1
    simp only [hz, ↓reduceDIte, hcz, zero_mul, zero_add] at h1
    rw [← h1]
    symm
    rw [← Finset.sum_attach T]
    apply Finset.sum_congr rfl
    intro u _
    have huS : u.val ∈ S := Finset.mem_of_mem_erase u.property
    simp [huS]
  have hzero := hind Finset.univ (fun u : ↥T => f ⟨u.val, Finset.mem_of_mem_erase u.property⟩) hTsum hTvec
  apply hfne
  ext ⟨u, hu⟩
  by_cases huz : u = z
  · subst huz; exact hcz
  · exact hzero ⟨u, Finset.mem_erase.mpr ⟨huz, hu⟩⟩ (Finset.mem_univ _)

private lemma ker_eq_of_completesClique {n d : ℕ} {G H : SimpleGraph (Fin n)}
    (hGH : completesClique d G H) (p : Fin n → Fin d → ℝ) (hp : inGeneralPosition p) :
    LinearMap.ker (rigidityMatrix G p).mulVecLin =
      LinearMap.ker (rigidityMatrix H p).mulVecLin := by
  rcases hGH with ⟨x, y, hxy, hnotG, hHiff, S, hScard, hxS, hyS, hSclique⟩
  ext v
  rw [mem_ker_rigidityMatrix, mem_ker_rigidityMatrix]
  constructor
  · intro hv
    have hxy0 : edgeDot p v x y = 0 := by
      rcases exists_nonzero_affine_dep p hp S hScard with ⟨c, hcsum, hcvec, hcne⟩
      have hdouble : ∑ u ∈ S, ∑ w ∈ S, c u * c w * edgeDot p v u w = 0 := by
        simp_rw [edgeDot, Finset.mul_sum]
        have hswap1 : ∀ u ∈ S, ∑ w ∈ S, ∑ i : Fin d, c u * c w * ((p u i - p w i) * (v (u, i) - v (w, i))) =
            ∑ i : Fin d, ∑ w ∈ S, c u * c w * ((p u i - p w i) * (v (u, i) - v (w, i))) :=
          fun u _ => Finset.sum_comm
        rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i _
        have hexp : ∀ u w, c u * c w * ((p u i - p w i) * (v (u, i) - v (w, i))) =
            (c u * p u i * v (u, i)) * c w - (c u * p u i) * (c w * v (w, i)) -
            (c u * v (u, i)) * (c w * p w i) + c u * (c w * p w i * v (w, i)) := fun u w => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hcsum, hcvec i]
        ring
      have honly : ∑ u ∈ S, ∑ w ∈ S, c u * c w * edgeDot p v u w =
          2 * c x * c y * edgeDot p v x y := by
        have hterm : ∀ u ∈ S, ∀ w ∈ S,
            c u * c w * edgeDot p v u w =
              if (u = x ∧ w = y) ∨ (u = y ∧ w = x) then c x * c y * edgeDot p v x y else 0 := by
          intro u hu w hw
          by_cases h1 : (u = x ∧ w = y) ∨ (u = y ∧ w = x)
          · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp
            · simp [edgeDot_symm, mul_comm]
          · simp only [h1, ↓reduceIte]
            by_cases huw : u = w
            · subst huw; simp [edgeDot_self]
            · have hadjHuw : H.Adj u w := hSclique u hu w hw huw
              have hadjGuw : G.Adj u w := by
                rcases (hHiff u w).mp hadjHuw with hG | hxy1 | hxy2
                · exact hG
                · exact absurd (Or.inl hxy1) h1
                · exact absurd (Or.inr hxy2) h1
              simp [hv u w hadjGuw]
        rw [Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun w hw => hterm u hu w hw))]
        rw [← Finset.add_sum_erase _ _ hxS]
        have hxterm : ∑ w ∈ S, (if (x = x ∧ w = y) ∨ (x = y ∧ w = x) then c x * c y * edgeDot p v x y else 0) =
            c x * c y * edgeDot p v x y := by
          rw [← Finset.add_sum_erase _ _ hyS]
          have h0 : ∑ w ∈ S.erase y, (if (x = x ∧ w = y) ∨ (x = y ∧ w = x) then c x * c y * edgeDot p v x y else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro w hw
            have hwy : w ≠ y := Finset.ne_of_mem_erase hw
            simp [hwy, hxy]
          rw [h0, add_zero]
          simp
        rw [hxterm]
        have hyS' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩
        rw [← Finset.add_sum_erase _ _ hyS']
        have hyterm : ∑ w ∈ S, (if (y = x ∧ w = y) ∨ (y = y ∧ w = x) then c x * c y * edgeDot p v x y else 0) =
            c x * c y * edgeDot p v x y := by
          rw [← Finset.add_sum_erase _ _ hxS]
          have h0 : ∑ w ∈ S.erase x, (if (y = x ∧ w = y) ∨ (y = y ∧ w = x) then c x * c y * edgeDot p v x y else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro w hw
            have hwx : w ≠ x := Finset.ne_of_mem_erase hw
            simp [hwx, hxy.symm]
          rw [h0, add_zero]
          simp
        rw [hyterm]
        have hrest : ∑ u ∈ (S.erase x).erase y, ∑ w ∈ S,
            (if (u = x ∧ w = y) ∨ (u = y ∧ w = x) then c x * c y * edgeDot p v x y else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          have huy : u ≠ y := Finset.ne_of_mem_erase hu
          have hux : u ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
          apply Finset.sum_eq_zero
          intro w _
          simp [hux, huy]
        rw [hrest, add_zero]
        ring
      rw [honly] at hdouble
      have hcx : c x ≠ 0 := hcne x hxS
      have hcy : c y ≠ 0 := hcne y hyS
      have h2 : (2 : ℝ) * c x * c y ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hcx) hcy
      exact (mul_eq_zero.mp hdouble).resolve_left h2
    intro u w hadjH
    rcases (hHiff u w).mp hadjH with hadjG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hv u w hadjG
    · exact hxy0
    · rw [edgeDot_symm]; exact hxy0
  · intro hv u w hadjG
    exact hv u w ((hHiff u w).mpr (Or.inl hadjG))

private def skewSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := { A | Matrix.transpose A = -A }
  add_mem' {A B} hA hB := by
    show Matrix.transpose (A + B) = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by
    show Matrix.transpose (0 : Matrix (Fin d) (Fin d) ℝ) = -0
    simp
  smul_mem' r {A} hA := by
    show Matrix.transpose (r • A) = -(r • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

private noncomputable def skewEquiv (d : ℕ) :
    skewSubmodule d ≃ₗ[ℝ] ({ q : Fin d × Fin d // q.1 < q.2 } → ℝ) where
  toFun A q := A.val q.val.1 q.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.of fun i j =>
      if h : i < j then f ⟨(i, j), h⟩
      else if h' : j < i then -f ⟨(j, i), h'⟩
      else 0, by
      show Matrix.transpose (Matrix.of _ : Matrix (Fin d) (Fin d) ℝ) = -(Matrix.of _)
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with hlt | heq | hgt
      · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hnot]
      · subst heq; simp
      · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
        simp [hgt, hnot]⟩
  left_inv A := by
    ext i j
    simp only [Matrix.of_apply]
    have hA : Matrix.transpose A.val = -A.val := A.property
    rcases lt_trichotomy i j with hlt | heq | hgt
    · simp [hlt]
    · subst heq
      have hdiag : A.val i i = -A.val i i := by
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) i
      simp
      linarith
    · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
      simp only [hnot, ↓reduceDIte, hgt]
      have hij : A.val j i = -A.val i j := by
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
      linarith
  right_inv f := by
    ext ⟨⟨i, j⟩, hlt⟩
    simp [hlt]

private lemma card_lt_pairs (d : ℕ) :
    Fintype.card { q : Fin d × Fin d // q.1 < q.2 } = Nat.choose d 2 := by
  induction d with
  | zero =>
    simp
  | succ k ih =>
    have hcard : Fintype.card { q : Fin (k + 1) × Fin (k + 1) // q.1 < q.2 } =
        Fintype.card { q : Fin k × Fin k // q.1 < q.2 } + Fintype.card (Fin k) := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            if hj : j.val < k then
              Sum.inl ⟨(⟨i.val, lt_trans hij hj⟩, ⟨j.val, hj⟩), hij⟩
            else
              Sum.inr ⟨i.val, lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
          invFun := fun s =>
            match s with
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(Fin.castSucc i, Fin.castSucc j), hij⟩
            | Sum.inr i => ⟨(Fin.castSucc i, Fin.last k), i.isLt⟩
          left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
            by_cases hj : j.val < k
            · simp [hj]
            · have hjeq : j = Fin.last k := by
                ext; simp [Fin.last]; omega
              subst hjeq
              simp
          right_inv := fun s => by
            cases s with
            | inl q =>
              rcases q with ⟨⟨i, j⟩, hij⟩
              simp [j.isLt]
            | inr i =>
              simp [Fin.last] }
    rw [hcard, ih, Fintype.card_fin, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma finrank_skew (d : ℕ) : Module.finrank ℝ (skewSubmodule d) = Nat.choose d 2 := by
  rw [(skewEquiv d).finrank_eq, Module.finrank_pi, card_lt_pairs]

private lemma dotProduct_skew_self {d : ℕ} (A : skewSubmodule d) (x : Fin d → ℝ) :
    dotProduct x (A.val.mulVec x) = 0 := by
  have h1 : dotProduct x (A.val.mulVec x) = dotProduct ((Matrix.transpose A.val).mulVec x) x := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [A.property, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm] at h1
  rw [dotProduct_comm]
  linarith

private lemma finrank_ker_top {n d : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    (p : Fin n → Fin d → ℝ) (hp : inGeneralPosition p) :
    Module.finrank ℝ (LinearMap.ker (rigidityMatrix (⊤ : SimpleGraph (Fin n)) p).mulVecLin) =
      Nat.choose (d + 1) 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let u0 : Fin n := ⟨0, by omega⟩
  let uk : Fin d → Fin n := fun k => ⟨k.val + 1, by omega⟩
  let T : Finset (Fin n) := Finset.image (fun j : Fin (d + 1) => (⟨j.val, by omega⟩ : Fin n)) Finset.univ
  have hTcard : T.card ≤ d + 1 := by
    calc T.card ≤ (Finset.univ : Finset (Fin (d + 1))).card := Finset.card_image_le
    _ = d + 1 := by simp
  have hind : AffineIndependent ℝ (fun u : ↥T => p u.val) := hp T hTcard
  have hu0T : u0 ∈ T := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hukT : ∀ k : Fin d, uk k ∈ T := fun k =>
    Finset.mem_image.mpr ⟨⟨k.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
  let e : Fin d → (Fin d → ℝ) := fun k => p (uk k) - p u0
  have hlin : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let w : ↥T → ℝ := fun u =>
      if h0 : u.val.val = 0 then -∑ k : Fin d, g k
      else if hk : u.val.val - 1 < d then g ⟨u.val.val - 1, hk⟩
      else 0
    have hw_u0 : w ⟨u0, hu0T⟩ = -∑ k : Fin d, g k := by simp [w, u0]
    have hw_uk : ∀ k : Fin d, w ⟨uk k, hukT k⟩ = g k := by
      intro k
      simp [w, uk]
    have hT_eq : ∀ u : ↥T, u = ⟨u0, hu0T⟩ ∨ ∃ k : Fin d, u = ⟨uk k, hukT k⟩ := by
      rintro ⟨u, hu⟩
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
      by_cases hj : j.val = 0
      · left; ext; simpa [u0] using hj
      · right
        refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
        ext; simp [uk]; omega
    have hsum_T : ∀ f : ↥T → ℝ,
        ∑ u : ↥T, f u = f ⟨u0, hu0T⟩ + ∑ k : Fin d, f ⟨uk k, hukT k⟩ := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u0, hu0T⟩ : ↥T))]
      congr 1
      symm
      refine Finset.sum_bij (fun k _ => ⟨uk k, hukT k⟩) ?_ ?_ ?_ ?_
      · intro k _
        simp [uk, u0, Fin.ext_iff]
      · intro k1 _ k2 _ h
        have := congrArg (fun x : ↥T => x.val.val) h
        simp [uk] at this
        exact Fin.ext this
      · intro u hu
        rcases hT_eq u with rfl | ⟨k, rfl⟩
        · exact absurd rfl (Finset.ne_of_mem_erase hu)
        · exact ⟨k, Finset.mem_univ _, rfl⟩
      · intro k _; rfl
    have hwsum : ∑ u : ↥T, w u = 0 := by
      rw [hsum_T, hw_u0]
      simp_rw [hw_uk]
      ring
    have hwvec : Finset.univ.weightedVSub (fun u : ↥T => p u.val) w = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) hwsum]
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hsum_T, hw_u0]
      simp_rw [hw_uk]
      have hgi : ∑ k : Fin d, g k * (p (uk k) i - p u0 i) = 0 := by
        have := congrFun hg i
        simpa [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have hring : (-∑ k : Fin d, g k) * p u0 i + ∑ k : Fin d, g k * p (uk k) i =
          ∑ k : Fin d, g k * (p (uk k) i - p u0 i) := by
        rw [neg_mul, Finset.sum_mul, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _; ring
      rw [hring, hgi]
    have hzero := hind Finset.univ w hwsum hwvec
    intro k
    have := hzero ⟨uk k, hukT k⟩ (Finset.mem_univ _)
    rwa [hw_uk] at this
  let bE : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by simp [Module.finrank_fintype_fun_eq_card])
  have hbE : ∀ k : Fin d, bE k = p (uk k) - p u0 := fun k => by
    simp [bE, e]
  let Φ : (skewSubmodule d × (Fin d → ℝ)) →ₗ[ℝ]
      LinearMap.ker (rigidityMatrix (⊤ : SimpleGraph (Fin n)) p).mulVecLin :=
    { toFun := fun ⟨A, c⟩ =>
        ⟨fun z => (A.val.mulVec (p z.1)) z.2 + c z.2, by
          rw [mem_ker_rigidityMatrix]
          intro u w _
          have hsub : (fun i => ((A.val.mulVec (p u)) i + c i) - ((A.val.mulVec (p w)) i + c i)) =
              A.val.mulVec (p u - p w) := by
            ext i
            simp [Matrix.mulVec_sub]
          have hed : edgeDot p (fun z => (A.val.mulVec (p z.1)) z.2 + c z.2) u w =
              dotProduct (p u - p w) (A.val.mulVec (p u - p w)) := by
            unfold edgeDot dotProduct
            apply Finset.sum_congr rfl
            intro i _
            have := congrFun hsub i
            simp only [Pi.sub_apply] at this ⊢
            rw [this]
          rw [hed]
          exact dotProduct_skew_self A (p u - p w)⟩
      map_add' := fun ⟨A1, c1⟩ ⟨A2, c2⟩ => by
        ext ⟨u, i⟩
        simp [Matrix.add_mulVec]
        ring
      map_smul' := fun r ⟨A, c⟩ => by
        ext ⟨u, i⟩
        simp [Matrix.smul_mulVec]
        ring }
  have hbij : Function.Bijective Φ := by
    constructor
    · intro ⟨A1, c1⟩ ⟨A2, c2⟩ h
      have hv : ∀ u i, (A1.val.mulVec (p u)) i + c1 i = (A2.val.mulVec (p u)) i + c2 i := by
        intro u i
        exact congrFun (congrArg Subtype.val h) (u, i)
      have hA_on_b : ∀ k : Fin d, A1.val.mulVec (bE k) = A2.val.mulVec (bE k) := by
        intro k
        ext i
        rw [hbE k, Matrix.mulVec_sub, Matrix.mulVec_sub]
        simp only [Pi.sub_apply]
        have h1 := hv (uk k) i
        have h0 := hv u0 i
        linarith
      have hAlin : A1.val.mulVecLin = A2.val.mulVecLin := by
        apply bE.ext
        intro k
        simpa [Matrix.mulVecLin_apply] using hA_on_b k
      have hA : A1 = A2 := by
        apply Subtype.ext
        ext i j
        have := congrFun (congrArg (fun f => f (Pi.single j 1)) hAlin) i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using this
      have hc : c1 = c2 := by
        ext i
        have h0 := hv u0 i
        rw [hA] at h0
        linarith
      exact Prod.ext hA hc
    · rintro ⟨v, hv⟩
      rw [mem_ker_rigidityMatrix] at hv
      let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
        bE.constr ℝ (fun k i => v (uk k, i) - v (u0, i))
      have hL_bE : ∀ k i, L (bE k) i = v (uk k, i) - v (u0, i) := by
        intro k i
        have h := bE.constr_basis ℝ (fun k i => v (uk k, i) - v (u0, i)) k
        exact congrFun h i
      have hbilin_basis : ∀ j k : Fin d,
          dotProduct (bE j) (L (bE k)) + dotProduct (bE k) (L (bE j)) = 0 := by
        intro j k
        have hjj : dotProduct (bE j) (L (bE j)) = 0 := by
          have : dotProduct (bE j) (L (bE j)) = edgeDot p v (uk j) u0 := by
            unfold dotProduct edgeDot
            apply Finset.sum_congr rfl
            intro i _
            rw [hL_bE j i, hbE j]
            simp
          rw [this]
          exact hv (uk j) u0 (by simp [SimpleGraph.top_adj, Fin.ext_iff, uk, u0])
        have hkk : dotProduct (bE k) (L (bE k)) = 0 := by
          have : dotProduct (bE k) (L (bE k)) = edgeDot p v (uk k) u0 := by
            unfold dotProduct edgeDot
            apply Finset.sum_congr rfl
            intro i _
            rw [hL_bE k i, hbE k]
            simp
          rw [this]
          exact hv (uk k) u0 (by simp [SimpleGraph.top_adj, Fin.ext_iff, uk, u0])
        have hjk : dotProduct (bE j - bE k) (L (bE j - bE k)) = 0 := by
          have : dotProduct (bE j - bE k) (L (bE j - bE k)) = edgeDot p v (uk j) (uk k) := by
            unfold dotProduct edgeDot
            apply Finset.sum_congr rfl
            intro i _
            rw [map_sub]
            simp only [Pi.sub_apply]
            rw [hL_bE j i, hL_bE k i, hbE j, hbE k]
            simp only [Pi.sub_apply]
            ring
          rw [this]
          by_cases hjk_eq : j = k
          · subst hjk_eq; exact edgeDot_self p v (uk j)
          · exact hv (uk j) (uk k) (by
              simp [SimpleGraph.top_adj, Fin.ext_iff, uk]
              intro h; exact hjk_eq (Fin.ext h))
        rw [map_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hjj, hkk] at hjk
        linarith
      have hbilin : ∀ x y : Fin d → ℝ, dotProduct x (L y) + dotProduct y (L x) = 0 := by
        intro x y
        rw [← bE.sum_repr x, ← bE.sum_repr y]
        simp_rw [map_sum, map_smul, sum_dotProduct, dotProduct_sum,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hswap : (∑ i : Fin d, ∑ j : Fin d, bE.repr y i * (bE.repr x j * dotProduct (bE i) (L (bE j)))) =
            ∑ j : Fin d, ∑ k : Fin d, bE.repr y k * (bE.repr x j * dotProduct (bE k) (L (bE j))) :=
          Finset.sum_comm
        rw [hswap, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro j _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro k _
        have := hbilin_basis j k
        calc bE.repr x j * (bE.repr y k * dotProduct (bE j) (L (bE k))) +
             bE.repr y k * (bE.repr x j * dotProduct (bE k) (L (bE j)))
            = bE.repr x j * bE.repr y k * (dotProduct (bE j) (L (bE k)) + dotProduct (bE k) (L (bE j))) := by ring
          _ = 0 := by rw [this, mul_zero]
      let A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' L
      have hAskew : A ∈ skewSubmodule d := by
        show Matrix.transpose A = -A
        ext i j
        simp only [Matrix.transpose_apply, Matrix.neg_apply]
        have h1 := hbilin (Pi.single i 1) (Pi.single j 1)
        have hAi : L (Pi.single i 1) j = A j i := by
          simp [A, LinearMap.toMatrix'_apply]
        have hAj : L (Pi.single j 1) i = A i j := by
          simp [A, LinearMap.toMatrix'_apply]
        simp only [single_dotProduct, one_mul] at h1
        rw [hAi, hAj] at h1
        linarith
      let Asub : skewSubmodule d := ⟨A, hAskew⟩
      let c : Fin d → ℝ := fun i => v (u0, i) - (A.mulVec (p u0)) i
      refine ⟨(Asub, c), ?_⟩
      ext ⟨w, i⟩
      have hA_eq_L : ∀ x : Fin d → ℝ, A.mulVec x = L x := fun x => by
        change (Matrix.toLin' (LinearMap.toMatrix' L)) x = L x
        rw [Matrix.toLin'_toMatrix']
      let v' : Fin n × Fin d → ℝ := fun z => v z - ((A.mulVec (p z.1)) z.2 + c z.2)
      have hv'ker : ∀ u1 u2, (⊤ : SimpleGraph (Fin n)).Adj u1 u2 → edgeDot p v' u1 u2 = 0 := by
        have hmem : v' ∈ LinearMap.ker (rigidityMatrix (⊤ : SimpleGraph (Fin n)) p).mulVecLin := by
          have : v' = v - (Φ (Asub, c)).val := rfl
          rw [this]
          exact Submodule.sub_mem _ ((mem_ker_rigidityMatrix _ _ _).mpr hv) (Φ (Asub, c)).property
        exact (mem_ker_rigidityMatrix _ _ _).mp hmem
      have hv'u0 : ∀ j, v' (u0, j) = 0 := fun j => by simp [v', c]
      have hv'uk : ∀ k j, v' (uk k, j) = 0 := by
        intro k j
        simp only [v', c]
        have h1 : (A.mulVec (p (uk k))) j - (A.mulVec (p u0)) j = L (bE k) j := by
          rw [← Pi.sub_apply, ← Matrix.mulVec_sub, hA_eq_L, hbE k]
        rw [hL_bE k j] at h1
        linarith
      have hdot_u0 : dotProduct (p w - p u0) (fun j => v' (w, j)) = 0 := by
        by_cases hwu0 : w = u0
        · subst hwu0; simp [hv'u0]
        · have := hv'ker w u0 (by simp [SimpleGraph.top_adj, hwu0])
          unfold edgeDot at this
          unfold dotProduct
          simpa [hv'u0] using this
      have hdot_uk : ∀ k : Fin d, dotProduct (p w - p (uk k)) (fun j => v' (w, j)) = 0 := by
        intro k
        by_cases hwuk : w = uk k
        · subst hwuk; simp [hv'uk]
        · have := hv'ker w (uk k) (by simp [SimpleGraph.top_adj, hwuk])
          unfold edgeDot at this
          unfold dotProduct
          simpa [hv'uk] using this
      have hdot_bE : ∀ k : Fin d, dotProduct (bE k) (fun j => v' (w, j)) = 0 := by
        intro k
        have hsub : bE k = (p w - p u0) - (p w - p (uk k)) := by
          rw [hbE k]; ext j; simp
        rw [hsub, sub_dotProduct, hdot_u0, hdot_uk k, sub_zero]
      have hdot_all : ∀ x : Fin d → ℝ, dotProduct x (fun j => v' (w, j)) = 0 := by
        intro x
        rw [← bE.sum_repr x, sum_dotProduct]
        apply Finset.sum_eq_zero
        intro k _
        rw [smul_dotProduct, smul_eq_mul, hdot_bE k, mul_zero]
      have hv'w : v' (w, i) = 0 := by
        have := hdot_all (Pi.single i 1)
        simpa [single_dotProduct] using this
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [v'] at hv'w
      linarith
  have heq : Module.finrank ℝ (LinearMap.ker (rigidityMatrix (⊤ : SimpleGraph (Fin n)) p).mulVecLin) =
      Module.finrank ℝ (skewSubmodule d × (Fin d → ℝ)) :=
    (LinearEquiv.ofBijective Φ hbij).symm.finrank_eq
  rw [heq, Module.finrank_prod, finrank_skew, Module.finrank_pi, Fintype.card_fin,
    Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma rank_eq_of_ker_eq {n d : ℕ} {G H : SimpleGraph (Fin n)} (p : Fin n → Fin d → ℝ)
    (hker : LinearMap.ker (rigidityMatrix G p).mulVecLin =
      LinearMap.ker (rigidityMatrix H p).mulVecLin) :
    (rigidityMatrix G p).rank = (rigidityMatrix H p).rank := by
  have hG := LinearMap.finrank_range_add_finrank_ker (rigidityMatrix G p).mulVecLin
  have hH := LinearMap.finrank_range_add_finrank_ker (rigidityMatrix H p).mulVecLin
  change (rigidityMatrix G p).rank + Module.finrank ℝ (LinearMap.ker (rigidityMatrix G p).mulVecLin) = _ at hG
  change (rigidityMatrix H p).rank + Module.finrank ℝ (LinearMap.ker (rigidityMatrix H p).mulVecLin) = _ at hH
  rw [hker] at hG
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro d n hd hn G hsat p hp
  unfold rankRigid
  have hrank_eq : (rigidityMatrix G p).rank = (rigidityMatrix (⊤ : SimpleGraph (Fin n)) p).rank :=
    Relation.ReflTransGen.head_induction_on hsat rfl fun hAB _ ih =>
      (rank_eq_of_ker_eq p (ker_eq_of_completesClique hAB p hp)).trans ih
  rw [hrank_eq]
  have htop := LinearMap.finrank_range_add_finrank_ker (rigidityMatrix (⊤ : SimpleGraph (Fin n)) p).mulVecLin
  change (rigidityMatrix (⊤ : SimpleGraph (Fin n)) p).rank +
    Module.finrank ℝ (LinearMap.ker (rigidityMatrix (⊤ : SimpleGraph (Fin n)) p).mulVecLin) =
    Module.finrank ℝ (Fin n × Fin d → ℝ) at htop
  rw [finrank_ker_top hd hn p hp, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at htop
  have hmul : n * d = d * n := Nat.mul_comm n d
  omega
