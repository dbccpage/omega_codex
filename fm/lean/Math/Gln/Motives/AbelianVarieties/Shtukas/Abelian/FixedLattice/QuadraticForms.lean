import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size

noncomputable section
namespace ShtukaTheory.Abelian.Fixed
open Matrix Filter

variable {κ : Type} [Fintype κ] {G : Matrix κ κ ℤ}

def Nonneg (G : Matrix κ κ ℤ) : Prop := ∀ x : κ → ℚ, 0 ≤ x ⬝ᵥ G.map (↑) *ᵥ x

theorem cast_form (K : Type) [CommRing K] (G : Matrix κ κ ℤ) (u w : κ → ℤ) :
    ((u ⬝ᵥ G *ᵥ w : ℤ) : K) = (fun j => (u j : K)) ⬝ᵥ G.map (↑) *ᵥ fun j => (w j : K) := by
  simp [dotProduct, mulVec]

theorem form_comm {K : Type} [CommRing K] {G : Matrix κ κ K} (s : Gᵀ = G) (u w : κ → K) : u ⬝ᵥ G *ᵥ w = w ⬝ᵥ G *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, s, dotProduct_comm]

theorem Nonneg.int (h : Nonneg G) (u : κ → ℤ) : 0 ≤ u ⬝ᵥ G *ᵥ u := by
  exact_mod_cast (h _).trans_eq (cast_form ℚ G u u).symm

theorem Nonneg.sq_le (h : Nonneg G) (s : Gᵀ = G) (u w : κ → ℤ) : (u ⬝ᵥ G *ᵥ w) ^ 2 ≤ (u ⬝ᵥ G *ᵥ u) * (w ⬝ᵥ G *ᵥ w) := by
  have := discrim_le_zero (K := ℚ) (a := (u ⬝ᵥ G *ᵥ u : ℤ)) (b := 2 * (u ⬝ᵥ G *ᵥ w : ℤ)) (c := (w ⬝ᵥ G *ᵥ w : ℤ)) fun t => by
    have := h (t • (fun j => (u j : ℚ)) + fun j => (w j : ℚ))
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, ← cast_form,
      smul_eq_mul, form_comm s w u] at this
    linarith
  rw [discrim] at this
  qify
  linarith

variable [DecidableEq κ]

theorem Nonneg.pos (h : Nonneg G) (s : Gᵀ = G) (d : G.det ≠ 0) {u : κ → ℤ} (n : u ≠ 0) : 0 < u ⬝ᵥ G *ᵥ u := by
  refine (h.int u).lt_of_ne' fun e => n (eq_zero_of_mulVec_eq_zero d (funext fun j => ?_))
  simpa [e] using h.sq_le s (Pi.single j 1) u

theorem nonneg_congr {G' : Matrix κ κ ℤ} (h : ∃ P : Matrix κ κ ℚ, P.det ≠ 0 ∧ G.map (↑) = P * G'.map (↑) * Pᵀ) :
    Nonneg G ↔ Nonneg G' := by
  obtain ⟨P, d, e⟩ := h
  have k (x : κ → ℚ) : x ⬝ᵥ G.map (↑) *ᵥ x = (x ᵥ* P) ⬝ᵥ G'.map (↑) *ᵥ (x ᵥ* P) := by
    rw [e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  refine ⟨fun h x => ?_, fun h x => k x ▸ h _⟩
  simpa only [k, vecMul_vecMul, nonsing_inv_mul P d.isUnit, vecMul_one] using h (x ᵥ* P⁻¹)

def l1 (G : Matrix κ κ ℤ) : ℝ := ∑ j, ∑ k, |(G j k : ℝ)|

omit [DecidableEq κ] in
theorem abs_form_le (G : Matrix κ κ ℤ) {y : κ → ℝ} (h : ∀ j, |y j| ≤ 1) : |y ⬝ᵥ G.map (↑) *ᵥ y| ≤ l1 G := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (h j)).trans <|
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h k)

def reach (G : Matrix κ κ ℤ) : ℝ := l1 G.adjugate * l1 G + (2 * Fintype.card κ + 2)

theorem exists_neg (s : Gᵀ = G) (d : G.det ≠ 0) (n : ¬ Nonneg G) :
    ∃ c : κ → ℤ, c ⬝ᵥ G *ᵥ c < 0 ∧ ∀ j, |(c j : ℝ)| ≤ reach G := by
  have s' : (G.map ((↑) : ℤ → ℝ))ᵀ = G.map (↑) := by rw [← transpose_map, s]
  have H : (G.map ((↑) : ℤ → ℝ)).IsHermitian := s'
  obtain ⟨k, neg⟩ : ∃ k, H.eigenvalues k < 0 := by
    by_contra! h
    refine n fun x => ?_
    have := (H.posSemidef_iff_eigenvalues_nonneg.2 h).dotProduct_mulVec_nonneg fun j => x j
    simp only [star_trivial, dotProduct, mulVec, map_apply] at this ⊢
    exact_mod_cast this
  obtain ⟨y, e, one⟩ : ∃ y : κ → ℝ, G.map (↑) *ᵥ y = H.eigenvalues k • y ∧ y ⬝ᵥ y = 1 :=
    ⟨_, H.mulVec_eigenvectorBasis k, by
      simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq (H.eigenvectorBasis k)).symm⟩
  generalize H.eigenvalues k = t at neg e
  have le (j) : |y j| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 <|
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ j)).trans one.le
  have A : 1 ≤ -t * l1 G.adjugate := by
    have m : G.adjugate.map ((↑) : ℤ → ℝ) * G.map ((↑) : ℤ → ℝ) = (G.det : ℝ) • 1 := by
      ext a b
      simpa [mul_apply, one_apply] using congrArg (fun M : Matrix κ κ ℤ => (M a b : ℝ)) (adjugate_mul G)
    have k := congrArg (fun z => y ⬝ᵥ G.adjugate.map ((↑) : ℤ → ℝ) *ᵥ z) e
    simp only [mulVec_mulVec, m, smul_mulVec, one_mulVec, mulVec_smul, dotProduct_smul, one, smul_eq_mul, mul_one] at k
    have : (1 : ℝ) ≤ |(G.det : ℝ)| := by exact_mod_cast Int.one_le_abs d
    rw [k, abs_mul, abs_of_neg neg] at this
    exact this.trans (mul_le_mul_of_nonneg_left (abs_form_le _ le) (by linarith))
  have p (G : Matrix κ κ ℤ) : 0 ≤ l1 G := by unfold l1; positivity
  have pp := mul_nonneg (p G.adjugate) (p G)
  have pn : (0 : ℝ) ≤ Fintype.card κ := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = l1 G.adjugate * l1 G + 2 * Fintype.card κ + 1 := ⟨_, rfl⟩
  obtain ⟨c, r, hc, hr⟩ : ∃ (c : κ → ℤ) (r : κ → ℝ), (fun j => (c j : ℝ)) = K • y + r ∧ ∀ j, |r j| ≤ 1 :=
    ⟨fun j => round (K * y j), fun j => round (K * y j) - K * y j, by ext; simp,
      fun j => by rw [abs_sub_comm]; linarith [abs_sub_round (K * y j)]⟩
  refine ⟨c, ?_, fun j => ?_⟩
  · have b : -(Fintype.card κ : ℝ) ≤ r ⬝ᵥ y := by
      refine le_trans (by simp) (Finset.sum_le_sum (f := fun _ => -1) fun j _ => neg_le_of_abs_le ?_)
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hr j)).trans (le j)
    have q := le_of_abs_le (abs_form_le G hr)
    rw [← Int.cast_lt (R := ℝ), cast_form, hc]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, form_comm s' y r, e, one, Int.cast_zero]
    have : l1 G.adjugate * l1 G + 1 ≤ K * (K + 2 * r ⬝ᵥ y) :=
      le_trans (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
    nlinarith [mul_le_mul_of_nonpos_left this neg.le, mul_le_mul_of_nonneg_right A (p G)]
  · have k : 0 ≤ K := by linarith
    rw [show (c j : ℝ) = K * y j + r j from congrFun hc j, reach]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg k]
    linarith [hr j, mul_le_of_le_one_right k (le j)]

theorem negligible_reach {I : Index} {G : I → Matrix κ κ ℤ} (h : ∀ j k, I.Negligible fun i => G i j k) :
    I.Negligible fun i => reach (G i) := by
  have l {G : I → Matrix κ κ ℤ} (h : ∀ j k, I.Negligible fun i => G i j k) : I.Negligible fun i => l1 (G i) :=
    .sum fun j _ => .sum fun k _ => (h j k).abs
  refine Index.SizeLE.add ((l fun j k => ?_).mul (l h)) (.const _)
  simp only [adjugate_apply, det_apply', Int.cast_sum, Int.cast_mul, Int.cast_prod, updateRow_apply]
  refine .sum fun σ _ => .const_mul ((Index.SizeLE.prod (a := fun _ => 0) fun a _ => ?_).mono (by simp)) _
  split_ifs
  exacts [.const _, h _ _]

theorem int_null {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] {u w : I → ℤ} (hu : I.Moderate fun i => u i)
    (hw : I.Moderate fun i => w i) (h : ∀ n, I.Modulus n → ∀ᶠ i in I.𝒰, (u i - w i : ℤ_[ℓ]) ∈ mults ℤ_[ℓ] ℤ_[ℓ] (n i)) :
    ∀ᶠ i in I.𝒰, u i = w i := by
  have one : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain ⟨a, ha⟩ := hu.sub hw
  filter_upwards [h _ (Index.modulus_digits (I := I) one (|a| + 1)),
    (Index.hasSize_digits (I := I) (a := |a| + 1) one (by positivity)).gt_of_sizeLE ha (by linarith [le_abs_self a])]
    with i ⟨y, e⟩ l
  refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((PadicInt.pow_p_dvd_int_iff (p := ℓ) (I.digits ℓ (|a| + 1) i) _).1
    ⟨y, by rw [Int.cast_sub, ← e]; rfl⟩) (by exact_mod_cast l))

end ShtukaTheory.Abelian.Fixed
