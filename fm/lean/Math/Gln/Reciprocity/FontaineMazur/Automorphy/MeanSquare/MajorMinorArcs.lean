import Gln.Reciprocity.FontaineMazur.Automorphy.MeanSquare.MinorArcs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.ConstantTerm

noncomputable section

open NumberField Matrix Filter Real
open LocalHarmonicAnalysis.FlathNumberField (φK eA)
open AutomorphicRepresentationsGL (dK)

namespace FontaineMazurTheory.Automorphy.MeanSquare

section

variable {R : Type} [CommRing R] {n k : ℕ} (x : Matrix (Fin n) (Fin n) R) (y : Fin n → R) (i j : Fin n)

def affine : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i => Fin.lastCases (y i) (x i) j) i

@[simp] theorem affine₁₁ : affine x y i.castSucc j.castSucc = x i j := by simp [affine]
@[simp] theorem affine₁₂ : affine x y i.castSucc (.last n) = y i := by simp [affine]
@[simp] theorem affine₂₁ : affine x y (.last n) j.castSucc = 0 := by simp [affine]
@[simp] theorem affine₂₂ : affine x y (.last n) (.last n) = 1 := by simp [affine]

theorem affine_mul (x' : Matrix (Fin n) (Fin n) R) (y' : Fin n → R) : affine x y * affine x' y' = affine (x * x') (x *ᵥ y' + y) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [mul_apply, Fin.sum_univ_castSucc, mulVec, dotProduct]

@[simp] theorem affine_one : affine (1 : Matrix (Fin n) (Fin n) R) 0 = 1 := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [one_apply, (Fin.castSucc_ne_last _).symm]

theorem det_affine : (affine x y).det = x.det := by
  rw [det_succ_row _ (.last n), Fin.sum_univ_castSucc]
  simp [show (affine x y).submatrix Fin.castSucc Fin.castSucc = x by ext; simp]

def mirabolic (h : GL (Fin n) R) (y : Fin n → R) : GL (Fin (n + 1)) R :=
  ⟨affine h.val y, affine (h⁻¹).val (-((h⁻¹).val *ᵥ y)), by simp [affine_mul, mulVec_neg], by simp [affine_mul]⟩

variable {y} {h h' : GL (Fin n) R} {y' : Fin n → R}

@[simp] theorem val_mirabolic : (mirabolic h y).val = affine h.val y := rfl

theorem mirabolic_inv : (mirabolic h y)⁻¹ = mirabolic h⁻¹ (-((h⁻¹).val *ᵥ y)) := Units.ext rfl

theorem mirabolic_mul : mirabolic h y * mirabolic h' y' = mirabolic (h * h') (h.val *ᵥ y' + y) := Units.ext (affine_mul ..)

theorem mirabolic_inj (e : mirabolic h y = mirabolic h' y') : h = h' ∧ y = y' :=
  ⟨Units.ext (Matrix.ext fun i j => by simpa using congrArg (·.val i.castSucc j.castSucc) e),
    funext fun i => by simpa using congrArg (·.val i.castSucc (.last n)) e⟩

theorem map_mirabolic {S : Type} [CommRing S] (f : R →+* S) :
    GeneralLinearGroup.map f (mirabolic h y) = mirabolic (GeneralLinearGroup.map f h) fun i => f (y i) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

theorem superSum_affine : superSum (affine x y) = superSum x + lastRow 1 ⬝ᵥ y := by
  have (j : Fin n) : j.val ≠ n + 1 := by omega
  have e (j : Fin n) : n - 1 = j ↔ n = j + 1 := by omega
  simp [superSum, Fin.sum_univ_castSucc, Finset.sum_add_distrib, this, dotProduct, lastRow, one_apply, Fin.ext_iff, e]

theorem exists_eq_mirabolic {γ : GL (Fin (n + 1)) R} (hγ : ∀ a : Fin (n + 1), a < k → γ.val (.last n) a = 0) (X) :
    ∃ h y, γ * radical k X * γ⁻¹ = mirabolic h y := by
  have row : lastRow (γ * radical k X * γ⁻¹) = lastRow 1 := by
    have : lastRow γ ᵥ* cornerBlock k X = 0 := funext fun j => show ∑ a, lastRow γ a * cornerBlock k X a j = 0 from
     Finset.sum_eq_zero fun a _ => by
      by_cases ha : a < k
      · exact mul_eq_zero_of_left (hγ a ha) _
      · simp [cornerBlock, ha]
    rw [lastRow_mul, lastRow_mul, val_radical, vecMul_add, this, add_zero, vecMul_one, ← lastRow_mul, mul_inv_cancel]
  generalize γ * radical k X * γ⁻¹ = g at row
  have row (j) : g.val (.last n) j = affine 1 0 (.last n) j := affine_one (R := R) ▸ congrFun row j
  have e : g.val = affine (g.val.submatrix Fin.castSucc Fin.castSucc) fun i => g.val i.castSucc (.last n) := by
    ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [row, -affine_one]
  exact ⟨.mk'' _ (det_affine (R := R) .. ▸ e ▸ isUnits_det_units g), _, Units.ext e⟩

end

variable {K : Type} [Field K] [NumberField K] {n k N : ℕ} {h : G K n} {y : Fin n → Adele K} {γ : GL (Fin (n + 1)) K}

theorem exists_root (hk : 0 < k) (hγ : ∀ a : Fin (n + 1), a < k → γ.val (.last n) a = 0) (s : Adele K) :
    ∃ X x, rat K γ * radical k X = upper x * rat K γ ∧ superSum x = s := by
  obtain ⟨i, ⟨a, ha, ne⟩, top⟩ := Set.exists_max_image {i | ∃ a : Fin (n + 1), a < k ∧ γ.val i a ≠ 0} id (Set.toFinite _) <| by
    obtain ⟨i, hi⟩ := not_forall.1 (mt (det_eq_zero_of_column_eq_zero 0) γ.det_ne_zero)
    exact ⟨i, 0, hk, hi⟩
  obtain ⟨i, rfl⟩ := (Fin.exists_castSucc_eq (i := i)).2 fun e => ne (e ▸ hγ a ha)
  have zero (r b : Fin (n + 1)) (hr : i.succ ≤ r) (hb : b < k) : γ.val r b = 0 :=
    by_contra fun h => (top r ⟨b, hb, h⟩).not_gt (Fin.castSucc_lt_iff_succ_le.2 hr)
  let c := s * φK K (γ.val i.castSucc a)⁻¹
  let X (b l : Fin (n + 1)) := if b = a then c * φK K (γ.val i.succ l) else 0
  let x (r l : Fin (n + 1)) := if l = i.succ then c * φK K (γ.val r a) else 0
  refine ⟨X, x, Units.ext ?_, ?_⟩
  · have : cornerBlock k X = of X := Matrix.ext fun b l => ite_eq_left_iff.2 fun h =>
      (ite_eq_right_iff.2 fun e => by rw [zero _ l le_rfl (by omega), map_zero, mul_zero]).symm
    rw [Units.val_mul, Units.val_mul, val_radical, this, val_upper_of (x := x) fun r l h => ite_eq_right_iff.2 fun e => by
      rw [zero r a (e ▸ h) ha, map_zero, mul_zero], mul_add, add_mul, mul_one, one_mul, add_right_inj]
    refine Matrix.ext fun r l => ?_
    simp [mul_apply, X, x, rat]; ring
  · rw [superSum, Fintype.sum_eq_single i.castSucc, Fintype.sum_eq_single i.succ]
    · simp [x, c, mul_assoc, ← map_mul, ne]
    · exact fun l hl => by simp [x, hl]
    · exact fun r hr => Finset.sum_eq_zero fun l _ => ite_eq_right_iff.2 fun e => if_neg fun e' =>
        hr (Fin.ext (by simpa [e'] using e.symm))

theorem small_of_mirabolic {ε : ℝ} (lev : HasLevel N (mirabolic h y)) (le : displacement (mirabolic h y) ≤ ε) :
    HasLevel N h ∧ displacement h ≤ ε ∧ IsTiny N ε y := by
  have e₁ (i j : Fin n) : ((mirabolic h y).val - 1) i.castSucc j.castSucc = (h.val - 1) i j := by simp [one_apply]
  have e₂ (i : Fin n) : ((mirabolic h y).val - 1) i.castSucc (.last n) = y i := by simp
  refine ⟨⟨fun v i j => e₁ i j ▸ lev.le v _ _, fun v i j => ?_⟩, (archNorm_le_iff ((displacement_nonneg _).trans le)).2 fun i =>
    le_trans ?_ ((sum_le_archNorm _ i.castSucc).trans le), fun i => e₂ i ▸ ⟨fun v => lev.le v _ _, (le_archNorm ..).trans le⟩⟩
  · simpa only [mirabolic_inv, val_mirabolic, affine₁₁] using lev.inv v i.castSucc j.castSucc
  · simp only [Fin.sum_univ_castSucc, e₁, le_add_iff_nonneg_right, norm_nonneg]

theorem isMinor_of_hasShortOrbit (hN : 0 < N) (hk : 0 < k) (hγ : ∀ a : Fin (n + 1), a < k → γ.val (.last n) a = 0)
    (short : HasShortOrbit (N ^ 2) k ((rat K γ)⁻¹ * mirabolic h y)) : IsMinor N ((N : ℝ) ^ 4)⁻¹ h y := by
  choose S b e using exists_eq_mirabolic (γ := rat K γ) (k := k) fun a ha => by simp [rat, hγ a ha]
  have add (X Y) : S (X + Y) = S X * S Y ∧ b (X + Y) = (S X).val *ᵥ b Y + b X :=
    mirabolic_inj (by rw [← mirabolic_mul, ← e, ← e, ← e, radical_add]; group)
  let B (X) := (S X).val *ᵥ y + b X - y
  have lin (X Y) : B (X + Y) = B X + B Y := by
    have eq (X i) : B X i = ((rat K γ).val * cornerBlock k X * ((rat K γ)⁻¹ * mirabolic h y).val) i.castSucc (.last n) := by
      rw [← add_sub_cancel_left 1 (cornerBlock k X), ← val_radical, mul_sub, sub_mul, mul_one]
      simp only [← Units.val_mul, ← mul_assoc, e, mirabolic_mul, mul_inv_cancel, one_mul]
      simp [B]
    have : cornerBlock k (X + Y) = cornerBlock k X + cornerBlock k Y := Matrix.ext fun i j => by
      simp only [cornerBlock, Matrix.add_apply, of_apply]; split_ifs <;> simp
    funext i
    simp only [Pi.add_apply, eq, this, mul_add, add_mul, Matrix.add_apply]
  refine ⟨_, inferInstance, S, .mk' B lin, fun X Y => (add X Y).1, fun X Y => ?_, fun X => ?_, fun δ => ?_⟩
  · have := lin X Y
    simp only [AddMonoidHom.mk'_apply, B, add, Units.val_mul, mulVec_sub, mulVec_add, mulVec_mulVec] at this ⊢
    linear_combination this
  · obtain ⟨q, hq⟩ := short X
    have conj (Y) : ((rat K γ)⁻¹ * mirabolic h y)⁻¹ * radical k Y * ((rat K γ)⁻¹ * mirabolic h y) =
        mirabolic (h⁻¹ * S Y * h) ((h⁻¹).val *ᵥ B Y) := by
      trans (mirabolic h y)⁻¹ * (mirabolic (S Y) (b Y) * mirabolic h y)
      · rw [← e]; group
      · rw [mirabolic_inv, mirabolic_mul, mirabolic_mul, mul_assoc, ← sub_eq_add_neg, ← mulVec_sub]
    rw [conj, ← pow_mul] at hq
    obtain ⟨η, ξ, e'⟩ := exists_eq_mirabolic hγ (-q)
    have := congrArg (GeneralLinearGroup.map (φK K)) e'
    simp only [map_mul, map_inv, map_radical, map_mirabolic, Pi.neg_apply, map_neg] at this
    obtain ⟨h₁, h₂⟩ := mirabolic_inj ((e (-fun i j => φK K (q i j))).symm.trans this)
    refine ⟨_, small_of_mirabolic (hq.1.of_dvd (dvd_pow_self N (by simp))) ?_, η, ξ, ?_⟩
    · rw [← one_div ((N : ℝ) ^ 4), le_div_iff₀' (by positivity)]; exact mod_cast hq.2
    · simp only [sub_sub_cancel_left, AddMonoidHom.mk'_apply, B, h₁, h₂, add_sub_cancel, rat, and_self]
  · obtain ⟨s, hs⟩ := exists_psi_eq_neg_one K
    obtain ⟨X, x, eq, rfl⟩ := exists_root (γ := mirabolic δ 0 * γ) hk
      (fun a ha => by simp [mul_apply, Fin.sum_univ_castSucc, hγ a ha]) s
    have hδ : rat K (mirabolic δ 0) = mirabolic (rat K δ) 0 := (map_mirabolic _).trans (by simp only [Pi.zero_apply, map_zero]; rfl)
    have hx : upper x = mirabolic (rat K δ * S X * (rat K δ)⁻¹) ((rat K δ).val *ᵥ b X) := by
      trans mirabolic (rat K δ) 0 * mirabolic (S X) (b X) * (mirabolic (rat K δ) 0)⁻¹
      · rw [eq_mul_inv_of_mul_eq eq.symm, map_mul, hδ, ← e]; group
      · simp only [mirabolic_inv, mirabolic_mul, mulVec_zero, neg_zero, add_zero, zero_add]
    have mem : rat K δ * S X * (rat K δ)⁻¹ ∈ unipotent n (Adele K) := mem_unipotent.2 fun i j le => by
      simpa only [hx, val_mirabolic, affine₁₁, Fin.castSucc_inj] using mem_unipotent.1 (upper_mem x) i.castSucc j.castSucc le
    refine ⟨X, (rat K δ * S X * (rat K δ)⁻¹).val, by rw [upper_val mem]; group, ?_⟩
    have row := lastRow_unipotent_mul mem (rat K δ)
    rw [inv_mul_cancel_right] at row
    rw [← hs, ← superSum_upper x, hx, val_mirabolic, superSum_affine, AddChar.map_add_eq_mul]
    simp only [lastRowCharacter, AddMonoidHom.mk'_apply, B, dotProduct_sub, dotProduct_add, dotProduct_mulVec, ← lastRow_mul, row,
      add_sub_cancel_left, one_mul]

theorem exists_denominator_inv {ν : K} {Y : ℝ} (ne : ν ≠ 0) (int : ∀ v, ‖at_ v (φK K ν)‖ ≤ 1) (le : ‖(φK K ν).1‖ ≤ Y) (hY : 1 ≤ Y) :
    ∃ D > (0 : ℕ), D ≤ Y ^ dK K ∧ (∀ v, ‖at_ v (D • φK K ν⁻¹)‖ ≤ 1) ∧ ‖(φK K ν⁻¹).1‖ ≤ Y ^ dK K := by
  classical
  have fin (v : Place K) (x : K) : ‖at_ v (φK K x)‖ ≤ 1 ↔ v.valuation K x ≤ 1 :=
    Valued.toNormedField.norm_le_one_iff.trans (v.valuedAdicCompletion_eq_valuation' x ▸ Iff.rfl)
  have inf (x : K) {c : ℝ} (hc : 0 ≤ c) : ‖(φK K x).1‖ ≤ c ↔ ∀ w : InfinitePlace K, w x ≤ c := by
    have re (w : AutomorphicRepresentationsGL.RP K) : ‖(φK K x).1.1 w‖ = w.1 x := InfinitePlace.norm_embedding_of_isReal w.2 x
    have co (w : AutomorphicRepresentationsGL.CP K) : ‖(φK K x).1.2 w‖ = w.1 x := w.1.norm_embedding_eq x
    simp only [norm_prod_le_iff, pi_norm_le_iff_of_nonneg hc, re, co]
    exact ⟨fun h w => w.isReal_or_isComplex.elim (h.1 ⟨w, ·⟩) (h.2 ⟨w, ·⟩), fun h => ⟨(h ·), (h ·)⟩⟩
  rw [inf _ (by positivity)] at le
  obtain ⟨x, hx⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K ν fun v => (fin v ν).1 (int v)
  have deg : dK K = Fintype.card (K →+* ℂ) := by
    rw [Embeddings.card, ← InfinitePlace.card_add_two_mul_card_eq_rank]
    simp only [dK, InfinitePlace.nrRealPlaces, InfinitePlace.nrComplexPlaces, ← Nat.card_eq_fintype_card]
  have norm : (Ideal.absNorm (.span {x}) : ℝ) = ∏ φ : K →+* ℂ, InfinitePlace.mk φ ν := by
    rw [← Finset.prod_fiberwise' _ InfinitePlace.mk (· ν)]
    simp only [Finset.prod_const, InfinitePlace.card_filter_mk_eq, InfinitePlace.prod_eq_abs_norm]
    rw [← hx, ← RingOfIntegers.coe_eq_algebraMap, ← Algebra.coe_norm_int]; simp
  have pos : 0 < Ideal.absNorm (.span {x}) :=
    Nat.cast_pos.1 (norm ▸ Finset.prod_pos fun φ _ => InfinitePlace.pos_iff.2 ne)
  have bound (s : Finset (K →+* ℂ)) : ∏ φ ∈ s, InfinitePlace.mk φ ν ≤ Y ^ dK K :=
    (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg ..) fun _ _ => le _).trans
      (by rw [Finset.prod_const, deg]; exact pow_le_pow_right₀ hY s.card_le_univ)
  refine ⟨_, pos, norm ▸ bound _, fun v => ?_, (inf _ (by positivity)).2 fun w => le_trans ?_ (bound (.erase .univ w.embedding))⟩
  · obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (.span {x}))
    rw [← map_nsmul, fin, nsmul_eq_mul, ← map_natCast (algebraMap (𝓞 K) K), ← hz, map_mul (algebraMap _ K), hx,
      mul_inv_cancel_right₀ ne]
    exact v.valuation_le_one z
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w.embedding), InfinitePlace.mk_embedding] at norm
    rw [map_inv₀, inv_le_iff_one_le_mul₀' (InfinitePlace.pos_iff.2 ne), ← norm]
    exact mod_cast pos

def IsMajor (R : ℝ) (h : G K n) (y : Fin n → Adele K) : Prop :=
  ∃ D > (0 : ℕ), D ≤ R ∧ ∃ ξ : Fin n → K, VectorLE D R ((h⁻¹).val *ᵥ (y + fun i => φK K (ξ i)))

theorem isMajor_of_column {Y : ℝ} (hY : 1 ≤ Y) {ξ : Fin (n + 1) → K} (ne : ξ (.last n) ≠ 0)
    (small : VectorLE 1 Y (((mirabolic h y)⁻¹).val *ᵥ fun i => φK K (ξ i))) : IsMajor (Y ^ (2 * dK K)) h y := by
  set c := ((mirabolic h y)⁻¹).val *ᵥ fun i => φK K (ξ i) with hc
  rw [mirabolic_inv] at hc
  simp only [VectorLE, one_smul] at small
  have last : c (.last n) = φK K (ξ (.last n)) := by simp [hc, mulVec, dotProduct, Fin.sum_univ_castSucc]
  obtain ⟨D, pos, le, int, le'⟩ := exists_denominator_inv ne (last ▸ (small _).1) (last ▸ (small _).2) hY
  refine ⟨D, pos, le.trans (pow_le_pow_right₀ hY (by omega)), fun i => -((ξ (.last n))⁻¹ * ξ i.castSucc), fun i => ?_⟩
  have e : ((h⁻¹).val *ᵥ (y + fun i => φK K (-((ξ (.last n))⁻¹ * ξ i.castSucc)))) i = φK K (ξ (.last n))⁻¹ * -c i.castSucc := by
    have : φK K (ξ (.last n))⁻¹ * φK K (ξ (.last n)) = 1 := by rw [← map_mul, inv_mul_cancel₀ ne, map_one]
    simp only [hc, val_mirabolic, mulVec, dotProduct, Fin.sum_univ_castSucc, affine₁₁, affine₁₂, Pi.neg_apply, Pi.add_apply,
      ← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, map_neg, map_mul]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (-((h⁻¹).val i j * y j)) * this
  rw [e, two_mul, pow_add]
  refine ⟨fun v => ?_, norm_mul_le_of_le le' ((norm_neg _).trans_le ((small _).2.trans
    (le_self_pow₀ hY (Nat.one_le_iff_ne_zero.1 (mod_cast Geometry.one_le_fieldDegree K)))))⟩
  rw [← smul_mul_assoc, map_mul, norm_mul, map_neg, norm_neg]
  exact mul_le_one₀ (int v) (norm_nonneg _) ((small _).1 v)

variable (K n) in
theorem exists_minor_or_major : ∃ C : ℕ, ∀ᶠ N : ℕ in divisible, ∀ (h : G K n) y (s : ℝ), 0 ≤ s → degree h ≤ (n + 1) * s →
    IsMinor N ((N : ℝ) ^ 4)⁻¹ h y ∨ IsMajor (exp (2 * s + C * log N)) h y := by
  refine ⟨(36 * n + 4) * dK K, ?_⟩
  filter_upwards [eventually_reduced K (n + 1), eventually_ge_nat 1,
    (tendsto_pow_divisible two_ne_zero).eventually (eventually_hasShortOrbit K (n + 1))] with N red pos short h y s s0 deg
  have d1 := Geometry.one_le_fieldDegree (K := K)
  obtain ⟨γ, κ, hκ, e⟩ := red (mirabolic h y)
  have mono := monotone_slopes (mirabolic h y)
  have sum := (sum_slopes (mirabolic h y)).trans (degree_congr (h := h) (det_affine ..))
  generalize slopes (mirabolic h y) = t at e mono sum
  set Δ : ℝ := 9 * dK K * log (N ^ 2 : ℕ) with hΔ
  have Δ0 : 0 ≤ Δ := by positivity
  obtain ⟨i, hi, top⟩ := Set.exists_max_image {i | t i ≤ s + i * Δ} id (Set.toFinite _) ⟨0, by
    have := (Finset.sum_le_sum fun i _ => mono i.zero_le).trans (sum.trans_le deg)
    simpa [n.cast_add_one_pos] using this⟩
  have gap : HasGap Δ (i + 1) t := fun a b ha hb => by
    have h1 : s + b * Δ < t b := not_le.1 fun k => (top b k).not_gt hb
    have h2 : (i + 1 : ℝ) ≤ b := mod_cast hb
    nlinarith [(mono (show a ≤ i by omega)).trans hi]
  by_cases! hγ : ∀ a : Fin (n + 1), a.val < i + 1 → (γ⁻¹).val (.last n) a = 0
  · refine .inl (isMinor_of_hasShortOrbit pos i.val.succ_pos hγ ?_)
    rw [map_inv, inv_inv, e]
    exact short _ t gap κ (ball_mono (dvd_pow_self N two_ne_zero) (by positivity) hκ)
  obtain ⟨a, ha, ne⟩ := hγ
  have ta : t a ≤ s + n * Δ := ((mono (show a ≤ i by omega)).trans hi).trans (by gcongr; omega)
  right
  convert isMajor_of_column (h := h) (y := y) (Y := exp (log N + (log N + (s + n * Δ) / dK K)))
    (ξ := fun r => N • (γ⁻¹).val r a) (one_le_exp (by positivity)) (smul_ne_zero (by omega) ne) fun r => ?_ using 1
  · rw [← exp_nat_mul, hΔ]; congr 1; push_cast; rw [log_pow]; field_simp; ring
  have eq : (((mirabolic h y)⁻¹).val *ᵥ fun r => φK K (N • (γ⁻¹).val r a)) r = N • ((κ⁻¹).val r a * eA (t a / dK K)) := by
    have := congrArg (fun g => (g⁻¹).val r a) e
    simp only [_root_.mul_inv_rev, ← lines_neg, Units.val_mul, lines_val, mul_diagonal, Pi.neg_apply, neg_neg] at this
    simp only [← this, mulVec, dotProduct, map_nsmul, mul_smul_comm, ← Finset.smul_sum]; rfl
  rw [eq, one_smul, exp_add, exp_add, exp_log (by positivity)]
  refine ⟨fun v => ?_, norm_nsmul_le.trans (mul_le_mul_of_nonneg_left (norm_mul_le_of_le ((le_archNorm ..).trans hκ.2.2)
    (by rw [Geometry.norm_expIdele]; gcongr)) N.cast_nonneg)⟩
  rw [← smul_mul_assoc, map_mul, Geometry.finiteComponent_expIdele, mul_one]
  exact hκ.2.1 v r a

end FontaineMazurTheory.Automorphy.MeanSquare
