import Gln.GaussianModel.SteinbergForms.Local.IdentityPrinciple
import Gln.GaussianModel.SteinbergForms.Local.Kummer.Defs
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Matrix

noncomputable section
namespace SteinbergForms.Local
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Set Theta Function MeasureTheory
open scoped Topology MatrixGroups Matrix
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {n : ℕ}

theorem ae_lt_of_mean (μ : Measure ℤ_[ℓ]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : ℤ_[ℓ] → ℝ} (b : BddAbove (range f)) {s x} (l : s < f x)
    (ms : MeasurableSet {t | f t ≤ s}) (h : ∀ x B, (∀ m, ∃ c : Fin (ℓ ^ m) → ℤ_[ℓ], ∑ q, f (q.1 + ℓ ^ m * c q) ≤ (ℓ ^ m : ℕ) * B) → f x ≤ B) : ∀ᵐ t ∂μ, s < f t := by
  let g (t) := iSup f - {t | f t ≤ s}.indicator (fun _ => iSup f - s) t
  have i := (integrable_const (μ := μ) (iSup f - s)).indicator ms
  have I : Integrable g μ := (integrable_const _).sub i
  have : iSup f ≤ ∫ t, g t ∂μ := ciSup_le fun x => h x _ fun m => by
    obtain ⟨t, o⟩ := exists_le_integral (integrable_finsetSum .univ fun (q : Fin (ℓ ^ m)) _ => I.comp_add_left (q.1 : ℤ_[ℓ]))
    obtain ⟨d, e⟩ := Ideal.mem_span_singleton.1 (t.appr_spec m)
    let a : Fin (ℓ ^ m) := ⟨_, t.appr_lt m⟩
    refine ⟨fun q => d + (((q - a).1 + a) / ℓ ^ m : ℕ), ?_⟩
    simp only [integral_finsetSum _ fun (q : Fin (ℓ ^ m)) _ => I.comp_add_left (q.1 : ℤ_[ℓ]), integral_add_left_eq_self, Fin.sum_const, nsmul_eq_mul] at o
    rw [← Equiv.sum_comp (.addRight a)]
    refine (Finset.sum_le_sum fun q _ => le_of_eq_of_le (b := f (q.1 + t)) (congrArg f ?_) ?_).trans o
    · have := congr(($(Nat.mod_add_div (q.1 + t.appr m) (ℓ ^ m)) : ℤ_[ℓ]))
      simp only [Equiv.coe_addRight, add_sub_cancel_right, Fin.val_add, a, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at this ⊢; linear_combination this - e
    · by_cases k : f (q.1 + t) ≤ s <;> simp [g, k, le_ciSup b]
  rw [integral_sub (integrable_const _) i, integral_indicator_const _ ms, integral_const, probReal_univ, one_smul, le_sub_self_iff] at this
  simpa [ae_iff, ← measureReal_eq_zero_iff] using (nonpos_of_mul_nonpos_left this (sub_pos.2 (l.trans_le (le_ciSup b x)))).antisymm measureReal_nonneg

namespace Sections
variable {σ : Scale} {H Δ A ι : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]}
  (𝒮 : Sections σ A toH mat) {k K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : Test k ι A) (Y : Fin T.m → K.Sub Unit) (g : ι → H)
  {B : ι → GL (Fin n) ℚ_[ℓ]} {r : ι → ℝ} {α : Fin n → ℚ_[ℓ]} {j : Fin n} {s : ℝ} [Finite ι] (big : ∀ l, 1 ≤ r l)
include big

theorem farRank_smul (z : α ≠ 0) {c : ℚ_[ℓ]} (p : c ≠ 0) : 𝒮.farRank T Y g B r (c • α) = 𝒮.farRank T Y g B r α := by
  obtain ⟨j, -⟩ := ne_iff.1 z
  choose E h using fun l => exists_adapted j z (B l)
  rw [𝒮.farRank_eq T Y g big z h, 𝒮.farRank_eq T Y g big (smul_ne_zero p z) fun l => (h l).smul p]

theorem farRank_le_mean {v : Fin n → ℚ_[ℓ]} (a1 : α j = 1) (v0 : v j = 0) (x : ℤ_[ℓ])
    (h : ∀ m, ∃ c : Fin (ℓ ^ m) → ℤ_[ℓ], ∑ q, 𝒮.farRank T Y g B r (α + ((q.1 + ℓ ^ m * c q : ℤ_[ℓ]) : ℚ_[ℓ]) • v) ≤ (ℓ ^ m : ℕ) * s) :
    𝒮.farRank T Y g B r (α + (x : ℚ_[ℓ]) • v) ≤ s := le_of_forall_pos_le_add fun ε p => by
  have q : 0 < ε / 3 := by positivity
  obtain ⟨c, o⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (max ‖α‖ ‖(ℓ : ℚ_[ℓ])⁻¹ • v‖)
  rw [max_lt_iff] at o
  have cz := norm_pos_iff.1 ((norm_nonneg _).trans_lt o.1)
  have inn {u : Fin n → ℚ_[ℓ]} (l : ‖u‖ < ‖c‖) (i) : ‖algebraMap _ Cl (u i / c)‖ ≤ 1 := by
    rw [norm_algebraMap', norm_div]; exact div_le_one_of_le₀ ((norm_le_pi_norm u i).trans l.le) (norm_nonneg _)
  let w (y : Cl) (i) := algebraMap _ Cl (α i / c) + y * algebraMap _ Cl (((ℓ : ℚ_[ℓ])⁻¹ • v) i / c)
  have W {y : Cl} (l : ‖y‖ ≤ 1) (i) : ‖w y i‖ ≤ 1 := add_le (inn o.1 i) (by grw [norm_mul, l, inn o.2, one_mul])
  have l1 : ‖(ℓ : Cl)‖ < 1 := (norm_p Cl).trans_lt inv_p_lt
  have L := Lengths.line_lt (w := 0) (by simp) l1
  have E (b : ℚ_[ℓ]) : 𝒮.farRank T Y g B r (α + b • v) = 𝒮.rank T Y g fun l => dirTube (B l) (update (fun i => algebraMap _ _ c * toC (w (0 + b • (ℓ : Cl)) i)) j 1) (r l) := by
    have e : (α + b • v) j = 1 := by simp [a1, v0]
    rw [𝒮.farRank_chart T Y g big (j := j) (by simp [e]), e, inv_one, one_smul, ← update_eq ((α + b • v) · / c) e fun _ _ => mul_div_cancel₀ _ cz]
    congr! 6 with _ i; simp [w, Algebra.smul_def]; have := NeZero.ne (ℓ : Cl); field_simp
  obtain ⟨δ, d, Had⟩ := Lengths.hadamard_line K (σ := σ) (w := 0) (L x) (by simp) l1 (NeZero.ne _) q
  obtain ⟨C, R, C0⟩ := ((eventually_all.2 fun l => 𝒮.readableOn_dir (B l) j (algebraMap _ _ c) (big l)).and (eventually_ge_atTop 0)).exists
  obtain ⟨M, η, sl, up, lo⟩ := exists_models T Y g R C0
  obtain ⟨m, up, lo⟩ := ((up _ q).and (lo _ (W (L x).le) δ d.1 _ ((sub_lt_self _ q).trans_eq (E x)))).exists
  obtain ⟨D, l, sl⟩ := sl m
  choose u a I _ e using fun i => (sl (T.factor i) (T.site i, T.order i - η m)).2
  let P (i) : PolyMat σ _ _ _ := onFactor (fun b x => Fin (𝒮.dim (g (T.label b)) (T.degree b) (M m b).level x)) (T.factor i) (a i)
  have ev (y i) : (M m).mats y (η m) i = (P i).eval (y ·.1) := by simp only [P, PolyMat.eval_onFactor, Model.mats, tensor, e]
  obtain ⟨𝕜, I⟩ := (eventually_all.2 fun i => PolyMat.IsInt.eventually (a := P i) (I i).onFactor).exists
  have mem (b : ℚ_[ℓ]) : 0 + b • (ℓ : Cl) ∈ 𝕜 := add_mem (zero_mem _) (𝕜.field.smul_mem (natCast_mem ..))
  have F (i t b b') : ∃ F : Polynomial 𝕜.int, ∀ y : 𝕜.int, (F.eval y).1 = (M m).mats (w y) (η m) i t b b' := by
    refine ⟨∑ d ∈ (P i t b b').support, .C ⟨_, I i t b b' d⟩ * ∏ e ∈ d.support,
      (.C ⟨_, 𝕜.algebraMap_mem _, inn o.1 e⟩ + .X * .C ⟨_, 𝕜.algebraMap_mem _, inn o.2 e⟩) ^ d e, fun y => ?_⟩
    rw [ev]; simp only [PolyMat.eval, Matrix.map_apply, MvPolynomial.eval_eq, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; push_cast [w]; rfl
  have St (b : ℤ_[ℓ]) {θ : ℝ} (p : 0 < θ) (k : θ ≤ m + 1) := Lengths.steady_of_slow Y (𝕜 := 𝕜) (a := fun y => (M m).mats (w y) (η m)) (l := 𝓝[𝕜] (0 + (b : ℚ_[ℓ]) • (ℓ : Cl)))
    (fun i => ((Model.slowAt sl (W (L b).le) (fun i => (continuous_apply i).tendsto _) _ i).mono (k.trans l)).comp
      (((by fun_prop : Continuous w).tendsto _).mono_left nhdsWithin_le_nhds)) (pure_le_nhdsWithin (mem b))
    (eventually_nhdsWithin_iff.2 (((continuous_norm.tendsto _).eventually_le_const (L b)).mono fun y h k i t b b' =>
      (F i t b b').elim fun F e => (congrArg (· ∈ 𝕜.int) (e ⟨y, k, h⟩)).mp (F.eval _).2)) p
  have m0 := m.cast_add_one_pos (α := ℝ)
  have := Had (B := s + ε / 3) (f := fun b => 𝒮.farRank T Y g B r (α + (b : ℚ_[ℓ]) • v) + ε / 3) (mem x) (zero_mem _) (natCast_mem ..) m0 F
    (St x (mul_pos d.1 m0) (mul_le_of_le_one_left m0.le d.2)) (fun b => ⟨_, (up _ (W (L b).le)).trans_eq (by rw [E]), St b m0 le_rfl⟩)
    fun t => (h t).imp fun _ k => by rw [Finset.sum_add_distrib, Fin.sum_const, nsmul_eq_mul]; linarith
  linarith [lo.trans this]

theorem ae_farRank [MeasurableSpace SL(n, ℚ_[ℓ])] [BorelSpace SL(n, ℚ_[ℓ])] (μ : Measure SL(n, ℚ_[ℓ])) [μ.IsHaarMeasure] (o) (z : α ≠ 0) (h : s < 𝒮.farRank T Y g B r α) :
    ∀ᵐ x ∂μ, s < 𝒮.farRank T Y g B r (x.1 · o) := by
  borelize ℚ_[ℓ]
  have : SecondCountableTopology SL(n, ℚ_[ℓ]) := inferInstanceAs (SecondCountableTopology {_x : Fin n → Fin n → ℚ_[ℓ] // _})
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℚ_[ℓ]) := inferInstanceAs (LocallyCompactSpace (_ → _))
  have : LocallyCompactSpace SL(n, ℚ_[ℓ]) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  have cv : Continuous fun t : ℤ_[ℓ] => (t : ℚ_[ℓ]) := continuous_subtype_val
  have cs : Continuous fun x : SL(n, ℚ_[ℓ]) => x.1 := continuous_subtype_val
  let G := {α | α ≠ 0 ∧ s < 𝒮.farRank T Y g B r α}
  have O : IsOpen G := 𝒮.isOpen_farRank T Y g big s
  have cone {α} (m : α ∈ G) {c : ℚ_[ℓ]} (p : c ≠ 0) : c • α ∈ G := ⟨smul_ne_zero p m.1, m.2.trans_eq (𝒮.farRank_smul T Y g big m.1 p).symm⟩
  obtain ⟨j, α, a1, m⟩ : ∃ j α, α j = 1 ∧ α ∈ G := (ne_iff.1 z).imp fun j p => ⟨(α j)⁻¹ • α, inv_mul_cancel₀ p, cone ⟨z, h⟩ (inv_ne_zero p)⟩
  let τ : Measure ℤ_[ℓ] := .addHaarMeasure ⊤
  have : IsProbabilityMeasure τ := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  let ν : Measure (Fin n → ℚ_[ℓ]) := .pi fun _ => .addHaar
  have line {v : Fin n → ℚ_[ℓ]} (v0 : v j = 0) : ∀ᵐ t : ℤ_[ℓ] ∂τ, α + (t : ℚ_[ℓ]) • v ∈ G := by
    have ne (t : ℚ_[ℓ]) : α + t • v ≠ 0 := ne_iff.2 ⟨j, by simp [a1, v0]⟩
    refine (ae_lt_of_mean τ (f := fun t => 𝒮.farRank T Y g B r (α + (t : ℚ_[ℓ]) • v)) (s := s) (x := 0) ⟨1, forall_mem_range.2 fun t => ?_⟩ (by simpa using m.2) ?_
      fun x _ => 𝒮.farRank_le_mean T Y g big a1 v0 x).mono fun t l => ⟨ne t, l⟩
    · unfold farRank; split; exacts [(rank_mem ..).2, zero_le_one]
    · simpa [G, ne, compl_ofPred] using (O.preimage (f := fun t : ℤ_[ℓ] => α + (t : ℚ_[ℓ]) • v) ((cv.smul continuous_const).const_add α)).measurableSet.compl
  have lin (f : (Fin n → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin n → ℚ_[ℓ]) (i : Injective f) {P : _ → Prop} (h : ∀ᵐ v ∂ν, P v) : ∀ᵐ v ∂ν, P (f v) :=
    let e := (LinearEquiv.ofInjectiveEndo f i).toContinuousLinearEquiv
    ae_of_ae_map (f := e) e.continuous.aemeasurable (Measure.absolutelyContinuous_isAddHaarMeasure _ ν h)
  let L (t : ℚ_[ℓ]) : (Fin n → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin n → ℚ_[ℓ] := (1 - t) • (LinearMap.proj j).smulRight α + t • .id
  have La (t v) : L t v = (1 - t) • v j • α + t • v := rfl
  have : ∀ᵐ t : ℤ_[ℓ] ∂τ, ∀ᵐ v ∂ν, L t v ∈ G := by
    refine (Measure.ae_ae_comm (p := fun (t : ℤ_[ℓ]) v => L t v ∈ G) (O.preimage (f := fun p : ℤ_[ℓ] × _ => L p.1 p.2) (by simp only [La]; fun_prop)).measurableSet).2 ?_
    filter_upwards [Measure.ae_eval_ne (fun _ => Measure.addHaar) j (0 : ℚ_[ℓ])] with v p
    filter_upwards [line (v := (v j)⁻¹ • v - α) (by simp [p, a1])] with t m
    convert cone m p using 1; rw [La]; match_scalars <;> field_simp; ring
  obtain ⟨t, H, p⟩ := (Measure.dense_of_ae this).exists_mem_open (isOpen_ne (x := 0)) ⟨1, one_ne_zero⟩
  replace p : (t : ℚ_[ℓ]) ≠ 0 := PadicInt.coe_ne_zero.2 p
  have inv : LeftInverse (L t) (L (t : ℚ_[ℓ])⁻¹) := fun v => by simp only [La, Pi.add_apply, Pi.smul_apply, a1, smul_eq_mul]; match_scalars <;> field_simp; ring
  replace H : ∀ᵐ v ∂ν, v ∈ G := by simpa only [inv _] using lin _ inv.injective H
  obtain ⟨v, E, p, -⟩ := (((Measure.ae_ae_comm (μ := μ) (p := fun x v => x.1 *ᵥ v ∈ G)
    (O.preimage ((cs.comp continuous_fst).matrix_mulVec continuous_snd)).measurableSet).1
      (.of_forall fun x => lin x.1.mulVecLin (Matrix.mulVec_injective_iff_isUnit.2 x.toGL.isUnit) H)).and H).exists
  obtain ⟨u, -, c, c0, e⟩ := exists_integral o 1 p
  let y : SL(n, ℚ_[ℓ]) := ⟨u.1 * .diagonal (update 1 o u.1.det⁻¹), by simp [Finset.prod_update_of_mem, u.det_ne_zero]⟩
  filter_upwards [(quasiMeasurePreserving_mul_right μ y⁻¹).ae E] with x m
  obtain ⟨x, rfl⟩ := mul_right_surjective y x
  rw [mul_inv_cancel_right] at m
  refine (cone m (inv_ne_zero (mul_ne_zero c0 u.det_ne_zero))).2.trans_eq (congrArg _ (funext fun i => ?_))
  change _ = (x.1 * (u.1 * Matrix.diagonal (update 1 o u.1.det⁻¹)) :) i o
  rw [← Matrix.mul_assoc, Matrix.mul_diagonal]; simp [Matrix.mulVec, dotProduct, e, Matrix.mul_apply, mul_left_comm _ c, ← Finset.mul_sum]; field_simp

end Sections
end SteinbergForms.Local
