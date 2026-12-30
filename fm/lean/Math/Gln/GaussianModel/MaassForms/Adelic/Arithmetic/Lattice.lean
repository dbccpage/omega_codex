import Gln.GaussianModel.MaassForms.Adelic.Arithmetic.Level
import Gln.GaussianModel.MaassForms.Adelic.Arithmetic.ProjectiveLine

noncomputable section
namespace Maass.Adelic
open Filter Topology Matrix Set
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime] {M M' B C p : ℕ}

theorem rat_mem_Γv {γ : RationalGLUnitDet ℓ} {n} : rat γ ∈ Γv ℓ n ↔ γ ∈ stab ℓ n := by
  refine ⟨fun ⟨δ, h, e⟩ => ?_, fun h => ⟨γ, h, rfl⟩⟩
  obtain ⟨q, e⟩ := rat_eq_rat.1 e.symm
  have : ‖(q : ℚ_[ℓ])‖ ^ 2 = 1 := by simpa [e, mem_rationalGLUnitDet.1 δ.2] using mem_rationalGLUnitDet.1 γ.2
  rw [pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
  simpa [stab, e, this] using h

theorem Γe_eq : Γe ℓ = Γv ℓ 0 ⊓ Γv ℓ 1 :=
  (Subgroup.map_inf_le ..).antisymm fun _ ⟨⟨γ, a, e⟩, b⟩ => ⟨γ, ⟨a, rat_mem_Γv.1 (e ▸ b)⟩, e⟩
theorem Γe_le (odd : Bool) : Γe ℓ ≤ Γv ℓ odd.toInt := by cases odd <;> simp [Γe_eq]

theorem rat_mem_Γe_even {γ} (h : γ ∈ stab ℓ 0) : rat γ ∈ Γe ℓ ↔ ‖(γ.1.1 1 0 : ℚ_[ℓ])‖ < 1 := by
  rw [Γe_eq, Subgroup.mem_inf, rat_mem_Γv, rat_mem_Γv, and_iff_right h, ← norm_div_prime_le_one]
  refine ⟨fun k => by simpa using k.2.2.1, fun k => ⟨h.1, ?_, by simpa using k, h.2.2.2⟩⟩
  rw [zpow_one, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) Padic.norm_p_lt_one.le).trans (by simpa using h.2.1)

theorem rat_mem_Γe_odd {γ} (h : γ ∈ stab ℓ 1) : rat γ ∈ Γe ℓ ↔ ‖(ℓ * γ.1.1 0 1 : ℚ_[ℓ])‖ < 1 := by
  rw [Γe_eq, Subgroup.mem_inf, rat_mem_Γv, rat_mem_Γv, and_iff_left h, ← norm_div_prime_le_one, mul_div_cancel_left₀ _ (NeZero.ne _)]
  refine ⟨fun k => by simpa using k.2.1, fun k => ⟨h.1, by simpa using k, ?_, h.2.2.2⟩⟩
  exact (norm_div_prime_le_one.1 (by simpa using h.2.2.1)).le

theorem intSLToRationalGL_mem_stab (γ) : intSLToRationalGL γ ∈ stab ℓ 0 := by simp [stab, Padic.norm_int_le_one]
theorem rat_int_mem_Γe {γ : SL(2, ℤ)} : rat (intSLToRationalGL γ) ∈ Γe ℓ ↔ (ℓ : ℤ) ∣ γ 1 0 := by simp [rat_mem_Γe_even (intSLToRationalGL_mem_stab γ)]

theorem real_mul_fin_mem_Γv {r} {u : SL(2, Af ℓ)} (h : u.1 ∈ order ℓ 1 1) : real r * fin u ∈ Γv ℓ 0 ↔
    ∃ γ : SL(2, ℤ), r = γ.map (Int.castRingHom ℝ) ∧ fin u = fin (γ.map (Int.castRingHom _)) := by
  refine ⟨fun m => ?_, fun ⟨γ, a, b⟩ => ⟨_, intSLToRationalGL_mem_stab γ, by rw [a, b, rat_int]⟩⟩
  obtain ⟨δ, e⟩ : ∃ δ, real r * fin u = rat (slToRationalGL δ) := have ⟨γ, _, e⟩ := m; e ▸ rat_mem_range.1 ⟨_, (e.trans (real_mul_fin ..)).symm⟩
  rw [e, rat_mem_Γv] at m
  obtain ⟨⟨c, a⟩, z, b⟩ := ((isCls_real_mul_fin r u).eq_iff (isCls_rat _)).1 e
  replace h := b ▸ smul_mem_order (mem_Zhat_of_sq (sq_eq_one_of_SL (g := δ.map (algebraMap ℚ _)) b)) h
  have : ∀ i j, ∃ n : ℤ, δ i j = n := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨exists_int m.1 h.1, exists_int (by simpa using m.2.1) h.2.1⟩, exists_int (by simpa using m.2.2.1) h.2.2.1, exists_int m.2.2.2 h.2.2.2⟩
  choose n k using this
  obtain ⟨γ, k⟩ : ∃ γ : SL(2, ℤ), ∀ i j, δ i j = γ i j := ⟨⟨.of n, by rw [det_fin_two]; qify; simpa [k] using det_entries δ⟩, k⟩
  have f : fin u = fin (γ.map (Int.castRingHom _)) := ((isCls_fin _).eq_iff (isCls_fin _)).2 ⟨⟨1, by simp⟩, z, b ▸ by ext; simp [k]⟩
  have s : (γ.map (Int.castRingHom ℝ)).1 = c • r.1 := a ▸ by ext; simp [k]
  obtain rfl | rfl := sq_eq_one_iff.1 (sq_eq_one_of_SL s)
  · exact ⟨γ, Subtype.ext (by rw [s, one_smul]), f⟩
  · refine ⟨-γ, ?_, f.trans (((isCls_fin _).eq_iff (isCls_fin _)).2 ⟨⟨1, by simp⟩, -1, by ext; simp⟩)⟩
    ext i j; simpa using congr(-$s i j).symm

theorem eventually_Γv (n) : ∀ᶠ g in 𝓝 1, g ∈ Γv ℓ n → g = 1 := by
  have k (a b c : ℚ) : ∀ᶠ x : AdelicGLRationalDet ℓ in 𝓝 1, ∀ γ : RationalGLUnitDet ℓ, rat γ = cls x → ∀ q, q = a * γ.1.1 0 1 + b * γ.1.1 1 0 + c * (γ.1.1 1 1 - γ.1.1 0 0) →
      ‖(q : ℚ_[ℓ])‖ ≤ 1 → q = 0 := by
    let ι := algebraMap ℚ (𝔸 ℓ)
    let f (x : Matrix (Fin 2) (Fin 2) (𝔸 ℓ)) := (ι a * x 0 1 + ι b * x 1 0 + ι c * (x 1 1 - x 0 0)) ^ 2
    have t : Tendsto (fun x : AdelicGLRationalDet ℓ => f x.1.1) (𝓝 1) (𝓝 0) :=
      ((by fun_prop : Continuous f).comp (Units.continuous_val.comp continuous_subtype_val)).tendsto' _ _ (by simp [f])
    filter_upwards [t.eventually eventually_eq_zero, (continuous_subtype_val.tendsto (1 : AdelicGLRationalDet ℓ)).eventually eventually_det_eq_one] with x h d γ e q s l
    obtain ⟨z, e⟩ := cls_eq_cls.1 e
    have d : z ^ 2 * ι γ.1.1.det = 1 := by rw [← d x.2, e, det_smul, RingHom.map_det]; rfl
    have w : ι (q ^ 2 / γ.1.1.det) * ι γ.1.1.det = ι q ^ 2 := by rw [← map_mul, div_mul_cancel₀ _ γ.1.det_ne_zero, map_pow]
    have v : f x.1.1 = z ^ 2 * ι q ^ 2 := by
      simp only [f, e, s, map_add, map_mul, map_sub, Matrix.smul_apply, coe_rationalToAdelicGL, coe_rationalAdelicGL, map_apply, smul_eq_mul, ι]; ring
    refine sq_eq_zero_iff.1 ((div_eq_zero_iff.1 ?_).resolve_right γ.1.det_ne_zero)
    exact h (q ^ 2 / γ.1.1.det) (by simpa [mem_rationalGLUnitDet.1 γ.2]) (by rw [v, ← w, mul_left_comm, d, mul_one])
  rw [← (cls (ℓ := ℓ)).map_one, ← isOpenQuotientMap_cls.map_nhds_eq, eventually_map]
  filter_upwards [k (ℓ ^ n) 0 0, k 0 (ℓ ^ n)⁻¹ 0, k 0 0 1] with x a b c ⟨γ, m, e⟩
  have z : (ℓ ^ n : ℚ) ≠ 0 := zpow_ne_zero _ (NeZero.ne _)
  have a := a γ e (ℓ ^ n * γ.1.1 0 1) (by ring) (by push_cast; exact m.2.1)
  have b := b γ e (γ.1.1 1 0 / ℓ ^ n) (by ring) (by push_cast; exact m.2.2.1)
  have c := c γ e (γ.1.1 1 1 - γ.1.1 0 0) (by ring) (by push_cast; exact (PadicInt.subring ℓ).sub_mem m.2.2.2 m.1)
  exact e ▸ rat_eq_one.2 ⟨γ.1.1 0 0, by simpa [← Matrix.ext_iff, z, sub_eq_zero] using And.intro a (And.intro b c)⟩

@[instance] theorem discrete_Γv (n) : DiscreteTopology (Γv ℓ n) := discreteTopology_of_isOpen_singleton_one <| isOpen_iff_mem_nhds.2 <| by
  rintro _ rfl
  exact ((continuous_subtype_val.tendsto (1 : Γv ℓ n)).eventually (eventually_Γv n)).mono fun g h => Subtype.ext (h g.2)
@[instance] theorem discrete_Γe : DiscreteTopology (Γe ℓ) := .of_subset (discrete_Γv 0) (Γe_le false)

variable (ℓ) in
def adjacentEdgeMatrix : Bool → Option (Fin ℓ) → SL(2, ℚ)
  | false, some j => lower j
  | false, none => upper (-1) * lower 1 * upper (-1)
  | true, some j => upper (j / ℓ)
  | true, none => upper (-1 / ℓ : ℚ) * lower (ℓ : ℚ) * upper (-1 / ℓ : ℚ)

theorem coe_spoke (odd i) : (adjacentEdgeMatrix ℓ odd i).1 =
    if odd then i.elim !![0, -(ℓ : ℚ)⁻¹; ℓ, 0] fun j => !![1, (j.1 : ℚ) / ℓ; 0, 1] else i.elim !![0, -1; 1, 0] fun j => !![1, 0; (j.1 : ℚ), 1] := by
  cases odd <;> cases i <;> simp [adjacentEdgeMatrix, NeZero.ne, neg_div]

theorem adjacentEdgeMatrix_mem (odd i) : slToRationalGL (adjacentEdgeMatrix ℓ odd i) ∈ stab ℓ odd.toInt := by
  cases odd <;> cases i <;> simp [stab, coe_spoke, NeZero.ne, IsUltrametricDist.norm_natCast_le_one, inv_mul_eq_div]

theorem existsUnique_adjacentEdgeMatrix {odd : Bool} {γ} (h : γ ∈ Γv ℓ odd.toInt) : ∃! i, (rat (slToRationalGL (adjacentEdgeMatrix ℓ odd i)))⁻¹ * γ ∈ Γe ℓ := by
  have k {x y z w : ℚ_[ℓ]} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (c : ‖z‖ ≤ 1) (d : ‖w‖ ≤ 1) (e : ‖y * w - x * z‖ = 1) :
      ∃! i : Option (Fin ℓ), i.elim (‖y‖ < 1) fun j => ‖x - j.1 * y‖ < 1 := by
    have n (a : ‖x‖ < 1) (b : ‖y‖ < 1) : ‖y * w + -(x * z)‖ < 1 := (Padic.nonarchimedean _ _).trans_lt <| by
      simp only [norm_neg, norm_mul, max_lt_iff]; constructor <;> nlinarith [norm_nonneg x, norm_nonneg y]
    simpa using existsUnique_row (a := x) (b := 0) (c := y) (d := 0) norm_one (by simp [a, b]) (by simp)
      fun h => (n h.1 h.2.2.1).ne (by rwa [← sub_eq_add_neg])
  obtain ⟨γ, h, rfl⟩ := h
  have m i := mul_mem (inv_mem (adjacentEdgeMatrix_mem odd i)) h
  have z := NeZero.ne (ℓ : ℚ_[ℓ])
  simp only [← rat.map_inv, ← map_mul]
  obtain ⟨a, b, c, d⟩ := h
  cases odd
  · refine (existsUnique_congr fun i => ?_).1 (k c a b d (.trans (congrArg _ (by simp [det_fin_two, mul_comm])) γ.2))
    rw [rat_mem_Γe_even (m i), ← map_inv, Subgroup.coe_mul, Units.val_mul, coe_slToRationalGL]
    cases i <;> simp [coe_spoke, adjugate_fin_two, vecMul, dotProduct, neg_add_eq_sub]
  · refine (existsUnique_congr fun i => ?_).1 (k b d c a (.trans (congrArg _ (by simp [det_fin_two]; field_simp)) γ.2))
    rw [rat_mem_Γe_odd (m i), ← map_inv, Subgroup.coe_mul, Units.val_mul, coe_slToRationalGL]
    cases i <;> refine iff_of_eq (congrArg (‖·‖ < (1 : ℝ)) ?_) <;> simp [coe_spoke, adjugate_fin_two, vecMul, dotProduct] <;> field

def ratio (γ : RationalGLUnitDet ℓ) : ℚ := γ.1.1.trace ^ 2 / γ.1.1.det

theorem algebraMap_ratio {g γ} {x : AdelicGLRationalDet ℓ} (h : g * rat γ * g⁻¹ = cls x) : algebraMap ℚ (𝔸 ℓ) (ratio γ) = x.1.1.trace ^ 2 * x.1⁻¹.1.det := by
  obtain ⟨y, rfl⟩ := cls_surjective g
  obtain ⟨z, e : x.1.1 = z • (y.1.1 * (algebraMap ℚ (𝔸 ℓ)).mapMatrix γ.1.1 * y.1⁻¹.1)⟩ := (cls_eq_cls (g := y * rationalToAdelicGL γ * y⁻¹)).1 h
  refine (Units.eq_mul_inv_iff_mul_eq (GeneralLinearGroup.det x.1)).2 (?_ : _ * x.1.1.det = _)
  rw [e, det_smul, trace_smul, det_units_conj, trace_units_conj, ← RingHom.map_det, mul_left_comm, ← map_mul, ratio,
    div_mul_cancel₀ _ γ.1.det_ne_zero, map_pow, AddMonoidHom.map_trace, smul_eq_mul, mul_pow]; rfl

theorem continuous_trace_ratio : Continuous fun x : AdelicGLRationalDet ℓ => x.1.1.trace ^ 2 * x.1⁻¹.1.det :=
  ((Units.continuous_val.matrix_trace.pow 2).mul Units.continuous_coe_inv.matrix_det).comp continuous_subtype_val

theorem finite_rat_mem_compact {K : Set (𝔸 ℓ)} (h : IsCompact K) : {q : ℚ | ‖(q : ℚ_[ℓ])‖ ≤ 1 ∧ algebraMap ℚ _ q ∈ K}.Finite := by
  obtain ⟨V, n, k⟩ := exists_nhds_half_neg (eventually_eq_zero (ℓ := ℓ))
  refine h.induction_on (by simp) (fun _ _ l f => f.subset fun _ => .imp_right (@l _)) (fun _ _ a b => (a.union b).subset fun _ => and_or_left.1)
    fun x _ => ⟨_, mem_nhdsWithin_of_mem_nhds ((continuous_sub_right x).tendsto' x 0 (sub_self x) n), Set.Subsingleton.finite fun q a r b => ?_⟩
  exact sub_eq_zero.1 (k _ a.2 _ b.2 _ (by push_cast; exact (PadicInt.subring ℓ).sub_mem a.1 b.1) (by rw [map_sub, sub_sub_sub_cancel_right]))

theorem finite_ratio {K : Set (G ℓ)} (h : IsCompact K) : (ratio '' {γ | ‖(ratio γ : ℚ_[ℓ])‖ ≤ 1 ∧ ∃ g, g * rat γ * g⁻¹ ∈ K}).Finite := by
  obtain ⟨K', c, l⟩ := exists_compact_lift h
  refine (finite_rat_mem_compact (c.image continuous_trace_ratio)).subset (forall_mem_image.2 fun γ ⟨a, g, b⟩ => ?_)
  obtain ⟨x, m, e⟩ := l b
  exact ⟨a, x, m, (algebraMap_ratio e.symm).symm⟩

theorem eventually_ratio : ∀ᶠ u : G ℓ in 𝓝 1, ∀ g γ, ‖(ratio γ : ℚ_[ℓ])‖ ≤ 1 → g * rat γ * g⁻¹ = u → ratio γ = 4 := by
  rw [← (cls (ℓ := ℓ)).map_one, ← isOpenQuotientMap_cls.map_nhds_eq, eventually_map]
  filter_upwards [(tendsto_sub_nhds_zero_iff.2 ((continuous_trace_ratio (ℓ := ℓ)).tendsto' 1 4 (by norm_num))).eventually eventually_eq_zero] with x h g γ a e
  exact sub_eq_zero.1 (h _ (by push_cast; exact (PadicInt.subring ℓ).sub_mem a (ofNat_mem _ 4)) (by rw [map_sub, algebraMap_ratio e, map_ofNat]))

end Maass.Adelic
