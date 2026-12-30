import Gln.GaussianModel.MaassForms.Adelic.Arithmetic.OpenSubgroup

noncomputable section
namespace Maass.Adelic
open Filter Topology Matrix Set
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime] {M M' B C p : ℕ}

theorem adjugate_mem_order {m} (h : m ∈ order ℓ B C) : m.adjugate ∈ order ℓ B C := by
  rw [adjugate_fin_two]; exact ⟨h.2.2.2, neg_mem h.2.1, neg_mem h.2.2.1, h.1⟩
theorem smul_mem_order {z m} (a : z ∈ Zhat ℓ) (h : m ∈ order ℓ B C) : z • m ∈ order ℓ B C :=
  ⟨mul_mem a h.1, Zhat_mul a h.2.1, Zhat_mul a h.2.2.1, mul_mem a h.2.2.2⟩
theorem order_anti {B' C'} (b : B ∣ B') (c : C ∣ C') : order ℓ B' C' ≤ order ℓ B C :=
  fun _ h => ⟨h.1, box_anti b h.2.1, box_anti c h.2.2.1, h.2.2.2⟩

theorem mem_level {g} : g ∈ level ℓ B C ↔ ∃ u : SL(2, Af ℓ), u.1 ∈ order ℓ B C ∧ fin u = g :=
  exists_congr fun _ => and_congr_left' (and_iff_left_of_imp adjugate_mem_order)

theorem fin_mem_level {u : SL(2, Af ℓ)} : fin u ∈ level ℓ B C ↔ u.1 ∈ order ℓ B C := by
  refine mem_level.trans ⟨fun ⟨v, h, e⟩ => ?_, fun h => ⟨u, h, rfl⟩⟩
  obtain ⟨-, z, e⟩ := ((isCls_fin v).eq_iff (isCls_fin u)).1 e
  exact e ▸ smul_mem_order (mem_Zhat_of_sq (sq_eq_one_of_SL e)) h

theorem level_anti {B' C'} (b : B ∣ B') (c : C ∣ C') : level ℓ B' C' ≤ level ℓ B C :=
  Subgroup.map_mono (Subgroup.comap_mono (Submonoid.units_mono (order_anti b c)))
theorem diagonalModLevelUnits_anti (h : M ∣ M') : DiagonalModLevelUnits ℓ M' ≤ DiagonalModLevelUnits ℓ M := Submonoid.units_mono (order_anti h h)

theorem mem_order_of_principal {u} (h : u ∈ principal ℓ M) : u.1 ∈ order ℓ M M :=
  have k i : u.1 i i ∈ Zhat ℓ := by simpa using add_mem (box_le_Zhat (h i i)) (one_mem _)
  ⟨k 0, by simpa using h 0 1, by simpa using h 1 0, k 1⟩

theorem V_anti (h : M ∣ M') : V ℓ M' ≤ V ℓ M := Subgroup.map_mono fun _ k i j => box_anti h (k i j)
theorem V_le_U : V ℓ M ≤ U ℓ M := fun _ ⟨u, h, e⟩ => mem_level.2 ⟨u, mem_order_of_principal h, e⟩

theorem isClosed_box (M : ℚ) : IsClosed (box ℓ M : Set (Af ℓ)) :=
  show IsClosed {x | ∀ p, _} by rw [ofPred_forall]; exact isClosed_iInter fun p => isClosed_le (by fun_prop) continuous_const

theorem isCompact_order : IsCompact (order ℓ B C : Set (Matrix (Fin 2) (Fin 2) (Af ℓ))) :=
  have k M (i j : Fin 2) := (isClosed_box (ℓ := ℓ) M).preimage (continuous_id.matrix_elem i j)
  isCompact_Zhat.matrix.of_isClosed_subset ((k 1 0 0).inter ((k B 0 1).inter ((k C 1 0).inter (k 1 1 1)))) fun _ h =>
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h.1, box_le_Zhat h.2.1⟩, Fin.forall_fin_two.2 ⟨box_le_Zhat h.2.2.1, h.2.2.2⟩⟩

theorem isOpen_order (b : B ≠ 0) (c : C ≠ 0) : IsOpen (order ℓ B C : Set (Matrix (Fin 2) (Fin 2) (Af ℓ))) :=
  have k M h (i j : Fin 2) := (isOpen_box (ℓ := ℓ) (M := M) h).preimage (continuous_id.matrix_elem i j)
  (k 1 one_ne_zero 0 0).inter ((k B (mod_cast b) 0 1).inter ((k C (mod_cast c) 1 0).inter (k 1 one_ne_zero 1 1)))

theorem isCompact_level : IsCompact (level ℓ B C : Set (G ℓ)) :=
  (SpecialLinearGroup.isClosedEmbedding_toGL.isCompact_preimage (Submonoid.units_isCompact isCompact_order)).image continuous_fin
theorem isCompact_diagonalModLevelUnits : IsCompact (DiagonalModLevelUnits ℓ M : Set (GL (Fin 2) (Af ℓ))) := Submonoid.units_isCompact isCompact_order
theorem isOpen_diagonalModLevelUnits (h : M ≠ 0) : IsOpen (DiagonalModLevelUnits ℓ M : Set (GL (Fin 2) (Af ℓ))) := Submonoid.isOpen_units (isOpen_order h h)

theorem isCompact_principal : IsCompact (principal ℓ M : Set SL(2, Af ℓ)) :=
  ((Homeomorph.subRight 1).isClosedEmbedding.comp SpecialLinearGroup.isClosedEmbedding_val).isCompact_preimage
    (isCompact_Zhat.of_isClosed_subset (isClosed_box M) fun _ => box_le_Zhat).matrix
theorem isOpen_principal (h : M ≠ 0) : IsOpen (principal ℓ M : Set SL(2, Af ℓ)) :=
  (isOpen_box (M := M) (mod_cast h)).matrix.preimage (continuous_subtype_val.sub continuous_const)

theorem hasBasis_principal : (𝓝 (1 : SL(2, Af ℓ))).HasBasis (¬ℓ ∣ ·) fun M => principal ℓ M := by
  have P : ℓ.Prime := Fact.out
  have b := hasBasis_biInf_principal' (p := (¬ℓ ∣ ·)) (s := fun M => (principal ℓ M : Set SL(2, Af ℓ)))
    (fun m a n b => ⟨m * n, P.not_dvd_mul a b, by constructor <;> exact fun _ k i j => box_anti (by simp) (k i j)⟩) ⟨1, P.not_dvd_one⟩
  convert b
  refine le_antisymm (b.ge_iff.2 fun M h => (isOpen_principal (by rintro rfl; simp at h)).mem_nhds (one_mem _)) ?_
  refine (SpecialLinearGroup.isClosedEmbedding_val.tendsto_nhds_iff (g := id)).2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
  refine tendsto_sub_nhds_zero_iff.1 fun s h => ?_
  obtain ⟨n, a, l⟩ := exists_box_subset h
  exact b.mem_iff.2 ⟨n, a, fun u h => l (h i j)⟩

theorem isOpen_real_mul_image {s} {t : Set SL(2, Af ℓ)} (a : IsOpen s) (b : IsOpen t) : IsOpen (real '' s * fin '' t) := by
  rw [← image2_mul, image2_image_left, image2_image_right, ← image_prod]; exact isOpenMap_real_mul_fin _ (a.prod b)

theorem isOpen_real_mul_V (h : M ≠ 0) {s} (o : IsOpen s) : IsOpen (real '' s * (V ℓ M : Set (G ℓ))) := isOpen_real_mul_image o (isOpen_principal h)
theorem isOpen_real_mul_U (h : M ≠ 0) {s} (o : IsOpen s) : IsOpen (real '' s * (U ℓ M : Set (G ℓ))) :=
  isOpen_real_mul_image o ((isOpen_diagonalModLevelUnits h).preimage SpecialLinearGroup.continuous_toGL)
theorem commute_real_level {u} (h : u ∈ level ℓ B C) (r) : Commute (real r) u := have ⟨u, _, e⟩ := h; e ▸ commute_real_fin r u

theorem exists_level_real (h : M ≠ 0) (g : G ℓ) : ∃ u ∈ V ℓ M, ∃ r, ∃ γ ∈ Γe ℓ, g = u * real r * γ := by
  obtain ⟨s, γ, m, rfl⟩ := exists_ofSpecialLinear_mul g
  obtain ⟨r, u, e⟩ := exists_real_fin s
  have k (f : Matrix (Fin 2) (Fin 2) ℚ_[ℓ] → ℚ_[ℓ]) (c : Continuous f) (h : ‖f 1‖ ≤ 1) : ∀ᶠ x : SL(2, ℚ_[ℓ]) in 𝓝 1, ‖f x.1‖ ≤ 1 := by
    simp only [← mem_closedBall_zero_iff]
    exact ((c.comp continuous_subtype_val).tendsto (1 : SL(2, ℚ_[ℓ]))).eventually_mem
      ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).mem_nhds (mem_closedBall_zero_iff.2 h))
  have k (n : ℤ) := (k (· 0 0) (by fun_prop) (by simp)).and <| (k (fun x => ℓ ^ n * x 0 1) (by fun_prop) (by simp)).and <|
    (k (fun x => x 1 0 / ℓ ^ n) (by fun_prop) (by simp)).and (k (· 1 1) (by fun_prop) (by simp))
  obtain ⟨δ, a, b⟩ := denseRange_SL_finite.mem_nhds (prod_mem_nhds
    ((continuous_inv.const_mul u).tendsto' u 1 (by simp) ((isOpen_principal h).mem_nhds (one_mem _))) ((k 0).and (k 1)))
  refine ⟨_, ⟨_, a, rfl⟩, r * (δ.map (algebraMap ℚ ℝ))⁻¹, _, mul_mem ⟨slToRationalGL δ, b, rfl⟩ m, ?_⟩
  rw [e, rat_slToRationalGL, ← (commute_real_fin ..).eq, ← mul_assoc _ _ γ]
  simp only [real_mul_fin, ← map_mul, Prod.mk_mul_mk, inv_mul_cancel_right]

theorem intCast_mem_box (h : ¬ℓ ∣ M) {n : ℤ} : (n : Af ℓ) ∈ box ℓ M ↔ (M : ℤ) ∣ n := by
  constructor
  · refine fun k => Int.natCast_dvd.2 ((Nat.dvd_iff_prime_pow_dvd_dvd ..).2 fun p e P d => ?_)
    obtain rfl | z := eq_or_ne e 0
    · simp
    have := Fact.mk P
    have a : ‖(n : ℚ_[p])‖ ≤ ‖((M : ℤ) : ℚ_[p])‖ := by simpa using k ⟨p, P, fun q => h (q ▸ (dvd_pow_self p z).trans d)⟩
    exact Int.natCast_dvd.1 ((Padic.norm_int_le_pow_iff_dvd n e).1 (a.trans ((Padic.norm_int_le_pow_iff_dvd ..).2 (mod_cast d))))
  · rintro ⟨k, rfl⟩
    simpa using mul_Zhat (self_mem_box (M := M)) (intCast_mem (Zhat ℓ) k)

theorem fin_int_mem_level (b : ¬ℓ ∣ B) (c : ¬ℓ ∣ C) {γ : SL(2, ℤ)} :
    fin (γ.map (Int.castRingHom _)) ∈ level ℓ B C ↔ (B : ℤ) ∣ γ 0 1 ∧ (C : ℤ) ∣ γ 1 0 := by
  simp [fin_mem_level, order, intCast_mem_box, b, c]

theorem conj_finiteAdelicGL_real (h) (r) : conj (finiteAdelicGL (ℓ := ℓ) h) (real r) = real r :=
  ((isCls_real r).conj h).eq (isCls_real r) rfl (by rw [mul_one, h.mul_inv])

theorem conj_mem_U {h u} (m : h ∈ DiagonalModLevelUnits ℓ M) (k : u ∈ U ℓ M) : conj (finiteAdelicGL h) u ∈ U ℓ M := by
  obtain ⟨u, a, rfl⟩ := mem_level.1 k
  exact mem_level.2 ⟨⟨_, (det_units_conj h u.1).trans u.2⟩, mul_mem (mul_mem m.1 a) m.2, (isCls_fin _).eq ((isCls_fin u).conj h) rfl rfl⟩

theorem OfLevel.mul_left {φ : G ℓ → ℝ} (h : OfLevel M φ) {u} (m : u ∈ U ℓ M) (g) : φ (u * g) = φ g := by
  obtain ⟨v, a, e⟩ := id m
  rw [← h.mul_right u m g, ← h.conj _ a (g * u), show finiteAdelicGL v.toGL = (slToAdelicGL (pairSL (1, v))).1 from Units.ext rfl, conj_coe,
    show cls (slToAdelicGL (pairSL (1, v))) = u from e, ← mul_assoc, mul_inv_cancel_right]

theorem OfLevel.of_dvd {φ : G ℓ → ℝ} (h : OfLevel M φ) (d : M ∣ M') : OfLevel M' φ :=
  ⟨fun u m => h.mul_right u (level_anti d d m), fun u m => h.conj u (diagonalModLevelUnits_anti d m)⟩
theorem OfLevel.inv {φ : G ℓ → ℝ} (h : OfLevel M φ) : OfLevel M fun g => φ g⁻¹ :=
  ⟨fun u m g => by rw [_root_.mul_inv_rev, h.mul_left (inv_mem m)], fun u m g => by rw [← map_inv, h.conj u m]⟩

end Maass.Adelic
