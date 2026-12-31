import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.LinearAnalysis
import Gln.GaussianModel.SteinbergRankThree.Shimura.FrobeniusFlow
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.MatchingPairs
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergForm

noncomputable section
set_option maxSynthPendingDepth 3

namespace SteinbergRankThree.Descent.Representation
open GaussianFoundations Filter Topology InnerProductSpace Matrix BoundedContinuousFunction

variable [Datum] {Z : Flow} {W : Weil Z} {N : Type} [NormedAddCommGroup N] [InnerProductSpace ℝ N] (π : W.pairs →* N →ₗᵢ[ℝ] N) (f : SteinbergForm)

variable (W) in
def galois : W.pairs →* (W.artin embE).group := ((MonoidHom.fst _ _).comp W.pairs.subtype).codRestrict _ fun φ => W.exists_pair_iff.1 ⟨_, φ.2⟩

theorem isOpenQuotientMap_galois : IsOpenQuotientMap (galois W) := by
  refine ⟨fun z => let ⟨_, m⟩ := W.exists_pair_iff.2 z.2; ⟨⟨_, m⟩, rfl⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _,
    IsTopologicalGroup.isOpenMap_iff_nhds_one.2 fun s m => ?_⟩
  obtain ⟨t, m, l⟩ := (mem_nhds_subtype ..).1 (mem_map.1 m)
  obtain ⟨u, a, v, b, k⟩ := mem_nhds_prod_iff.1 m
  filter_upwards [(continuous_subtype_val.tendsto (1 : (W.artin embE).group)).eventually ((W.eventually_pair b).and a)] with z ⟨⟨h, b, m⟩, a⟩
  exact @l ⟨_, m⟩ (k ⟨a, b⟩)

def lift (z : (W.artin embE).group) : W.pairs := ⟨_, (W.exists_pair_iff.2 z.2).choose_spec⟩

@[simp] theorem lift_fst (z : (W.artin embE).group) : (lift z).1.1 = z := rfl

variable (W) in
def compact : Subgroup Z := Z.ker ⊓ (W.artin embE).group

instance : CompactSpace (compact W) := isCompact_iff_compactSpace.1 (Z.isCompact_ker.inter_right (Subgroup.isClosed_of_isOpen _ (Artin.isOpen_group _)))

def phase : (W.artin embE).group →ₜ* compact W :=
  ⟨(Z.phase.comp (Subgroup.subtype _)).codRestrict _ fun z => ⟨Z.pos_phase _, mul_mem (W.real_mem_group ..) z.2⟩,
    (Z.continuous_phase.comp continuous_subtype_val).subtype_mk _⟩

theorem val_phase (z : (W.artin embE).group) : (phase z).1 = Z.real (-Z.pos z) * z := rfl

variable (N) in
abbrev Pairing := Addrˣ →ᵇ N →L[ℝ] ℂ

theorem norm_comp_le (B : Pairing N) (h φ) : ‖B h ∘L (π φ).toContinuousLinearMap‖ ≤ ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun w => by simpa using (B h).le_of_opNorm_le (B.norm_coe_le_norm h) (π φ w)

def move (φ : W.pairs) : Module.End ℂ (Pairing N) where
  toFun B := .ofNormedAddCommGroup (fun h => B (φ.1.2 * h) ∘L (π φ).toContinuousLinearMap) (by fun_prop) ‖B‖ fun _ => norm_comp_le ..
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem move_apply (φ B h w) : move π φ B h w = B (φ.1.2 * h) (π φ w) := rfl
theorem move_mul (φ ψ B) : move π (φ * ψ) B = move π ψ (move π φ B) := by ext; simp [move_apply, mul_assoc]
theorem norm_move_le (φ B) : ‖move π φ B‖ ≤ ‖B‖ := (norm_le (norm_nonneg B)).2 fun _ => norm_comp_le ..

def pairings : Submodule ℂ (Pairing N) where
  carrier := {B | (∀ φ : W.pairs, φ.1.1 = 1 → move π φ B = B) ∧
    ∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (h : ι → Addrˣ), (∀ x s, ∑ i, c i * f.φ (x * h i) s = 0) → ∀ w, ∑ i, c i * B (h i) w = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨fun φ e => by rw [map_add, a.1 φ e, b.1 φ e], fun c h z w => by simp [mul_add, Finset.sum_add_distrib, a.2 c h z, b.2 c h z]⟩
  smul_mem' t B a := ⟨fun φ e => by rw [map_smul, a.1 φ e], fun c h z w => by simp [mul_left_comm _ t, ← Finset.mul_sum, a.2 c h z]⟩

variable {π f} {B : Pairing N}

theorem move_congr (m : B ∈ pairings π f) {φ ψ : W.pairs} (e : φ.1.1 = ψ.1.1) : move π φ B = move π ψ B := by
  rw [← inv_mul_cancel_right φ ψ, move_mul, m.1 (φ * ψ⁻¹) (by simp [e])]

theorem apply_inv (φ w) : π φ (π φ⁻¹ w) = w := congr($(map_mul_eq_one π (mul_inv_cancel φ)) w)

theorem continuous_move (cont : ∀ w, Continuous (π · w)) (B h w) : Continuous (move π · B h w) :=
  Continuous.clm_apply (f := fun φ : W.pairs => B (φ.1.2 * h)) (by fun_prop) (cont w)

theorem exists_character (cont : ∀ w, Continuous (π · w)) (m : B ∈ pairings π f) (ne : B ≠ 0) (eigen : ∀ s, ∃ c : ℂ, move π (W.Fr s) B = c • B) :
    ∃ χ : Z →ₜ* unitary ℂ, ∀ z, move π (W.Fr (Z.pos z)) B = (χ z).1 • B := by
  choose χ e using eigen
  have add (s t) : χ (s + t) = χ s * χ t := smul_left_injective ℂ ne (by beta_reduce; rw [← e, W.Fr_add, move_mul, e, map_smul, e, mul_smul])
  have zero : χ 0 = 1 := smul_left_injective ℂ ne (by beta_reduce; rw [← e, m.1 _ (by simp), one_smul])
  have le (s) : ‖χ s‖ ≤ 1 := (mul_le_iff_le_one_left (norm_pos_iff.2 ne)).1 (by rw [← norm_smul, ← e]; exact norm_move_le ..)
  have one (s) : ‖χ s‖ = 1 := (le s).antisymm (le_trans (by rw [← norm_mul, ← add]; simp [zero]) (mul_le_of_le_one_right (norm_nonneg _) (le (-s))))
  obtain ⟨h, w, n⟩ : ∃ h w, B h w ≠ 0 := by by_contra! z; exact ne (by ext; apply z)
  have c : Continuous χ := (((continuous_move cont B h w).comp W.continuous_Fr).div_const (B h w)).congr fun s => by simp [e, n]
  have u (z : Z) : χ (Z.pos z) ∈ unitary ℂ := by simp [Unitary.mem_iff, Complex.mul_conj', Complex.conj_mul', one]
  exact ⟨⟨.mk' (fun z => ⟨_, u z⟩) fun _ _ => Subtype.ext (by simp [Z.pos_mul, add]), (c.comp Z.continuous_pos).subtype_mk u⟩, fun _ => e _⟩

variable (π f) in
structure Family where
  d : ℕ
  pos : 0 < d
  τ : (W.artin embE).group →ₜ* unitaryGroup (Fin d) ℂ
  Y : Addrˣ → (Fin d → ℂ) →ₗ[ℝ] N
  faithful (u) : (∀ h (c : ℂ), Y h (c • u) = 0) → u = 0
  act (φ : W.pairs) (z) (h u) : φ.1.1 = z.1 → π φ⁻¹ (Y (φ.1.2 * h) ((τ z).1 *ᵥ u)) = Y h u
  relation {ι : Type} [Fintype ι] (c : ι → ℂ) (h : ι → Addrˣ) (u) : (∀ x s, ∑ i, c i * f.φ (x * h i) s = 0) → ∑ i, Y (h i) (c i • u) = 0

theorem exists_orbit (cont : ∀ w, Continuous (π · w)) (m : B ∈ pairings π f) :
    ∃ d : Addrˣ → N →L[ℝ] C(compact W, ℂ), ∀ h w k, d h w k = move π (lift ⟨k, k.2.2⟩)⁻¹ B h w := by
  have c (h w) : Continuous fun z => move π (lift z)⁻¹ B h w := isOpenQuotientMap_galois.continuous_comp_iff.1 <|
    ((continuous_move cont B h w).comp continuous_inv).congr fun φ => congr($(move_congr m (φ := φ⁻¹) (ψ := (lift (galois W φ))⁻¹) rfl) h w)
  refine ⟨fun h => LinearMap.mkContinuous ⟨⟨fun w => ⟨fun k => move π (lift ⟨k, k.2.2⟩)⁻¹ B h w, (c h w).comp (by fun_prop)⟩, fun _ _ => by ext; simp⟩,
    fun _ _ => by ext; simp⟩ ‖B‖ fun w => (ContinuousMap.norm_le _ (by positivity)).2 fun k => ?_, fun _ _ _ => rfl⟩
  exact ContinuousLinearMap.le_of_opNorm_le _ ((norm_coe_le_norm _ h).trans (norm_move_le ..)) w

theorem nonempty_family [CompleteSpace N] (cont : ∀ w, Continuous (π · w)) (m : B ∈ pairings π f) (ne : B ≠ 0)
    (eigen : ∀ s, ∃ c : ℂ, move π (W.Fr s) B = c • B) : Nonempty (Family π f) := by
  obtain ⟨χ, eigen⟩ := exists_character cont m ne eigen
  obtain ⟨d, eq⟩ := exists_orbit cont m
  have key (φ : W.pairs) (z : (W.artin embE).group) (e : φ.1.1 = z) (h w) : (d (φ.1.2 * h) (π φ w)).comp (.mulLeft (phase z)) = (χ z).1 • d h w := by
    ext k
    rw [ContinuousMap.comp_apply, ContinuousMap.smul_apply, eq, eq, ← move_apply, ← move_mul,
      move_congr m (ψ := W.Fr (Z.pos z) * (lift ⟨k, k.2.2⟩)⁻¹), move_mul, eigen, map_smul]
    · rfl
    · simp [val_phase, e, Z.real_neg, mul_assoc, Z.real_comm]
  obtain ⟨n, pos, ρ, Φ, act, faithful⟩ := exists_coefficients (S := {x | ∃ h w, d h w = x}) (by
      rintro k _ ⟨h, w, rfl⟩
      let z : (W.artin embE).group := ⟨k, k.2.2⟩
      refine ⟨_, _, ⟨_, _, rfl⟩, Eq.trans ?_ (key (lift z) z rfl ((lift z).1.2⁻¹ * h) (π (lift z)⁻¹ w))⟩
      rw [mul_inv_cancel_left, apply_inv, show phase z = k from Subtype.ext (by simp [val_phase, z, Z.mem_ker.1 k.2.1])])
    (by
      by_contra! z
      refine ne (BoundedContinuousFunction.ext fun h => ContinuousLinearMap.ext fun w => ?_)
      have := eq h w 1
      rwa [m.1 _ (by simp), z _ ⟨h, w, rfl⟩, eq_comm] at this)
  obtain ⟨Y, inner⟩ : ∃ Y : Addrˣ → (Fin n → ℂ) →ₗ[ℝ] N, ∀ h u w, ⟪Y h u, w⟫_ℝ = (Φ u (d h w)).re := by
    have this (h u) : ∃ y, ∀ w, ⟪y, w⟫_ℝ = (Φ u (d h w)).re := ⟨_, fun _ => toDual_symm_apply (y := Complex.reCLM ∘L (Φ u).restrictScalars ℝ ∘L d h)⟩
    choose Y e using this
    exact ⟨fun h => ⟨⟨Y h, fun _ _ => ext_inner_right ℝ (by simp [inner_add_left, e])⟩, fun _ _ => ext_inner_right ℝ (by simp [inner_smul_left, e])⟩, e⟩
  refine ⟨n, pos, ⟨.mk' (fun z => (χ z)⁻¹ • ρ (phase z)) fun _ _ => ?_, ?_⟩, Y, fun u z => faithful u ?_, fun φ z h u e => ext_inner_right ℝ fun w => ?_,
    fun c h u z => ext_inner_right ℝ fun w => ?_⟩
  · exact Subtype.ext (by simp [smul_smul])
  · exact Continuous.subtype_mk (by fun_prop : Continuous fun z : (W.artin embE).group => star (χ z).1 • (ρ (phase z)).1) _
  · rintro _ ⟨h, w, rfl⟩
    have k (c : ℂ) := inner h (c • u) w
    simp only [z, inner_zero_left] at k
    exact Complex.ext (by simpa using (k 1).symm) (by simpa using k .I)
  · rw [← (π φ).inner_map_map, apply_inv, inner, inner]
    show (Φ ((star (χ z).1 • (ρ (phase z)).1) *ᵥ u) _).re = _
    rw [smul_mulVec, ← mulVec_smul, act, key φ z e, map_smul, map_smul]
    exact congrArg _ ((mul_assoc ..).symm.trans (by rw [(χ z).2.2]; exact one_mul _))
  · have : ∑ i, c i • d (h i) w = 0 := ContinuousMap.ext fun k => by
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, eq, move_apply]
      exact m.2 c _ (fun x s => by simpa only [mul_assoc] using z (x * _) s) _
    simpa [sum_inner, inner] using congr((Φ u $this).re)

end SteinbergRankThree.Descent.Representation
