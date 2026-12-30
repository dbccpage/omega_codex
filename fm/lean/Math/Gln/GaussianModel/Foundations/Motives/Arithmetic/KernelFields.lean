import Gln.GaussianModel.Foundations.Motives.Arithmetic.Defs
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Congruence

noncomputable section
namespace GaussianFoundations.Motives.System
open Arithmetic Filter Topology Module
variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] (S : System ℓ r) (N j : ℕ) {p : ℕ} {g : GalQ}

abbrev kernel : Subgroup GalQ := (MulAction.toPermHom GalQ (S.V N j)).ker

def field : IntermediateField ℚ Qbar := .fixedField (S.kernel N j)

theorem mem_kernel : g ∈ S.kernel N j ↔ ∀ v ∈ S.V N j, g • v = v := by simp [Equiv.ext_iff, Subtype.ext_iff]

theorem mem_kernel_iff_vec : g ∈ S.kernel N j ↔ ∀ a, g • S.vec N a (ℓ ^ j)⁻¹ = S.vec N a (ℓ ^ j)⁻¹ := by
  refine (S.mem_kernel N j).trans ⟨fun h a => h _ (by simpa using vec_mem a 1 j), fun h v m => ?_⟩
  obtain ⟨x, rfl⟩ := exists_ofIntCoords m
  simp only [ofInts_apply, div_eq_mul_inv, ← zsmul_eq_mul, map_zsmul, Finset.smul_sum, smul_comm g (x _), h]

theorem mem_kernel_of_eq_one (h : S.ρ g = 1) : g ∈ S.kernel N j := (S.mem_kernel_iff_vec N j).2 fun a => by
  rw [vec_eq_cls, smul_cls]; congr 1; ext σ; simp [basis, f, h]

theorem isOpen_kernel : IsOpen (S.kernel N j : Set GalQ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ((eventually_all.2 fun a => ?_).mono fun g => (S.mem_kernel_iff_vec N j).2)
  have m (g) : translate g (S.basis N a) ∈ Submodule.span ℤ_[ℓ] (Set.range (S.basis N)) :=
    (S.span_basis N).ge (translate_mem g ((S.span_basis N).le (Submodule.subset_span ⟨a, rfl⟩)))
  let φ := Fintype.linearCombination ℚ_[ℓ] (S.basis N)
  have m (g) : translate g (S.basis N a) ∈ φ.range := by
    rw [Fintype.range_linearCombination]; exact Submodule.span_subset_span ℤ_[ℓ] _ _ (m g)
  choose c e using fun g => φ.range.smul_mem (((ℓ ^ j)⁻¹ : ℚ) : ℚ_[ℓ]) (sub_mem (m g) (m 1))
  have i : Function.Injective φ := (S.independent_basis N).fintypeLinearCombination_injective
  have b : Continuous fun g => translate g (S.basis N a) := continuous_pi fun σ =>
    (continuous_of_mem ((S.span_basis N).le (Submodule.subset_span ⟨a, rfl⟩))).comp (continuous_const_mul σ)
  have k : Continuous c := (φ.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 i)).continuous_iff.2 <| by
    simp only [Function.comp_def, e]; exact (b.sub continuous_const).const_smul (M := ℚ_[ℓ]) _
  have o : c 1 = 0 := i (by simp [e])
  filter_upwards [(k.tendsto 1).norm.eventually_le_const (u := 1) (by simp [o])] with g l
  rw [vec_eq_cls, smul_cls, ← sub_eq_zero, ← map_sub, cls_eq_zero]
  convert sum_basis_mem.2 fun a => (norm_le_pi_norm (c g) a).trans l
  exact ((e g).trans (smul_sub ..)).symm

instance : NumberField (S.field N j) := (GalQ.fixedField_spec _ (S.isOpen_kernel N j)).1
instance : IsGalois ℚ (S.field N j) := (GalQ.fixedField_spec _ (S.isOpen_kernel N j)).2.1

theorem fixingSubgroup_field : (S.field N j).fixingSubgroup = S.kernel N j := (GalQ.fixedField_spec _ (S.isOpen_kernel N j)).2.2

theorem mem_fixingSubgroup_field : g ∈ (S.field N j).fixingSubgroup ↔ ∀ v ∈ S.V N j, g • v = v := by rw [fixingSubgroup_field, mem_kernel]

theorem field_mono : Monotone (S.field N) := fun _ _ l =>
  IntermediateField.fixedField_le fun _ h => (S.mem_kernel ..).2 fun v m => (S.mem_kernel ..).1 h v (V_mono l m)

variable {S} in
theorem Good.inertia_le (h : S.Good p) (N j : ℕ) : inertia p ≤ (S.field N j).fixingSubgroup :=
  S.fixingSubgroup_field N j ▸ fun _ m => S.mem_kernel_of_eq_one N j (h.map_inertia m)

variable {S N j} in
theorem smul_eq_of_mem {v : S.Coef N} (m : v ∈ S.V N j) {σ τ : GalQ} (h : σ⁻¹ * τ ∈ (S.field N j).fixingSubgroup) : τ • v = σ • v := by
  rw [← inv_smul_eq_iff, ← mul_smul, (S.mem_fixingSubgroup_field N j).1 h v m]

variable {S N j} in
theorem isLocallyConstant_smul {v : S.Coef N} (m : v ∈ S.V N j) : IsLocallyConstant fun σ : GalQ => σ • v :=
  (IsLocallyConstant.iff_exists_open _).2 fun σ =>
    ⟨_, (S.field N j).fixingSubgroup_isOpen.preimage (continuous_const_mul σ⁻¹), by simp, fun _ => smul_eq_of_mem m⟩

variable {S N j} in
theorem isLocallyConstant_value {v : S.Coef N} (m : v ∈ S.V N j) : IsLocallyConstant fun σ => value σ v := by
  simpa [Function.comp_def, value_smul] using (isLocallyConstant_smul m).comp (value 1)

theorem finrank_field : finrank ℚ (S.field N j) = (S.kernel N j).index := by
  rw [← fixingSubgroup_field]; exact IntermediateField.finrank_eq_fixingSubgroup_index ..

theorem finrank_field_le : finrank ℚ (S.field N j) ≤ ℓ ^ (j * S.rank N ^ 2) := by
  let v (a) : S.V N j := ⟨S.vec N a (ℓ ^ j)⁻¹, by simpa using vec_mem a 1 j⟩
  have : S.kernel N j = MulAction.stabilizer GalQ v := by ext g; rw [mem_kernel_iff_vec]; simp [funext_iff, Subtype.ext_iff, v]
  rw [finrank_field, this, MulAction.index_stabilizer]
  exact (Set.ncard_le_card _).trans (by rw [Nat.card_fun, Nat.card_eq_fintype_card, card_V]; simp [sq, pow_mul])

theorem exists_integral : ∃ G : Subgroup GalQ, IsOpen (G : Set GalQ) ∧ ∃ ρ : G →ₜ* Matrix (Fin r) (Fin r) ℤ_[ℓ], ∀ g, (ρ g).map (↑) = S.ρ g := by
  let ι : Matrix (Fin r) (Fin r) ℤ_[ℓ] →+* Matrix _ _ ℚ_[ℓ] := PadicInt.Coe.ringHom.mapMatrix
  have o : IsOpenEmbedding ι := PadicInt.isOpenEmbedding_coe.matrix_map
  let G : Subgroup GalQ :=
    { carrier := {g | S.ρ g ∈ ι.range ∧ S.ρ g⁻¹ ∈ ι.range}
      one_mem' := by simp [-RingHom.mem_range]
      mul_mem' := fun h k => ⟨map_mul S.ρ .. ▸ mul_mem h.1 k.1, by rw [mul_inv_rev, map_mul]; exact mul_mem k.2 h.2⟩
      inv_mem' := And.symm }
  choose ρ e using fun g : G => g.2.1
  have u := o.isOpen_range.preimage S.ρ.continuous
  exact ⟨G, u.inter (u.preimage continuous_inv), ⟨⟨⟨ρ, o.injective (by simp [e])⟩, fun _ _ => o.injective (by simp [e])⟩,
    o.continuous_iff.2 ((S.ρ.continuous.comp continuous_subtype_val).congr fun g => (e g).symm)⟩, e⟩

theorem _root_.GaussianFoundations.Motives.Arithmetic.pow_mem_ker {G V : Type} [Group G] [AddCommGroup V] (_ : Module (ZMod ℓ) V) [Fintype V] [DistribMulAction G V]
    {g : G} {n a : ℕ} (l : Fintype.card V ≤ ℓ ^ ℓ ^ a) (h : g ^ ℓ ^ n ∈ (MulAction.toPermHom G V).ker) : g ^ ℓ ^ a ∈ (MulAction.toPermHom G V).ker := by
  have : SMulCommClass G (ZMod ℓ) V := ⟨fun g => ZMod.map_smul (DistribSMul.toAddMonoidHom V g)⟩
  have e (g : G) : g ∈ (MulAction.toPermHom G V).ker ↔ DistribMulAction.toModuleEnd (ZMod ℓ) V g = 1 := by rw [LinearMap.ext_iff]; exact Equiv.ext_iff
  rw [e, map_pow] at h ⊢
  rw [card_eq_pow_finrank (K := ZMod ℓ), ZMod.card] at l
  exact Arithmetic.pow_eq_one h ((Nat.pow_le_pow_iff_right hℓ.out.one_lt).1 l)

theorem pow_mem_kernel {n a : ℕ} (l : S.rank N ≤ ℓ ^ a) : g ^ ℓ ^ n ∈ S.kernel N 1 → g ^ ℓ ^ a ∈ S.kernel N 1 :=
  pow_mem_ker (AddCommGroup.zmodModule fun v => Subtype.ext (by simpa using mem_V.1 v.2))
    (card_V.trans_le (Nat.pow_le_pow_right hℓ.out.pos (by simpa)))

theorem finrank_field_one : ∃ C : ℕ, ∀ N, finrank ℚ (S.field N 1) ≤ C * S.rank N ^ r ^ 2 := by
  obtain ⟨G, o, ρ, e⟩ := S.exists_integral
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen o).isCompact
  have := G.quotient_finite_of_isOpen o
  obtain ⟨k, h⟩ := exists_level ρ
  refine ⟨ℓ ^ ((k + 1) * r ^ 2) * G.index, fun N => ?_⟩
  have l := h ((S.kernel N 1).comap G.subtype) (Nat.log ℓ (S.rank N) + 1) ((S.isOpen_kernel N 1).preimage continuous_subtype_val)
    (fun g t => S.mem_kernel_of_eq_one N 1 ((e g).symm.trans (t ▸ Matrix.map_one _ rfl rfl)))
    fun g n => S.pow_mem_kernel N (Nat.lt_pow_succ_log_self hℓ.out.one_lt _).le
  have d := Subgroup.index_dvd_of_le (Subgroup.map_le_iff_le_comap.2 l)
  rw [Subgroup.index_map_subtype] at d
  grw [finrank_field, Nat.le_of_dvd (mul_pos (index_level ..).1 G.index_ne_zero_of_finite.bot_lt) d, (index_level ..).2]
  refine le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self ℓ (S.rank_pos N).ne') _))

end GaussianFoundations.Motives.System
