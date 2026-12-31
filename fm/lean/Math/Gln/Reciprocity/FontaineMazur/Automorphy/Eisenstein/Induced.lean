import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.Blocks
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Local

noncomputable section

open Matrix MeasureTheory Finset FontaineMazurTheory.Automorphy.Hecke
open Science.SphericalFunctions hiding IsWhittaker

namespace FontaineMazurTheory.Automorphy.Eisenstein

variable {K : Type} [Field K] [NumberField K] {v : Place K} {n k l : ℕ}

local notation "𝒪" => v.adicCompletionIntegers K

theorem isOpen_maximalCompact₄ : IsOpen (RamanujanSelberg.KO v n : Set (Local v n)) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open

theorem isCompact_maximalCompact₇ : IsCompact (RamanujanSelberg.KO v n : Set (Local v n)) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact

theorem continuous_of_fixed {Y : Type} [TopologicalSpace Y] {V : Local v n → Y}
    (h : ∀ κ ∈ RamanujanSelberg.KO v n, ∀ g, V (g * κ) = V g) : Continuous V := by
  have op : IsOpen (RamanujanSelberg.KO v n : Set (Local v n)) := isOpen_maximalCompact₄
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨_, op.preimage (continuous_const_mul g⁻¹), by simp, fun y hy => by simpa using h _ hy g⟩)

theorem hecke_eq_sum (a : Local v n) (V : Local v n → ℂ) (g : Local v n) :
    heckeOperator (RamanujanSelberg.KO v n) a V g = ∑ y ∈ (finite_orbit' a).toFinset, V (g * y.out) :=
  finsum_mem_eq_finite_toFinset_sum _ _

theorem exists_out_eq {a : Local v n} {y} (h : y ∈ (finite_orbit' a).toFinset) :
    ∃ κ ∈ RamanujanSelberg.KO v n, ∃ κ' ∈ RamanujanSelberg.KO v n, y.out = κ * a * κ' := by
  obtain ⟨κ, rfl⟩ := (Set.Finite.mem_toFinset _).1 h
  obtain ⟨κ', e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) (κ * a)
  exact ⟨κ, κ.2, κ', κ'.2, e⟩

structure Eigen (z : Fin n → ℂˣ) (V : Local v n → ℂ) : Prop where
  fixed : Fixed (RamanujanSelberg.KO v n) V
  eq : ∀ r, 1 ≤ r → r ≤ n → ∀ g, heckeOperator (RamanujanSelberg.KO v n) (torusAt v fun i => if i.val < r then 1 else 0) V g =
    sqrtCard 𝒪 ^ (r * (n - r)) * (MvPolynomial.eval (fun i => (z i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) * V g)

theorem eigen_sphericalVector (z : Fin n → ℂˣ) : Eigen z (sphericalVector 𝒪 (SymplecticTransfer.unif v) z) :=
  ⟨sphericalVector_mul_right (isUniformizer v) z, isHeckeEigenfunction_sphericalVector (isUniformizer v) z⟩

namespace Eigen

variable {z : Fin n → ℂˣ} {V V' : Local v n → ℂ}

theorem left (h : Eigen z V) (y : Local v n) : Eigen z fun g => V (y * g) :=
  ⟨fun κ hκ g => by simpa only [mul_assoc] using h.1 κ hκ (y * g),
    fun r a b g => by simpa only [hecke_eq_sum, mul_assoc] using h.2 r a b (y * g)⟩

theorem integral (h : Eigen z V) {X : Type} [MeasurableSpace X] {μ : Measure X} {y : X → Local v n} {c : X → ℂ}
    (int : ∀ g, Integrable (fun x => V (y x * g) * c x) μ) : Eigen z fun g => ∫ x, V (y x * g) * c x ∂μ := by
  refine ⟨fun κ hκ g => by simp only [← mul_assoc, h.1 κ hκ], fun r a b g => ?_⟩
  rw [hecke_eq_sum, ← integral_finsetSum _ fun _ _ => int _, ← integral_const_mul, ← integral_const_mul]
  simp only [← sum_mul, ← mul_assoc, ← hecke_eq_sum, h.2 r a b]

theorem twist (h : Eigen z V) (Z : ℂˣ) : Eigen (fun i => z i * Z) fun g => (Z : ℂ) ^ order g * V g := by
  have zero {κ} (hκ : κ ∈ RamanujanSelberg.KO v n) := (mem_maximalCompact_iff_order_eq_zero.1 hκ).2
  refine ⟨fun κ hκ g => by simp [zero hκ, h.1 κ hκ], fun r a b g => ?_⟩
  have hom : MvPolynomial.eval (fun i => ((z i * Z : ℂˣ) : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) =
      MvPolynomial.eval (fun i => (z i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) * Z ^ r := by
    simp only [MvPolynomial.esymm, map_sum, sum_mul]
    exact sum_congr rfl fun s hs => by simp [prod_mul_distrib, (mem_powersetCard.1 hs).2]
  rw [hecke_eq_sum, sum_congr rfl (g := fun y => (Z : ℂ) ^ order g * Z ^ r * V (g * y.out)), ← mul_sum, ← hecke_eq_sum,
    h.2 r a b, hom]
  · ring
  intro y hy
  obtain ⟨κ, hκ, κ', hκ', e⟩ := exists_out_eq hy
  simp [e, zero hκ, zero hκ', zpow_add₀, Fin.card_filter_val_lt, b]

theorem sum_eq (h : Eigen z V) (h' : Eigen z V') (one : V' 1 = 1) {ι : Type} (s : Finset ι) (c : ι → ℂ) (y : ι → Local v n)
    (inv : ∀ V, Fixed (RamanujanSelberg.KO v n) V → ∀ κ ∈ RamanujanSelberg.KO v n, ∑ i ∈ s, c i * V (κ * y i) = ∑ i ∈ s, c i * V (y i)) :
    ∑ i ∈ s, c i * V (y i) = (∑ i ∈ s, c i * V' (y i)) * V 1 := by
  have : CompactSpace (RamanujanSelberg.KO v n) := isCompact_iff_compactSpace.1 isCompact_maximalCompact₇
  obtain ⟨μ, _, _⟩ : ∃ μ : Measure (RamanujanSelberg.KO v n), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant :=
    ⟨.haarMeasure ⊤, ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩, inferInstance⟩
  have : IsFiniteMeasureOnCompacts μ := ⟨fun _ _ => prob_le_one.trans_lt ENNReal.one_lt_top⟩
  have int {V : Local v n → ℂ} (h : Eigen z V) (g : Local v n) : Integrable (fun κ : RamanujanSelberg.KO v n => V (κ.1⁻¹ * g) * 1) μ := by
    have cont : Continuous fun κ : RamanujanSelberg.KO v n => κ.1⁻¹ * g := continuous_subtype_val.inv.mul_const g
    exact (((continuous_of_fixed h.1).comp cont).integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const 1
  have zonal (g : Local v n) : ∃ e, ∀ V, Eigen z V → ∫ κ : RamanujanSelberg.KO v n, V (κ.1⁻¹ * g) * 1 ∂μ = e * V 1 := by
    obtain ⟨t, ht, κ, e⟩ := exists_mem_orbit_torus (isUniformizer v) (g : _ ⧸ maximalCompact 𝒪 _ n)
    have bi {V} (h : Eigen z V) : ∀ a ∈ RamanujanSelberg.KO v n, ∀ b ∈ RamanujanSelberg.KO v n, ∀ g,
        ∫ κ : RamanujanSelberg.KO v n, V (κ.1⁻¹ * (a * g * b)) * 1 ∂μ = ∫ κ : RamanujanSelberg.KO v n, V (κ.1⁻¹ * g) * 1 ∂μ := fun a ha b hb g => by
      rw [← integral_mul_left_eq_self _ (⟨a, ha⟩ : RamanujanSelberg.KO v n)]
      simp [← mul_assoc, h.1 b hb]
    obtain ⟨d, hd⟩ : ∃ d, ∀ V, Eigen z V → ∫ κ : RamanujanSelberg.KO v n, V (κ.1⁻¹ * torusAt v t) * 1 ∂μ =
        d * ∫ κ : RamanujanSelberg.KO v n, V (κ.1⁻¹ * 1) * 1 ∂μ :=
      ⟨_, fun V h => macdonald_formula_of_isHeckeEigenfunction (isUniformizer v) (z := z)
        (ω := fun g => ∫ κ : RamanujanSelberg.KO v n, V (κ.1⁻¹ * g) * 1 ∂μ) (bi h) (h.integral (int h)).2 ht rfl⟩
    refine ⟨d, fun V h => ?_⟩
    have const (κ : RamanujanSelberg.KO v n) : V κ.1⁻¹ = V 1 := by simpa using h.1 _ (inv_mem κ.2) 1
    rw [← mul_inv_cancel_left (κ.1 * torusAt v t) g, bi h _ κ.2 ((κ.1 * torusAt v t)⁻¹ * g) (QuotientGroup.eq.1 e), hd V h]
    simp [const]
  choose e he using zonal
  have key {V} (h : Eigen z V) : ∑ i ∈ s, c i * V (y i) = (∑ i ∈ s, c i * e (y i)) * V 1 := by
    simp only [sum_mul, mul_assoc, ← he _ V h, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (int h _).const_mul _]
    simp [fun κ : RamanujanSelberg.KO v n => inv V h.1 _ (inv_mem κ.2)]
  rw [key h, key h', one, mul_one]

theorem hecke_one (h : Eigen z V) (a : Local v n) :
    heckeOperator (RamanujanSelberg.KO v n) a V 1 = heckeOperator (RamanujanSelberg.KO v n) a (sphericalVector 𝒪 (SymplecticTransfer.unif v) z) 1 * V 1 := by
  simpa only [hecke_eq_sum, one_mul] using h.sum_eq (eigen_sphericalVector z) (sphericalVector_one (isUniformizer v) z)
    (finite_orbit' a).toFinset (fun _ => 1) (·.out) fun V hV κ hκ => by
      simpa only [hecke_eq_sum, one_mul] using heckeOperator_mul_right hV a 1 hκ

theorem central_ne_zero (h : Eigen z V) (one : V 1 ≠ 0) (N : ℤ) : V (torusAt v fun _ => N) ≠ 0 := by
  have := h.sum_eq (eigen_sphericalVector z) (sphericalVector_one (isUniformizer v) z) {()} (fun _ => 1)
    (fun _ => torusAt v fun _ => N) fun V hV κ hκ => by
      rw [show κ * torusAt v (fun _ => N) = torusAt v (fun _ => N) * κ from Units.ext <| Matrix.ext fun i j => by
        rw [mul_torus_apply, torus_mul_apply, mul_comm], hV κ hκ]
  simp only [sum_singleton, one_mul, sphericalVector_torus (isUniformizer v), smul_eq_mul] at this
  exact this ▸ mul_ne_zero (mul_ne_zero (zpow_ne_zero _ sqrtCard_ne_zero) (Units.ne_zero _)) one

end Eigen

def IsLower (μ : Fin n → ℤ) (p : Local v n) : Prop :=
  ∀ i j, i ≤ j → p.val i j = if i = j then (SymplecticTransfer.unif v).val ^ μ i else 0

variable (v n) in
private theorem exists_flip : ∃ w ∈ RamanujanSelberg.KO v n, ∀ (g : Local v n) i j, (w * g * w⁻¹).val i j = g.val i.rev j.rev := by
  let w : Matrix (Fin n) (Fin n) (v.adicCompletion K) := Fin.revPerm.toPEquiv.toMatrix
  have sq : w * w = 1 := by rw [PEquiv.toMatrix_toPEquiv_mul]; ext1 i j; simp [w, one_apply]
  have int : SymplecticTransfer.IsIntegralMatrix₃ v w := fun i j => by simp only [w, PEquiv.toMatrix_apply]; split_ifs <;> simp
  refine ⟨⟨w, w, sq, sq⟩, mem_maximalCompact_iff_integral_inv.2 ⟨int, int⟩, fun g i j => ?_⟩
  change (w * g.val * w) i j = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl

theorem exists_isLower (g : Local v n) : ∃ μ, ∃ κ ∈ RamanujanSelberg.KO v n, IsLower μ (g * κ) := by
  obtain ⟨w, hw, flip⟩ := exists_flip v n
  obtain ⟨μ, ⟨u, hu, κ, hκ, e⟩, -⟩ := iwasawa_decomposition (isUniformizer v) (w⁻¹ * g)
  refine ⟨fun i => μ i.rev, (w * κ)⁻¹, inv_mem (mul_mem hw hκ), fun i j h => ?_⟩
  rw [show g * (w * κ)⁻¹ = w * (u * torusAt v μ) * w⁻¹ by rw [inv_mul_eq_iff_eq_mul.1 e]; group, flip, mul_torus_apply]
  obtain rfl | h := h.eq_or_lt
  · simp [hu.2 _]
  · simp [show u.val i.rev j.rev = 0 from hu.1 (Fin.rev_lt_rev.2 h), h.ne]

theorem IsLower.order_eq {μ : Fin n → ℤ} {p : Local v n} (h : IsLower μ p) : order p = ∑ i, μ i := by
  rw [← order_torusAt (v := v), order, order, torus_val, det_diagonal,
    det_of_lowerTriangular _ fun i j (lt : i < j) => by rw [h i j lt.le, if_neg lt.ne]]
  simp only [h _ _ le_rfl, if_true]

variable (v) in
theorem exists_lowerVector (z : Fin n → ℂˣ) : ∃ V : Local v n → ℂ, Eigen z V ∧ V 1 = 1 ∧
    ∀ μ p, IsLower μ p → V p = root v ^ twoRho μ * ∏ i, (z i : ℂ) ^ μ i := by
  obtain ⟨w, hw, flip⟩ := exists_flip v n
  have E := eigen_sphericalVector (v := v) fun i => z i.rev
  refine ⟨_, ⟨(E.left w).1, fun r a b g => ?_⟩, ?_, fun μ p h => ?_⟩
  · rw [(E.left w).2 r a b]
    conv_rhs => rw [← MvPolynomial.rename_esymm (Fin n) ℂ r Fin.revPerm, MvPolynomial.eval_rename]
    rfl
  · simpa [sphericalVector_one (isUniformizer v)] using E.1 w hw 1
  have uni : w * p * w⁻¹ * torusAt v (-fun i => μ i.rev) ∈ upperUnipotent _ n :=
    ⟨fun i j (lt : j < i) => by simp only [mul_torus_apply, flip, h _ _ (Fin.rev_le_rev.2 lt.le)]; simp [lt.ne'],
      fun i => by simp only [mul_torus_apply, flip, h _ _ le_rfl]; simp [zpow_ne_zero]⟩
  have := iwasawaExponent_eq (R := 𝒪) (isUniformizer v) uni hw fun i => μ i.rev
  simp only [torusAt, torus_neg, inv_mul_cancel_right] at this
  simp only [sphericalVector, this, sqrtCard_eq, smul_eq_mul, twoRho, ← sum_neg_distrib, Units.coe_prod,
    Units.val_zpow_eq_zpow_val]
  congr 1
  · refine congrArg _ (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_)
    rw [Fin.revPerm_apply, ← mul_neg, Fin.val_rev]
    congr 1; omega
  · exact Fintype.prod_equiv Fin.revPerm _ _ fun _ => rfl

variable {g p κ : Local v (k + l)} {m : Local v k × Local v l} {V₁ : Local v k → ℂ} {V₂ : Local v l → ℂ}

theorem IsLower.hasLevi {μ : Fin (k + l) → ℤ} (h : IsLower μ p) : ∃ m, HasLevi p m :=
  exists_hasLevi (Matrix.ext fun i j => (h _ _ (castAdd_lt_natAdd i j).le).trans (if_neg (castAdd_lt_natAdd i j).ne))

theorem exists_leviPart (g : Local v (k + l)) : ∃ m, ∃ κ ∈ RamanujanSelberg.KO v (k + l), HasLevi (g * κ) m :=
  let ⟨_, κ, hκ, h⟩ := exists_isLower g
  h.hasLevi.imp fun _ h => ⟨κ, hκ, h⟩

def leviPart (g : Local v (k + l)) : Local v k × Local v l := (exists_leviPart g).choose

theorem leviPart_spec (g : Local v (k + l)) : ∃ κ ∈ RamanujanSelberg.KO v (k + l), HasLevi (g * κ) (leviPart g) :=
  (exists_leviPart g).choose_spec

theorem blocks_mem (hg : g ∈ RamanujanSelberg.KO v (k + l)) (h₁ : b₁₁ g = m.1.val) (h₂ : b₂₂ g = m.2.val)
    (h₃ : b₁₁ g⁻¹ = (m.1⁻¹).val) (h₄ : b₂₂ g⁻¹ = (m.2⁻¹).val) : m.1 ∈ RamanujanSelberg.KO v k ∧ m.2 ∈ RamanujanSelberg.KO v l := by
  obtain ⟨a, b⟩ := mem_maximalCompact_iff_integral_inv.1 hg
  rw [mem_maximalCompact_iff_integral_inv, mem_maximalCompact_iff_integral_inv, ← h₁, ← h₂, ← h₃, ← h₄]
  exact ⟨⟨fun _ _ => a _ _, fun _ _ => b _ _⟩, fun _ _ => a _ _, fun _ _ => b _ _⟩

theorem levi_mem_maximalCompact (h₁ : m.1 ∈ RamanujanSelberg.KO v k) (h₂ : m.2 ∈ RamanujanSelberg.KO v l) : levi m ∈ RamanujanSelberg.KO v (k + l) := by
  have int {m : Local v k × Local v l} (h₁ : m.1 ∈ RamanujanSelberg.KO v k) (h₂ : m.2 ∈ RamanujanSelberg.KO v l) : SymplecticTransfer.IsIntegralMatrix₃ v (levi m).val := fun i j => by
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [entry₁₁, entry₁₂, entry₂₁, entry₂₂, b₁₁_levi, b₁₂_levi, b₂₁_levi, b₂₂_levi, Matrix.zero_apply, norm_zero,
        zero_le_one, (mem_maximalCompact_iff_integral_inv.1 h₁).1 _ _, (mem_maximalCompact_iff_integral_inv.1 h₂).1 _ _]
  exact mem_maximalCompact_iff_integral_inv.2 ⟨int h₁ h₂, levi.map_inv m ▸ int (inv_mem h₁) (inv_mem h₂)⟩

theorem HasLevi.leviPart_eq (h : HasLevi (g * κ) m) (hκ : κ ∈ RamanujanSelberg.KO v (k + l)) :
    ∃ a ∈ RamanujanSelberg.KO v k, ∃ b ∈ RamanujanSelberg.KO v l, leviPart g = (m.1 * a, m.2 * b) := by
  obtain ⟨κ', hκ', h'⟩ := leviPart_spec g
  have q := h.inv.mul h'
  obtain ⟨a, b⟩ := blocks_mem (by simpa [mul_assoc] using mul_mem (inv_mem hκ) hκ') q.1 q.3 q.inv.1 q.inv.3
  exact ⟨_, a, _, b, by simp⟩

def localModulus (m : Local v k × Local v l) : ℂ := root v ^ (l * order m.1 - k * order m.2)

def induced (V₁ : Local v k → ℂ) (V₂ : Local v l → ℂ) (g : Local v (k + l)) : ℂ :=
  localModulus (leviPart g) * V₁ (leviPart g).1 * V₂ (leviPart g).2

section

variable (h₁ : Fixed (RamanujanSelberg.KO v k) V₁) (h₂ : Fixed (RamanujanSelberg.KO v l) V₂)
include h₁ h₂

theorem induced_eq (h : HasLevi (g * κ) m) (hκ : κ ∈ RamanujanSelberg.KO v (k + l)) :
    induced V₁ V₂ g = localModulus m * V₁ m.1 * V₂ m.2 := by
  obtain ⟨a, ha, b, hb, e⟩ := h.leviPart_eq hκ
  simp [induced, e, localModulus, h₁ a ha, h₂ b hb, (mem_maximalCompact_iff_order_eq_zero.1 ha).2, (mem_maximalCompact_iff_order_eq_zero.1 hb).2]

theorem fixed_induced : Fixed (RamanujanSelberg.KO v (k + l)) (induced V₁ V₂) := fun κ hκ g =>
  let ⟨κ', hκ', h⟩ := leviPart_spec (g * κ)
  (induced_eq h₁ h₂ (mul_assoc g κ κ' ▸ h) (mul_mem hκ hκ')).symm

theorem induced_mul (h : HasLevi p m) (g : Local v (k + l)) :
    induced V₁ V₂ (p * g) = localModulus m * induced (fun y => V₁ (m.1 * y)) (fun y => V₂ (m.2 * y)) g := by
  obtain ⟨κ, hκ, h'⟩ := leviPart_spec g
  rw [induced_eq h₁ h₂ (mul_assoc p g κ ▸ h.mul h') hκ]
  simp only [induced, localModulus, Prod.fst_mul, Prod.snd_mul, order_mul, ← mul_assoc, ← zpow_add₀ (root_ne_zero v)]
  congr 3; ring

theorem hecke_induced_mul (h : HasLevi p m) (a : Local v (k + l)) : heckeOperator (RamanujanSelberg.KO v (k + l)) a (induced V₁ V₂) p =
    localModulus m * heckeOperator (RamanujanSelberg.KO v (k + l)) a (induced (fun y => V₁ (m.1 * y)) fun y => V₂ (m.2 * y)) 1 := by
  simp only [hecke_eq_sum, induced_mul h₁ h₂ h, mul_sum, one_mul]

private theorem hecke_induced_compact {b c} (hb : b ∈ RamanujanSelberg.KO v k) (hc : c ∈ RamanujanSelberg.KO v l) (a : Local v (k + l)) :
    heckeOperator (RamanujanSelberg.KO v (k + l)) a (induced (fun y => V₁ (b * y)) fun y => V₂ (c * y)) 1 =
      heckeOperator (RamanujanSelberg.KO v (k + l)) a (induced V₁ V₂) 1 := by
  rw [← heckeOperator_mul_right (fixed_induced h₁ h₂) a 1 (levi_mem_maximalCompact (m := (b, c)) hb hc), one_mul,
    hecke_induced_mul h₁ h₂ (hasLevi_levi _)]
  simp [localModulus, (mem_maximalCompact_iff_order_eq_zero.1 hb).2, (mem_maximalCompact_iff_order_eq_zero.1 hc).2]

end

variable {x : Fin k → ℂˣ} {y : Fin l → ℂˣ}

private theorem hecke_induced_one (h₁ : Eigen x V₁) (h₂ : Eigen y V₂) (a : Local v (k + l)) :
    heckeOperator (RamanujanSelberg.KO v (k + l)) a (induced V₁ V₂) 1 =
      heckeOperator (RamanujanSelberg.KO v (k + l)) a (sphericalVector 𝒪 (SymplecticTransfer.unif v) (Fin.append x y)) 1 * V₂ 1 * V₁ 1 := by
  obtain ⟨φ₁, e₁, o₁, v₁⟩ := exists_lowerVector v x
  obtain ⟨φ₂, e₂, o₂, v₂⟩ := exists_lowerVector v y
  obtain ⟨φ, e, o, val⟩ := exists_lowerVector v (Fin.append x y)
  have eq : induced φ₁ φ₂ = φ := by
    ext g
    obtain ⟨μ, κ, hκ, h⟩ := exists_isLower g
    obtain ⟨m, hm⟩ := h.hasLevi
    have l₁ : IsLower (fun i => μ (Fin.castAdd l i)) m.1 := fun i j le => by
      simpa only [entry₁₁, hm.1, Fin.castAdd_inj] using h (Fin.castAdd l i) (Fin.castAdd l j) le
    have l₂ : IsLower (fun i => μ (Fin.natAdd k i)) m.2 := fun i j le => by
      simpa only [entry₂₂, hm.3, Fin.natAdd_inj] using h _ _ ((Fin.natAdd_le_natAdd_iff k).2 le)
    have rho : twoRho μ = twoRho (fun i => μ (Fin.castAdd l i)) + twoRho (fun i => μ (Fin.natAdd k i)) +
        (l * order m.1 - k * order m.2) := by
      rw [← add_sub_assoc, add_right_comm, add_sub_assoc]
      simp only [l₁.order_eq, l₂.order_eq, twoRho, Fin.sum_univ_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;> simp <;> ring
    rw [induced_eq e₁.1 e₂.1 hm hκ, ← e.1 κ hκ, val _ _ h, v₁ _ _ l₁, v₂ _ _ l₂, rho]
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, zpow_add₀ (root_ne_zero v), localModulus]
    ring
  have s₁ := h₁.sum_eq e₁ o₁ (finite_orbit' a).toFinset (fun c => localModulus (leviPart c.out) * V₂ (leviPart c.out).2)
    (fun c => (leviPart c.out).1) fun V hV κ hκ => by
      simpa only [hecke_eq_sum, one_mul, induced, mul_right_comm _ (V₂ _)] using hecke_induced_compact hV h₂.1 hκ (one_mem _) a
  have s₂ := h₂.sum_eq e₂ o₂ (finite_orbit' a).toFinset (fun c => localModulus (leviPart c.out) * φ₁ (leviPart c.out).1)
    (fun c => (leviPart c.out).2) fun V hV κ hκ => by
      simpa only [hecke_eq_sum, one_mul, induced] using hecke_induced_compact e₁.1 hV (one_mem _) hκ a
  have s := e.hecke_one a
  rw [o, mul_one, ← eq] at s
  simp only [mul_right_comm _ (V₂ (leviPart _).2)] at s₁
  rw [← s]
  simp only [hecke_eq_sum, one_mul, induced, s₁, s₂]

theorem Eigen.induced (h₁ : Eigen x V₁) (h₂ : Eigen y V₂) : Eigen (Fin.append x y) (induced V₁ V₂) := by
  refine ⟨fixed_induced h₁.1 h₂.1, fun r a b g => ?_⟩
  obtain ⟨κ, hκ, h⟩ := leviPart_spec g
  rw [← heckeOperator_mul_right (fixed_induced h₁.1 h₂.1) _ g hκ, hecke_induced_mul h₁.1 h₂.1 h,
    hecke_induced_one (h₁.left _) (h₂.left _), (eigen_sphericalVector _).2 r a b, sphericalVector_one (isUniformizer v)]
  simp only [Eisenstein.induced, mul_one]
  ring

end FontaineMazurTheory.Automorphy.Eisenstein
