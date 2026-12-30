import Gln.GaussianModel.SteinbergForms.Model.Group
import Gln.GaussianModel.SteinbergForms.Model.RealFactorGroup
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace SteinbergForms
open Matrix NumberField
open scoped MatrixGroups

namespace Cartan
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_singular (a : Matrix ι ι ℂ) : ∃ (g h : unitaryGroup ι ℂ) (s : ι → ℝ), 0 ≤ s ∧ a * h.1 = g.1 * diagonal fun j => (s j : ℂ) := by
  have H := isHermitian_conjTranspose_mul_self a
  obtain ⟨h, s, p, d⟩ : ∃ (h : unitaryGroup ι ℂ) (s : ι → ℝ), 0 ≤ s ∧ (a * h.1)ᴴ * (a * h.1) = diagonal fun j => (s j : ℂ) ^ 2 := by
    refine ⟨H.eigenvectorUnitary, fun j => √(H.eigenvalues j), fun _ => Real.sqrt_nonneg _, ?_⟩
    convert H.conjStarAlgAut_star_eigenvectorUnitary using 1
    · simp [mul_assoc, star_eq_conjTranspose]
    · congr 1; ext j; simp [← Complex.ofReal_pow, Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg a j)]
  let c j : EuclideanSpace ℂ ι := .toLp 2 fun i => (a * h.1) i j
  have o i j : inner ℂ (c i) (c j) = if i = j then (s i : ℂ) ^ 2 else 0 := by
    rw [← diagonal_apply fun j => (s j : ℂ) ^ 2, ← d, mul_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  obtain ⟨b, e⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ) (v := fun j => (s j : ℂ)⁻¹ • c j) (s := {j | s j ≠ 0})
    (by simp) <| orthonormal_iff_ite.2 fun ⟨i, p⟩ ⟨j, q⟩ => by
      change inner ℂ ((s i : ℂ)⁻¹ • c i) ((s j : ℂ)⁻¹ • c j) = _
      have : (s j : ℂ) ≠ 0 := mod_cast q
      simp only [inner_smul_left, inner_smul_right, o, Subtype.mk.injEq, map_inv₀, Complex.conj_ofReal]
      split_ifs with k; exacts [by subst k; field_simp, by simp]
  refine ⟨⟨_, (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, h, s, p, ext fun i j => ?_⟩
  rw [mul_diagonal]; change c j i = b j i * _
  by_cases z : s j = 0
  · simp [z, (inner_self_eq_zero (𝕜 := ℂ)).1 ((o j j).trans (by simp [z]))]
  · have : (s j : ℂ) ≠ 0 := mod_cast z
    rw [e j z, PiLp.smul_apply, smul_eq_mul]; field_simp

variable (ι) in
def SU : Subgroup (SpecialLinearGroup ι ℂ) := (unitaryGroup ι ℂ).units.comap SpecialLinearGroup.toGL

theorem mem_specialUnitary {g : SpecialLinearGroup ι ℂ} : g ∈ SU ι ↔ g.1 ∈ unitaryGroup ι ℂ :=
  ⟨And.left, fun h => ⟨h, show g.toGL⁻¹.1 ∈ unitaryGroup ι ℂ from Units.inv_eq_of_mul_eq_one_left (u := g.toGL) h.1 ▸ Unitary.star_mem h⟩⟩

theorem isCompact_specialUnitary : IsCompact (SU ι : Set (SpecialLinearGroup ι ℂ)) := by
  rw [show (SU ι : Set (SpecialLinearGroup ι ℂ)) = {g | g.1 ∈ unitaryGroup ι ℂ} from Set.ext fun _ => mem_specialUnitary]
  exact SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage <| (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary
    fun _ h i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary h i j)

def IsPositive (g : SpecialLinearGroup ι ℂ) : Prop := ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ g.1 = diagonal fun j => (s j : ℂ)

theorem exists_eq [Nonempty ι] (a : SpecialLinearGroup ι ℂ) : ∃ u ∈ SU ι, ∃ w ∈ SU ι, ∃ h, IsPositive h ∧ u * h * w = a := by
  obtain ⟨g, h, s, p, e⟩ := exists_singular a.1
  have one (g : unitaryGroup ι ℂ) : ‖g.1.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary g.2)
  have d : h.1.det = g.1.det * (∏ i, s i : ℝ) := by simpa using congrArg det e
  have prod : ∏ i, s i = 1 := by
    simpa only [norm_mul, one, one_mul, Complex.norm_of_nonneg (Finset.prod_nonneg fun i _ => p i)] using congrArg norm d.symm
  rw [prod, Complex.ofReal_one, mul_one] at d
  obtain ⟨c, r⟩ := IsAlgClosed.exists_pow_nat_eq g.1.det⁻¹ (Fintype.card_pos (α := ι))
  have u : c ∈ unitary ℂ := Unitary.mem_iff_star_mul_self.2 <| by
    simp [Complex.conj_mul', (pow_eq_one_iff_of_nonneg (norm_nonneg c) Fintype.card_ne_zero).1 (by simpa [one] using congrArg norm r)]
  have z : g.1.det ≠ 0 := norm_ne_zero_iff.1 (by simp [one])
  let D : SpecialLinearGroup ι ℂ := ⟨diagonal fun j => (s j : ℂ), by simp [← Complex.ofReal_prod, prod]⟩
  let U : SpecialLinearGroup ι ℂ := ⟨c • g.1, by simp [r, z]⟩
  let W : SpecialLinearGroup ι ℂ := ⟨c • h.1, by simp [r, d, z]⟩
  exact ⟨U, mem_specialUnitary.2 (Unitary.smul_mem_of_mem u g.2), W⁻¹, inv_mem (mem_specialUnitary.2 (Unitary.smul_mem_of_mem u h.2)), D,
    ⟨s, fun i => (p i).lt_of_ne' (Finset.prod_ne_zero_iff.1 (prod ▸ one_ne_zero) i (Finset.mem_univ _)), rfl⟩,
    mul_inv_eq_of_eq_mul (Subtype.ext (show c • g.1 * diagonal _ = a.1 * c • h.1 by simp [e]))⟩

theorem mem_center {g : SpecialLinearGroup ι ℂ} (h : ∀ d, d * g * d⁻¹ ∈ SU ι) : g ∈ Subgroup.center _ := by
  have k (d : SpecialLinearGroup ι ℂ) : star d.1 * d.1 ∈ Subalgebra.centralizer ℂ {g.1} := by
    rintro _ rfl
    have a := (mem_specialUnitary.1 (by simpa using h 1 : g ∈ SU ι)).2
    have b := (mem_specialUnitary.1 (h d)).1
    have e : (d * g * d⁻¹).1 * d.1 = d.1 * g.1 := congrArg Subtype.val (inv_mul_cancel_right (d * g) d)
    generalize (d * g * d⁻¹).1 = y at b e
    have := congrArg (fun x => g.1 * (star x * x)) e
    simp only [star_mul, mul_assoc] at this
    rwa [← mul_assoc (star y), b, ← mul_assoc g.1 (star g.1), a, one_mul, one_mul, ← mul_assoc _ d.1] at this
  obtain ⟨r, e⟩ := mem_range_scalar_of_commute_single (M := g.1) fun i j d => by
    have k (a : ℂ) := k (.transvection d a)
    refine ((?_ : single i j 1 ∈ Subalgebra.centralizer ℂ {g.1}) _ rfl).symm
    convert Subalgebra.smul_mem _ (sub_mem (sub_mem (k 1) (k (-1))) (Subalgebra.smul_mem _ (sub_mem (k .I) (k (-.I))) Complex.I)) (4⁻¹ : ℂ)
    have t (a : ℂ) : (SpecialLinearGroup.transvection d a).1 = 1 + a • single i j 1 := by simp [SpecialLinearGroup.transvection, transvection]
    simp only [t, star_add, star_one, star_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm]
    match_scalars <;> simp [Complex.ext_iff] <;> norm_num
  exact Subgroup.mem_center_iff.2 fun y => Subtype.ext (e ▸ scalar_commute r (Commute.all r) y.1 : Commute g.1 y.1).symm.eq

theorem IsPositive.eq_one {g : SpecialLinearGroup ι ℂ} (p : IsPositive g) {K} (c : IsCompact K) (h : ∀ k : ℕ, g ^ k ∈ K) : g = 1 := by
  obtain ⟨s, p, e⟩ := p
  have le (i) : s i ≤ 1 := le_of_not_gt fun l => by
    obtain ⟨C, b⟩ := c.bddAbove_image (f := fun g : SpecialLinearGroup ι ℂ => ‖g.1 i i‖) (continuous_subtype_val.matrix_elem i i).norm.continuousOn
    obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt C l
    exact lt.not_ge (by simpa [e, diagonal_pow, abs_of_pos (p i)] using b ⟨_, h k, rfl⟩)
  have d : ∏ i, s i = 1 := Complex.ofReal_injective (by simpa [e] using g.2)
  have one (i) : s i = 1 := (le i).eq_or_lt.resolve_right fun l =>
    (Finset.prod_lt_prod₀ (fun i _ => p i) (fun i _ => le i) ⟨i, Finset.mem_univ _, l⟩).ne (by simpa using d)
  exact Subtype.ext (by simp [e, one])

end Cartan

variable [Datum]

abbrev ArchimedeanGroup.centre : Subgroup ArchimedeanGroup := .pi .univ fun _ => .center _

instance : ArchimedeanGroup.centre.Normal := ⟨fun _ h g w m => Subgroup.Normal.conj_mem inferInstance _ (h w m) (g w)⟩

instance : IsClosed (ArchimedeanGroup.centre : Set ArchimedeanGroup) := isClosed_set_pi fun _ _ => Subgroup.centralizer_univ (G := SL(n, ℂ)) ▸ Set.isClosed_centralizer _

theorem Full.addr_realUnit (x : Full D) : Full.addr (Adelic.realUnit ∅ • x) = Adelic.realUnit lams • Full.addr x := by
  rw [Full.addr_smul, Adelic.realUnit, Away.restrict_proj]; rfl

theorem Full.realPart_toG_eq_one {g : NormOneGroup D FullAdeleRing} : G.realPart (Full.toG g) = 1 ↔ G.realPart g = 1 := by
  rw [G.realPart_eq_one, G.realPart_eq_one, Addr.mem_finite, Addr.mem_finite, Full.val_toG, ← map_one Full.addr, ← map_sub, Full.addr_apply, ← map_smul,
    map_eq_zero_iff _ agree.injective, ← smul_zero (Adelic.realUnit lams), ← smul_zero (A := Full D) (Adelic.realUnit ∅), Addr.realUnit_smul_eq_iff,
    Addr.realUnit_smul_eq_iff]
  simp only [Alg.coord_map, Away.inf_restrict, map_zero, Pi.zero_apply]

theorem exists_realAgree : ∃ e : ArchimedeanGroup ≃ₜ* ArchimedeanGroup, ∀ g, e (G.realPart g) = G.realPart (Full.toG g) := by
  let e : ArchimedeanGroup →* ArchimedeanGroup := G.realPart.comp (Full.toG.comp (NormOneGroup.real D ∅))
  have k (g) : e (G.realPart g) = G.realPart (Full.toG g) := inv_mul_eq_one.1 <| by
    simpa [e] using (Full.realPart_toG_eq_one (g := (NormOneGroup.real D ∅ (G.realPart g))⁻¹ * g)).2 (by simp)
  exact ⟨equivOfBijective e (G.continuous_realPart.comp (Full.continuous_toG.comp G.continuous_real))
    ⟨(injective_iff_map_eq_one e).2 fun g h => by simpa using Full.realPart_toG_eq_one.1 h,
      fun g => (Full.toG_surjective (G.real g)).elim fun x h => ⟨_, (k x).trans (by simp [h])⟩⟩, k⟩

def realAgree : ArchimedeanGroup ≃ₜ* ArchimedeanGroup := exists_realAgree.choose

theorem Full.realPart_toG (g) : G.realPart (Full.toG g) = realAgree (G.realPart g) := (exists_realAgree.choose_spec g).symm

theorem Full.toG_real (g) : Full.toG (NormOneGroup.real D ∅ g) = G.real (realAgree g) := G.ext_real (by simp [Full.realPart_toG]) fun v h => by
  rw [Full.val_toG, G.val_real, ← realMat_realAddr (B := D) (S := ∅) fun w => (g w).1 - 1, realAddr_realMat, map_add, Full.addr_realUnit]; simp

def realFactor : RealFactor LeafGroup where
  R := ArchimedeanGroup ⧸ ArchimedeanGroup.centre
  incl := ⟨QuotientGroup.lift _ (G.toGc.comp G.real) fun g h =>
    G.toGc_eq_one.2 (G.mem_unseen.2 ⟨fun w => by rw [G.realPart_real]; exact h w trivial, fun _ _ _ => ⟨1, by simp⟩, by simp⟩),
    QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 (G.continuous_toGc.comp G.continuous_real)⟩
  proj := ⟨QuotientGroup.map (unseen.subgroupOf G) _ G.realPart fun _ h w _ => (G.mem_unseen.1 h).1 w,
    G.isOpenQuotientMap_toGc.continuous_comp_iff.1 (QuotientGroup.continuous_mk.comp G.continuous_realPart)⟩
  proj_incl := QuotientGroup.mk_surjective.forall.2 fun g => congrArg QuotientGroup.mk (G.realPart_real g)
  conj_incl := G.toGc_surjective.forall.2 fun h => QuotientGroup.mk_surjective.forall.2 fun g => congrArg G.toGc (G.conj_real h g)
  U := (Subgroup.pi .univ fun _ => Cartan.SU _).map ((QuotientGroup.mk' _).comp realAgree.toMonoidHom)
  compact := (isCompact_univ_pi fun _ => Cartan.isCompact_specialUnitary).image (QuotientGroup.continuous_mk.comp (map_continuous realAgree))

def ArchimedeanGroup.toReal : ArchimedeanGroup →* realFactor.R := QuotientGroup.mk' ArchimedeanGroup.centre

theorem ArchimedeanGroup.toReal_surjective : Function.Surjective ArchimedeanGroup.toReal := QuotientGroup.mk_surjective

theorem ArchimedeanGroup.toReal_eq_one {g : ArchimedeanGroup} : ArchimedeanGroup.toReal g = 1 ↔ ∀ w, g w ∈ Subgroup.center _ :=
  (QuotientGroup.eq_one_iff (N := ArchimedeanGroup.centre) g).trans Set.mem_univ_pi

@[simp] theorem realFactor_incl (g) : realFactor.incl (ArchimedeanGroup.toReal g) = G.toGc (G.real g) := rfl
@[simp] theorem realFactor_proj (g) : realFactor.proj (G.toGc g) = ArchimedeanGroup.toReal (G.realPart g) := rfl

def ArchimedeanGroup.ofD : ArchimedeanGroup →* realFactor.R := ArchimedeanGroup.toReal.comp realAgree.toMonoidHom

theorem ArchimedeanGroup.ofD_surjective : Function.Surjective ArchimedeanGroup.ofD := ArchimedeanGroup.toReal_surjective.comp realAgree.surjective

theorem ArchimedeanGroup.ofD_eq_one {g : ArchimedeanGroup} : ArchimedeanGroup.ofD g = 1 ↔ ∀ w, g w ∈ Subgroup.center _ := by
  have k (g : ArchimedeanGroup) : (∀ w, g w ∈ Subgroup.center _) ↔ ∀ y, y * g = g * y :=
    ⟨fun h y => funext fun w => Subgroup.mem_center_iff.1 (h w) _, fun h w => Subgroup.mem_center_iff.2 fun y => congrFun (h fun _ => y) w⟩
  refine (ArchimedeanGroup.toReal_eq_one (g := realAgree g)).trans ?_
  rw [k, k, realAgree.surjective.forall]
  exact forall_congr' fun y => .trans (by simp) (realAgree.injective.eq_iff (a := y * g) (b := g * y))

theorem incl_ofD (g) : realFactor.incl (ArchimedeanGroup.ofD g) = G.toGc (Full.toG (NormOneGroup.real D ∅ g)) := congrArg G.toGc (Full.toG_real g).symm
theorem proj_toG (g) : realFactor.proj (G.toGc (Full.toG g)) = ArchimedeanGroup.ofD (G.realPart g) := congrArg ArchimedeanGroup.toReal (Full.realPart_toG g)

theorem mem_realFactor_U {u} : u ∈ realFactor.U ↔ ∃ g : ArchimedeanGroup, (∀ w, g w ∈ Cartan.SU _) ∧ ArchimedeanGroup.ofD g = u :=
  exists_congr fun _ => and_congr_left' Set.mem_univ_pi

theorem exists_cartan (r : realFactor.R) : ∃ u ∈ realFactor.U, ∃ v ∈ realFactor.U, ∃ h : ArchimedeanGroup, (∀ w, Cartan.IsPositive (h w)) ∧ u * ArchimedeanGroup.ofD h * v = r := by
  obtain ⟨g, rfl⟩ := ArchimedeanGroup.ofD_surjective r
  choose u a v b h p e using fun w => Cartan.exists_eq (g w)
  exact ⟨_, mem_realFactor_U.2 ⟨u, a, rfl⟩, _, mem_realFactor_U.2 ⟨v, b, rfl⟩, h, p, by rw [← map_mul, ← map_mul]; exact congrArg _ (funext e)⟩

theorem realFactor_eq_one {r : realFactor.R} (h : ∀ d, d * r * d⁻¹ ∈ realFactor.U) : r = 1 := by
  obtain ⟨g, rfl⟩ := ArchimedeanGroup.ofD_surjective r
  refine ArchimedeanGroup.ofD_eq_one.2 fun w => Cartan.mem_center fun d => ?_
  obtain ⟨u, m, e⟩ := mem_realFactor_U.1 (h (ArchimedeanGroup.ofD fun _ => d))
  rw [← map_inv, ← map_mul, ← map_mul, ← inv_mul_eq_one, ← map_inv, ← map_mul, ArchimedeanGroup.ofD_eq_one] at e
  obtain ⟨r, one, s⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (e w)
  refine (mul_mem_cancel_left (inv_mem (m w))).1 (Cartan.mem_specialUnitary.2 (Eq.subst (motive := (· ∈ unitaryGroup (Fin n) ℂ)) s ?_))
  simp [mem_unitaryGroup_iff', star_eq_conjTranspose, Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one one Fintype.card_ne_zero]

theorem le_realFactor_U {H : Subgroup realFactor.R} (l : realFactor.U ≤ H) {K} (c : IsCompact K) (b : (H : Set realFactor.R) ⊆ K) : H ≤ realFactor.U := by
  intro r m
  obtain ⟨u, p, v, q, h, pos, rfl⟩ := exists_cartan r
  rw [mul_mem_cancel_right (l q), mul_mem_cancel_left (l p)] at m
  have : Finite (Subgroup.center SL(n, ℂ)) := .of_equiv _ (SpecialLinearGroup.center_equiv_rootsOfUnity' 0).toEquiv.symm
  have z : (ArchimedeanGroup.centre : Set ArchimedeanGroup).Finite := .pi fun _ => Set.toFinite (Subgroup.center SL(n, ℂ) : Set SL(n, ℂ))
  have proper : IsProperMap ArchimedeanGroup.toReal := isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe z.isCompact, ArchimedeanGroup.toReal_surjective.forall.2 fun g =>
      ((z.image (g * ·)).subset fun x (e : ArchimedeanGroup.toReal x = _) =>
        ⟨g⁻¹ * x, fun w _ => (ArchimedeanGroup.toReal_eq_one (g := g⁻¹ * x)).1 (by simp [e]) w, by simp⟩).isCompact⟩
  have proper : IsProperMap ArchimedeanGroup.ofD := proper.comp realAgree.toHomeomorph.isProperMap
  obtain rfl : h = 1 := funext fun w => (pos w).eq_one ((proper.isCompact_preimage c).image (continuous_apply w)) fun k =>
    ⟨h ^ k, b (by simpa using pow_mem m k), rfl⟩
  simpa using mul_mem p q

end SteinbergForms
