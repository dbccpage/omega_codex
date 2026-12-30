import Gln.Reciprocity.FontaineMazur.Automorphy.Adeles
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.ForMathlib.NumberTheory.SphericalFunctions.Satake

noncomputable section

open NumberField IsDedekindDomain Matrix Finset Science.SphericalFunctions
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Hecke

variable {K : Type} [Field K] [NumberField K] (v : Place K) {n : ℕ}

abbrev Local (n : ℕ) := GL (Fin n) (v.adicCompletion K)

local notation "𝒪" => v.adicCompletionIntegers K

theorem two_le_q : 2 ≤ RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem one_lt_q : 1 < RamanujanSelberg.q v := one_lt_two.trans_le (two_le_q v)

theorem q_pos : 0 < RamanujanSelberg.q v := one_pos.trans (one_lt_q v)

instance instFiniteResidueFieldSubtypeAdicCompletionRingOfIntegersMemValuationSubringAdicCompletionIntegers_reciprocity : Finite (IsLocalRing.ResidueField 𝒪) :=
  Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res]; exact (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne_bot)

def root : ℂ := √(RamanujanSelberg.q v)

theorem sqrtCard_eq : sqrtCard 𝒪 = root v := by rw [sqrtCard, AutomorphyLiftingStatement.card_res]; rfl

theorem root_ne_zero : root v ≠ 0 := sqrtCard_eq v ▸ sqrtCard_ne_zero

theorem root_sq : root v ^ 2 = RamanujanSelberg.q v := by rw [root, ← Complex.ofReal_pow, Real.sq_sqrt (q_pos v).le]

theorem root_eq_exp : root v = Real.exp (Real.log (RamanujanSelberg.q v) / 2) := by rw [Real.exp_half, Real.exp_log (q_pos v), root]

theorem norm_inv_root_pow_le (m : ℕ) : ‖(root v ^ m)⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_pow, root, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_sqrt.2 (one_lt_q v).le))

theorem norm_eq_zpow {x : v.adicCompletion K} (hx : x ≠ 0) : ‖x‖ = RamanujanSelberg.q v ^ WithZero.log (Valued.v x) := by
  have h : Valued.v x ≠ 0 := by simpa
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ h, WithZero.toAdd_unzero_eq_log]; simp [RamanujanSelberg.q]

theorem norm_unif : ‖(SymplecticTransfer.unif v).val‖ = (RamanujanSelberg.q v)⁻¹ := by simpa using! RankinSelbergTheory.SphericalWhittaker.norm_uniformizer_pow₅ (v := v) 1

theorem unif_unif : RamanujanSelberg.Unif v (SymplecticTransfer.unif v) := by
  have h := norm_unif v
  rw [norm_eq_zpow v (SymplecticTransfer.unif v).ne_zero, ← _root_.zpow_neg_one, zpow_right_inj₀ (q_pos v) (one_lt_q v).ne'] at h
  rw [RamanujanSelberg.Unif, ← h, WithZero.exp_log (by simp)]

theorem isUniformizer : IsUniformizer 𝒪 (SymplecticTransfer.unif v) := by
  have h : Valued.v (SymplecticTransfer.unif v).val = _ := unif_unif v
  refine ⟨⟨SymplecticTransfer.unif v, h.trans_le (by decide)⟩, ⟨?_, fun a b e => ?_⟩, rfl⟩ <;>
    simp only [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  · rw [h]; decide
  have ha : Valued.v a.1 ≤ 1 := a.2
  have hb : Valued.v b.1 ≤ 1 := b.2
  rw [show (SymplecticTransfer.unif v).val = a.1 * b.1 from congrArg Subtype.val e, map_mul] at h
  generalize Valued.v a.1 = x at *
  generalize Valued.v b.1 = y at *
  induction x using WithZero.expRecOn with | zero => exact absurd h.symm (by simp) | exp x => ?_
  induction y using WithZero.expRecOn with | zero => exact absurd h.symm (by simp) | exp y => ?_
  simp only [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj, WithZero.exp_le_exp] at *
  omega

abbrev torusAt (μ : Fin n → ℤ) : Local v n := torus (SymplecticTransfer.unif v) μ

theorem torusAt_eq (μ : Fin n → ℤ) : torusAt v μ = SymplecticTransfer.tμ n v μ := Units.ext rfl

variable {v} {g h k : Local v n}

theorem mem_upperUnipotent : g ∈ upperUnipotent (v.adicCompletion K) n ↔ SymplecticTransfer.UniT g :=
  ⟨fun H i j le => le.eq_or_lt.elim (fun e => by simp [e, H.2, Matrix.one_apply]) fun lt => by rw [H.1 lt, one_apply_ne lt.ne'],
    fun H => ⟨fun i j (lt : j < i) => by rw [H i j lt.le, one_apply_ne lt.ne'], fun i => by simp [H i i le_rfl]⟩⟩

def order (g : Local v n) : ℤ := -WithZero.log (Valued.v g.val.det)

theorem norm_det (g : Local v n) : ‖g.val.det‖ = RamanujanSelberg.q v ^ (-order g) := by
  rw [order, neg_neg, norm_eq_zpow v g.det_ne_zero]

theorem order_eq_iff {m : ℤ} : order g = m ↔ ‖g.val.det‖ = RamanujanSelberg.q v ^ (-m) := by
  rw [norm_det, zpow_right_inj₀ (q_pos v) (one_lt_q v).ne', neg_inj]

@[simp] theorem order_one : order (1 : Local v n) = 0 := by simp [order]

@[simp] theorem order_mul (g h : Local v n) : order (g * h) = order g + order h := by
  rw [order_eq_iff, Units.val_mul, det_mul, norm_mul, norm_det, norm_det, neg_add, zpow_add₀ (q_pos v).ne']

@[simp] theorem order_inv (g : Local v n) : order g⁻¹ = -order g :=
  eq_neg_of_add_eq_zero_left (by rw [← order_mul, inv_mul_cancel, order_one])

@[simp] theorem order_dual (g : Local v n) : order (dual g) = -order g := by
  rw [← order_inv, order, order, ← det_transpose (g⁻¹).val]; rfl

theorem zpow_sum' {A : Type} [CommGroupWithZero A] {a : A} (ha : a ≠ 0) {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    a ^ ∑ i ∈ s, f i = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.cons_induction <;> simp [zpow_add₀ ha, *]

@[simp] theorem order_torusAt (μ : Fin n → ℤ) : order (torusAt v μ) = ∑ i, μ i := by
  simp [order_eq_iff, torus_val, norm_unif, zpow_sum' (q_pos v).ne']

theorem mem_maximalCompact_iff_integral_inv : g ∈ RamanujanSelberg.KO v n ↔ SymplecticTransfer.IsIntegralMatrix₃ v g.val ∧ SymplecticTransfer.IsIntegralMatrix₃ v (g⁻¹).val := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, SymplecticTransfer.mem_integralGLSubgroup]

theorem mem_maximalCompact_iff_order_eq_zero : g ∈ RamanujanSelberg.KO v n ↔ SymplecticTransfer.IsIntegralMatrix₃ v g.val ∧ order g = 0 := by simp [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, SymplecticTransfer.mem_integralGL_iff_norm_det, order_eq_iff]

theorem dual_mem_maximalCompact₂ (hk : k ∈ RamanujanSelberg.KO v n) : dual k ∈ RamanujanSelberg.KO v n :=
  mem_maximalCompact_iff_integral_inv.2 ⟨fun i j => (mem_maximalCompact_iff_integral_inv.1 hk).2 j i, fun i j => (mem_maximalCompact_iff_integral_inv.1 hk).1 j i⟩

theorem integral_mul (hg : SymplecticTransfer.IsIntegralMatrix₃ v g.val) (hh : SymplecticTransfer.IsIntegralMatrix₃ v h.val) : SymplecticTransfer.IsIntegralMatrix₃ v (g * h).val := fun i j =>
  (RamanujanSelberg.HeckeCosetSatake.nle _).2 (sum_mem fun l _ => mul_mem ((RamanujanSelberg.HeckeCosetSatake.nle _).1 (hg i l)) ((RamanujanSelberg.HeckeCosetSatake.nle _).1 (hh l j)))

@[simp] theorem dual_torusAt (μ : Fin n → ℤ) : dual (torusAt v μ) = torusAt v (-μ) := by
  rw [torusAt, torusAt, torus_neg]; exact Units.ext (diagonal_transpose _)

theorem exists_dual_eq (g : Local v n) : ∃ k ∈ RamanujanSelberg.KO v n, ∃ k' ∈ RamanujanSelberg.KO v n, (dual g)⁻¹ = k * g * k' := by
  obtain ⟨k, hk, μ, k', hk', rfl⟩ := LocalHarmonicAnalysis.Sph.cartan_dom g
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hk hk'
  refine ⟨(k * dual k')⁻¹, inv_mem (mul_mem hk (dual_mem_maximalCompact₂ hk')), (dual k * k')⁻¹,
    inv_mem (mul_mem (dual_mem_maximalCompact₂ hk) hk'), ?_⟩
  rw [← torusAt_eq, map_mul, map_mul, dual_torusAt, torusAt, torusAt, torus_neg]; group

variable (v n) in
def layer (m : ℕ) : Set (Local v n) := {g | SymplecticTransfer.IsIntegralMatrix₃ v g.val ∧ order g = m}

variable {m m' : ℕ}

theorem mem_layer_zero : g ∈ layer v n 0 ↔ g ∈ RamanujanSelberg.KO v n := mem_maximalCompact_iff_order_eq_zero.symm

theorem mul_mem_layer (hg : g ∈ layer v n m) (hh : h ∈ layer v n m') : g * h ∈ layer v n (m + m') :=
  ⟨integral_mul hg.1 hh.1, by simp [hg.2, hh.2]⟩

theorem mem_layer_of_eq (hg : g ∈ layer v n m) (e : (g : _ ⧸ RamanujanSelberg.KO v n) = h) : h ∈ layer v n m := by
  simpa using mul_mem_layer hg (mem_layer_zero.2 (QuotientGroup.eq.1 e))

theorem hermite_mem_layer {μ : Fin n → ℕ} (H : RankinSelbergTheory.SphericalWhittaker.IsHermiteNormalForm μ g) : g ∈ layer v n (∑ i, μ i) :=
  ⟨H.int, order_eq_iff.2 (by rw [H.det, _root_.zpow_neg, zpow_natCast, inv_pow]; rfl)⟩

theorem exists_hermite (hg : SymplecticTransfer.IsIntegralMatrix₃ v g.val) : ∃ (μ : Fin n → ℕ) (h : Local v n), RankinSelbergTheory.SphericalWhittaker.IsHermiteNormalForm μ h ∧ (h : Local v n ⧸ RamanujanSelberg.KO v n) = g := by
  simp only [QuotientGroup.eq]; simp only [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact RankinSelbergTheory.SphericalWhittaker.exists_isHermiteNormalForm hg

theorem exists_mem_layer (hg : SymplecticTransfer.IsIntegralMatrix₃ v g.val) : ∃ m, g ∈ layer v n m :=
  let ⟨_, _, H, e⟩ := exists_hermite hg
  ⟨_, mem_layer_of_eq (hermite_mem_layer H) e⟩

variable (v n) in
def layerCosets (m : ℕ) : Finset (Local v n ⧸ RamanujanSelberg.KO v n) :=
  ((piAntidiag univ m).sigma (RankinSelbergTheory.SphericalWhittaker.HeckeCosetRepresentatives₆ (n := n) v)).image fun x => QuotientGroup.mk x.2

theorem mem_layerCosets : (g : _ ⧸ RamanujanSelberg.KO v n) ∈ layerCosets v n m ↔ g ∈ layer v n m := by
  simp only [layerCosets, mem_image, mem_sigma, mem_piAntidiag, mem_univ, implies_true, and_true, RankinSelbergTheory.SphericalWhittaker.mem_Hs]
  refine ⟨fun ⟨x, H, e⟩ => H.1 ▸ mem_layer_of_eq (hermite_mem_layer H.2) e, fun hg => ?_⟩
  obtain ⟨μ, h, H, e⟩ := exists_hermite hg.1
  exact ⟨⟨μ, h⟩, ⟨Nat.cast_injective ((mem_layer_of_eq (hermite_mem_layer H) e).2.symm.trans hg.2), H⟩, e⟩

theorem smul_mem_layerCosets : ∀ k ∈ RamanujanSelberg.KO v n, ∀ c ∈ layerCosets v n m, k • c ∈ layerCosets v n m := fun k hk c =>
  QuotientGroup.induction_on c fun _ hg =>
    mem_layerCosets.2 (zero_add m ▸ mul_mem_layer (mem_layer_zero.2 hk) (mem_layerCosets.1 hg))

theorem sum_layerCosets {A : Type} [AddCommMonoid A] (f : Local v n ⧸ RamanujanSelberg.KO v n → A) :
    ∑ c ∈ layerCosets v n m, f c = ∑ μ ∈ piAntidiag univ m, ∑ h ∈ RankinSelbergTheory.SphericalWhittaker.HeckeCosetRepresentatives₆ (n := n) v μ, f h := by
  rw [layerCosets, sum_image, sum_sigma]
  rintro ⟨μ, g⟩ hg ⟨ν, h⟩ hh e
  obtain ⟨e, e'⟩ := (RankinSelbergTheory.SphericalWhittaker.mem_Hs.1 (mem_sigma.1 hg).2).uniq (RankinSelbergTheory.SphericalWhittaker.mem_Hs.1 (mem_sigma.1 hh).2)
    (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.le (QuotientGroup.eq.1 e))
  simp_all

theorem succ_le_q_pow (m : ℕ) : (m : ℝ) + 1 ≤ RamanujanSelberg.q v ^ m :=
  le_trans (mod_cast m.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two (two_le_q v) m)

theorem card_layerCosets_le : (#(layerCosets v n m) : ℝ) ≤ (RamanujanSelberg.q v ^ m) ^ (2 * n) := by
  have q1 := (one_lt_q v).le
  have count : #(piAntidiag (univ : Finset (Fin n)) m) ≤ (m + 1) ^ n := by
    refine (card_le_card (t := Fintype.piFinset fun _ => range (m + 1)) fun μ hμ => ?_).trans (by simp)
    exact Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2
      ((mem_piAntidiag.1 hμ).1 ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  rw [cast_card, sum_layerCosets, two_mul, pow_add]
  refine (sum_le_card_nsmul _ _ ((RamanujanSelberg.q v ^ m) ^ n) fun μ hμ => ?_).trans ?_
  · rw [← cast_card, RankinSelbergTheory.SphericalWhittaker.card_Hs, pow_right_comm, ← (mem_piAntidiag.1 hμ).1, ← prod_pow_eq_pow_sum,
      show SymplecticTransfer.qv v = RamanujanSelberg.q v from rfl]
    gcongr; omega
  · grw [nsmul_eq_mul, count]; push_cast; grw [succ_le_q_pow (v := v)]

variable (v n) in
def complete (m : ℕ) : Alg (Local v n) := (root v ^ ((n - 1) * m))⁻¹ • ∑ c ∈ layerCosets v n m, point (rep c)

theorem finite_orbit' (g : Local v n) : (MulAction.orbit (RamanujanSelberg.KO v n) (g : _ ⧸ RamanujanSelberg.KO v n)).Finite :=
  finite_orbit (R := 𝒪) g

def doubleCoset (g : Local v n) : Alg (Local v n) := ∑ c ∈ (finite_orbit' g).toFinset, point c.out

variable (v n) in
def elementary (m : ℕ) : Alg (Local v n) :=
  if m ≤ n then (root v ^ (m * (n - m)))⁻¹ • doubleCoset (torusAt v fun i => if (i : ℕ) < m then 1 else 0) else 0

theorem act_doubleCoset (g : Local v n) (F : Local v n → ℂ) :
    act (doubleCoset g) F = heckeOperator (maximalCompact 𝒪 (v.adicCompletion K) n) g F := by
  change _ = heckeOperator (RamanujanSelberg.KO v n) g F
  ext x
  rw [heckeOperator, finsum_mem_eq_finite_toFinset_sum _ (finite_orbit' g)]
  simp [doubleCoset]

theorem complete_mem : complete v n m ∈ keeping (RamanujanSelberg.KO v n) :=
  Subalgebra.smul_mem _ (sum_mem_keeping smul_mem_layerCosets mk_rep) _

theorem doubleCoset_mem (g : Local v n) : doubleCoset g ∈ keeping (RamanujanSelberg.KO v n) := fun F hF k hk x => by
  rw [act_doubleCoset]; exact heckeOperator_mul_right hF g x hk

theorem elementary_mem : elementary v n m ∈ keeping (RamanujanSelberg.KO v n) := by
  unfold elementary; split_ifs
  exacts [Subalgebra.smul_mem _ (doubleCoset_mem _) _, zero_mem _]

theorem layerCosets_zero : layerCosets v n 0 = {((1 : Local v n) : _ ⧸ RamanujanSelberg.KO v n)} := by
  ext c; induction c using QuotientGroup.induction_on
  simp [mem_layerCosets, mem_layer_zero, QuotientGroup.eq]

@[simp] theorem complete_zero : complete v n 0 = 1 := by simp [complete, layerCosets_zero, rep_of_mem]

theorem hasMass_complete : HasMass (layer v n m) ((RamanujanSelberg.q v ^ m) ^ (2 * n)) (complete v n m) :=
  ((HasMass.sum fun c hc => .point (mem_layerCosets.1 ((mk_rep c).symm ▸ hc))).smul_le (norm_inv_root_pow_le ..)).mono le_rfl
    ((mul_one _).trans_le card_layerCosets_le)

theorem hasMass_elementary : HasMass (layer v n m) ((RamanujanSelberg.q v ^ m) ^ (2 * n)) (elementary v n m) := by
  have := q_pos v
  unfold elementary; split_ifs with le
  swap; exact .zero (by positivity)
  have sub : (finite_orbit' (torusAt v fun i : Fin n => if (i : ℕ) < m then 1 else 0)).toFinset ⊆ layerCosets v n m := by
    intro c hc
    obtain ⟨k, rfl⟩ := (Set.Finite.mem_toFinset _).1 hc
    simp only [Subgroup.smul_def]
    refine smul_mem_layerCosets k.1 k.2 _ (mem_layerCosets.2 ⟨fun i j => ?_, by simp [Fin.card_filter_val_lt, le]⟩)
    rw [torus_val, diagonal_apply]
    split_ifs <;> simp [norm_unif, inv_le_one_of_one_le₀ (one_lt_q v).le]
  refine ((HasMass.sum fun c hc => .point (mem_layerCosets.1 ((QuotientGroup.out_eq' c).symm ▸ sub hc))).smul_le
    (norm_inv_root_pow_le ..)).mono le_rfl ?_
  grw [mul_one, sub, card_layerCosets_le]

theorem act_complete {F : Local v n → ℂ} (hF : Fixed (RamanujanSelberg.KO v n) F) (g : Local v n) : act (complete v n m) F g =
    (root v ^ ((n - 1) * m))⁻¹ * ∑ μ ∈ piAntidiag univ m, ∑ h ∈ RankinSelbergTheory.SphericalWhittaker.HeckeCosetRepresentatives₆ v μ, F (g * h) := by
  have (h : Local v n) : F (g * rep (h : _ ⧸ RamanujanSelberg.KO v n)) = F (g * h) := (hF.left g).eq (mk_rep _)
  simp [complete, sum_layerCosets, this]

theorem act_elementary_zero {F : Local v n → ℂ} (hF : Fixed (RamanujanSelberg.KO v n) F) : act (elementary v n 0) F = F := by
  have e : (finite_orbit' (1 : Local v n)).toFinset = {((1 : Local v n) : _ ⧸ RamanujanSelberg.KO v n)} := by
    refine eq_singleton_iff_unique_mem.2 ⟨by simp, fun c hc => ?_⟩
    obtain ⟨k, rfl⟩ := (Set.Finite.mem_toFinset _).1 hc
    exact QuotientGroup.eq.2 (by simp [Subgroup.smul_def])
  ext g
  simpa [elementary, show torusAt v (fun _ : Fin n => 0) = 1 from torus_zero, doubleCoset, e] using apply_mul_out hF g 1

def character (z : Fin n → ℂˣ) : Alg (Local v n) →ₗ[ℂ] ℂ where
  toFun t := act t (sphericalVector 𝒪 (SymplecticTransfer.unif v) z) 1
  map_add' := by simp
  map_smul' := by simp

variable {s t : Alg (Local v n)} {F : Local v n → ℂ}

theorem character_apply (z) : character z t = act t (sphericalVector 𝒪 (SymplecticTransfer.unif v) z) 1 := rfl

theorem fixed_sphericalVector (z : Fin n → ℂˣ) : Fixed (RamanujanSelberg.KO v n) (sphericalVector 𝒪 (SymplecticTransfer.unif v) z) :=
  sphericalVector_mul_right (isUniformizer v) z

@[simp] theorem character_one (z) : character z (1 : Alg (Local v n)) = 1 := by
  simp [character_apply, sphericalVector_one (isUniformizer v)]

theorem character_mul (ht : t ∈ keeping (RamanujanSelberg.KO v n)) (z) : character z (s * t) = character z s * character z t := by
  rw [character_apply, map_mul, Module.End.mul_apply, character_apply, ← act_mul_const]
  refine congrArg (act s · 1) (funext fun g => ?_)
  obtain ⟨u, hu, k, hk, e⟩ := iwasawaExponent_spec (isUniformizer v) g
  have left := sphericalVector_mul_left (isUniformizer v) z hu (iwasawaExponent 𝒪 (SymplecticTransfer.unif v) g)
  rw [e, act_left_of_eq t left, left, ← one_mul k, ht _ (fixed_sphericalVector z) k hk, fixed_sphericalVector z k hk,
    sphericalVector_one (isUniformizer v), mul_one, character_apply]

private theorem eq_zero_of_eval {f : (Fin n → ℤ) →₀ ℂ}
    (h : ∀ z : Fin n → ℂˣ, (f.sum fun μ c => c * ∏ i, (z i : ℂ) ^ μ i) = 0) : f = 0 := by
  let χ (μ : Fin n → ℤ) : (Fin n → ℂˣ) →* ℂ := ⟨⟨fun z => ∏ i, (z i : ℂ) ^ μ i, by simp⟩, by simp [mul_zpow, prod_mul_distrib]⟩
  have val (μ i) : ‖χ μ (Pi.mulSingle i (.mk0 2 two_ne_zero))‖ = 2 ^ μ i := by
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Fintype.prod_eq_single i fun j hj => by simp [hj]]; simp
  have inj : Function.Injective χ := fun μ ν e => funext fun i =>
    zpow_right_injective₀ (two_pos (α := ℝ)) (by norm_num) (by simp only [← val, e])
  refine linearIndependent_iff.1 ((linearIndependent_monoidHom _ ℂ).comp χ inj) f (funext fun z => ?_)
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, χ] using h z

theorem act_eq_of_character (hs : s ∈ keeping (RamanujanSelberg.KO v n)) (ht : t ∈ keeping (RamanujanSelberg.KO v n))
    (h : ∀ z, character z s = character z t) (hF : Fixed (RamanujanSelberg.KO v n) F) : act s F = act t F := by
  suffices key : ∀ t ∈ keeping (RamanujanSelberg.KO v n), (∀ z, character z t = 0) → act t F = 0 by
    simpa [sub_eq_zero] using key _ (sub_mem hs ht) (by simp [h])
  intro t ht h
  let H := maximalCompact 𝒪 (v.adicCompletion K) n
  obtain ⟨x, hx⟩ : ∃ x : MonoidAlgebra ℂ (_ ⧸ H), ∀ F g, Fixed H F → pair ℂ H F (cosetRep ℂ H g x) = act t F g := by
    clear ht h
    induction t using induction with
    | point r => exact ⟨.single r 1, fun F g hF => by simp [apply_out hF]⟩
    | add s t hs ht =>
      obtain ⟨x, hx⟩ := hs; obtain ⟨y, hy⟩ := ht
      exact ⟨x + y, fun F g hF => by simp [hx F g hF, hy F g hF]⟩
    | smul c t ht => obtain ⟨x, hx⟩ := ht; exact ⟨c • x, fun F g hF => by simp [hx F g hF]⟩
  have one (F) (hF : Fixed H F) : pair ℂ H F x = act t F 1 := by simpa using hx F 1 hF
  obtain ⟨T, hT⟩ := Science.SplitGroups.HeckeAlgebra.exists_apply_one_eq (v := x) fun k hk => by
    ext c
    have fix : Fixed H fun g : Local v n => if (g : _ ⧸ H) = c then 1 else 0 := fun k hk g => by
      simp only [QuotientGroup.mk_mul_of_mem g hk]
    have co (y) : pair ℂ H (fun g : Local v n => if (g : _ ⧸ H) = c then (1 : ℂ) else 0) y = y.coeff c := by
      simp +contextual [pair_apply]
    rw [← co, ← co, hx _ _ fix, one _ fix, ← one_mul k]; exact ht _ fix k hk 1
  obtain ⟨S, hS, inj, -⟩ := satake_isomorphism (n := n) (isUniformizer v)
  obtain rfl : T = 0 := by
    refine inj ((map_zero S).symm ▸ AddMonoidAlgebra.coeff_injective (eq_zero_of_eval fun z => ?_))
    rw [← h z, character_apply, ← one _ (fixed_sphericalVector z), hS, satakeTransform, pair_apply, ← hT,
      AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
    exact Finsupp.sum_congr fun y _ => by simp [sphericalVector, mul_assoc, -Finsupp.single_mul]
  ext g
  rw [← hx F g hF, ← hT]; simp

theorem act_comm_local (hs : s ∈ keeping (RamanujanSelberg.KO v n)) (ht : t ∈ keeping (RamanujanSelberg.KO v n)) (hF : Fixed (RamanujanSelberg.KO v n) F) :
    act (s * t) F = act (t * s) F :=
  act_eq_of_character (mul_mem hs ht) (mul_mem ht hs) (fun z => by rw [character_mul hs, character_mul ht, mul_comm]) hF

def eulerSeries {ι : Type} [Fintype ι] (z : ι → ℂ) : PowerSeries ℂ := ∏ i, PowerSeries.mk fun l => z i ^ l

theorem coeff_eulerSeries {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) (m : ℕ) :
    PowerSeries.coeff m (eulerSeries z) = ∑ μ ∈ piAntidiag univ m, ∏ i, z i ^ μ i := by
  rw [eulerSeries, PowerSeries.coeff_prod]
  exact sum_equiv Finsupp.equivFunOnFinite (by simp) (by simp)

theorem one_sub_mul_geometric (b : ℂ) : (1 - PowerSeries.C b * .X) * PowerSeries.mk (b ^ ·) = 1 := by
  ext (_ | m) <;> simp [sub_mul, mul_assoc, PowerSeries.coeff_one, pow_succ']

theorem coeff_prod_one_sub (z : Fin n → ℂ) (m : ℕ) :
    PowerSeries.coeff m (∏ i, (1 - PowerSeries.C (z i) * .X)) = (-1) ^ m * LocalHarmonicAnalysis.Sph.es m z := by
  simp only [sub_eq_add_neg, ← neg_mul, ← map_neg, prod_one_add, prod_mul_distrib, ← map_prod, prod_const, map_sum,
    PowerSeries.coeff_C_mul_X_pow, LocalHarmonicAnalysis.Sph.es, powersetCard_eq_filter, sum_filter, mul_sum]
  exact sum_congr rfl fun S _ => by by_cases h : m = #S <;> simp [h, prod_neg, Ne.symm]

theorem sum_esymm_mul_coeff_eulerSeries (z : Fin n → ℂ) (m : ℕ) :
    ∑ p ∈ antidiagonal m, (-1) ^ p.1 * LocalHarmonicAnalysis.Sph.es p.1 z * PowerSeries.coeff p.2 (eulerSeries z) = if m = 0 then 1 else 0 := by
  simp only [← coeff_prod_one_sub]
  rw [← PowerSeries.coeff_mul, eulerSeries, ← prod_mul_distrib]
  simp [one_sub_mul_geometric, PowerSeries.coeff_one]

theorem es_eq_zero_of_lt₂ (z : Fin n → ℂ) (h : n < m) : LocalHarmonicAnalysis.Sph.es m z = 0 := by
  rw [LocalHarmonicAnalysis.Sph.es, powersetCard_eq_empty.2 (by simpa), sum_empty]

theorem character_elementary (z : Fin n → ℂˣ) : character z (elementary v n m) = LocalHarmonicAnalysis.Sph.es m fun i => z i := by
  rcases m.eq_zero_or_pos with rfl | pos
  · simp [character_apply, act_elementary_zero (fixed_sphericalVector z), sphericalVector_one (isUniformizer v), LocalHarmonicAnalysis.Sph.es]
  unfold elementary; split_ifs with le
  · rw [map_smul, character_apply, act_doubleCoset, isHeckeEigenfunction_sphericalVector (isUniformizer v) z m pos le]
    simp [sphericalVector_one (isUniformizer v), sqrtCard_eq, root_ne_zero, MvPolynomial.esymm, LocalHarmonicAnalysis.Sph.es]
  · rw [map_zero, es_eq_zero_of_lt₂ _ (not_le.1 le)]

theorem card_hermite (μ : Fin n → ℕ) :
    (#(RankinSelbergTheory.SphericalWhittaker.HeckeCosetRepresentatives₆ v μ) : ℂ) = root v ^ ((n - 1) * ∑ i, μ i) * root v ^ twoRho fun i => (μ i : ℤ) := by
  rw [← Complex.ofReal_natCast, RankinSelbergTheory.SphericalWhittaker.card_Hs, mul_sum, ← prod_pow_eq_pow_sum, twoRho, zpow_sum' (root_ne_zero v),
    ← prod_mul_distrib, show SymplecticTransfer.qv v = RamanujanSelberg.q v from rfl]
  push_cast
  refine prod_congr rfl fun i _ => ?_
  rw [← root_sq, ← pow_mul, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (root_ne_zero v)]
  push_cast [show (i : ℕ) ≤ n - 1 by omega, show 1 ≤ n from i.pos]
  congr 1; ring

theorem character_complete (z : Fin n → ℂˣ) :
    character z (complete v n m) = PowerSeries.coeff m (eulerSeries fun i => z i) := by
  rw [character_apply, act_complete (fixed_sphericalVector z), coeff_eulerSeries, mul_sum]
  refine sum_congr rfl fun μ hμ => ?_
  rw [sum_eq_card_nsmul (b := sphericalVector 𝒪 (SymplecticTransfer.unif v) z (torusAt v fun i => μ i)) fun h hh => ?_]
  · have := root_ne_zero v
    rw [nsmul_eq_mul, card_hermite, sphericalVector_torus (isUniformizer v), sqrtCard_eq, ← (mem_piAntidiag.1 hμ).1]
    simp; field_simp
  obtain ⟨u, hu, rfl⟩ := (RankinSelbergTheory.SphericalWhittaker.mem_Hs.1 hh).dec
  simpa [← torusAt_eq, sphericalVector_one (isUniformizer v)] using
    sphericalVector_mul_left (isUniformizer v) z (mem_upperUnipotent.2 hu) (fun i => μ i) 1

theorem tamagawa (hF : Fixed (RamanujanSelberg.KO v n) F) (m : ℕ) :
    act (∑ p ∈ antidiagonal m, (-1 : ℂ) ^ p.1 • (elementary v n p.1 * complete v n p.2)) F = if m = 0 then F else 0 := by
  refine (act_eq_of_character (t := (if m = 0 then 1 else 0 : ℂ) • 1)
    (sum_mem fun _ _ => Subalgebra.smul_mem _ (mul_mem elementary_mem complete_mem) _)
    (Subalgebra.smul_mem _ (one_mem _) _) (fun z => ?_) hF).trans (by split_ifs <;> simp)
  simp only [map_sum, map_smul, character_mul complete_mem, character_elementary, character_complete, smul_eq_mul,
    ← mul_assoc, sum_esymm_mul_coeff_eulerSeries, character_one, mul_one]

theorem act_complete_of_eigen (hF : Fixed (RamanujanSelberg.KO v n) F) {z : Fin n → ℂ}
    (h : ∀ i, act (elementary v n i) F = LocalHarmonicAnalysis.Sph.es i z • F) (m : ℕ) :
    act (complete v n m) F = PowerSeries.coeff m (eulerSeries z) • F := by
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  rcases m with _ | m
  · simp [coeff_eulerSeries]
  have h1 := tamagawa hF (m + 1)
  have h2 := congrArg (· • F) (sum_esymm_mul_coeff_eulerSeries z (m + 1))
  simp only [Nat.sum_antidiagonal_succ, m.succ_ne_zero, if_false, pow_zero, one_smul, map_add, map_sum, map_smul, map_mul,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    act_elementary_zero (complete_mem F hF), add_smul, sum_smul, zero_smul, show LocalHarmonicAnalysis.Sph.es 0 z = 1 by simp [LocalHarmonicAnalysis.Sph.es],
    one_mul, add_eq_zero_iff_eq_neg] at h1 h2
  rw [h1, h2, neg_inj]
  refine sum_congr rfl fun p hp => ?_
  rw [ih _ (Nat.antidiagonal.snd_lt hp), map_smul, h]; module

end FontaineMazurTheory.Automorphy.Hecke
