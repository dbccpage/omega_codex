import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic
import Gln.Motives.Shtukas.AbelianVarieties.Statement.Curves
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.LatticeWithoutShortVector
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.InfinitePrimes
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Germs
import Gln.Motives.AbelianVarieties.HeightExtension

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian
open MeasureTheory Matrix Filter Topology Curves
open scoped BigOperators

variable {ℓ : ℕ} [Fact ℓ.Prime] {g g' : ℕ}

theorem Curves.absLogHeight_nonneg {K : Type} [Field K] [CharZero K] (a : K) : 0 ≤ NumberField.absLogHeight₁ a := by
  refine Real.log_nonneg ?_
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have := IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {a}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · rfl

theorem Curves.one_le_height {ι : Type} [Fintype ι] (x : ι → Qbar) : 1 ≤ height x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => absLogHeight_nonneg _)

open NumberField Height IntermediateField in
theorem Curves.absLogHeight_map {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L] (φ : K →ₐ[ℚ] L) (x : K) :
    absLogHeight₁ (φ x) = logHeight₁ x / Module.finrank ℚ K := by
  have i : IsIntegral ℚ (φ x) := (Algebra.IsIntegral.isIntegral x).map φ
  have := adjoin.finiteDimensional i
  have : NumberField ℚ⟮φ x⟯ := {}
  have le : ℚ⟮φ x⟯ ≤ φ.fieldRange := adjoin_simple_le_iff.2 ⟨x, rfl⟩
  let ψ : ℚ⟮φ x⟯ →+* K := (AlgEquiv.ofInjectiveField φ).symm.toRingHom.comp (inclusion le).toRingHom
  have h := HeightExtension.Uniform.logHeight_map ψ ![AdjoinSimple.gen ℚ (φ x), 1]
  have e : (fun i => ψ (![AdjoinSimple.gen ℚ (φ x), 1] i)) = ![x, 1] := by
    ext i; fin_cases i
    exacts [(AlgEquiv.ofInjectiveField φ).symm_apply_apply x, map_one ψ]
  rw [e, ← logHeight₁_eq_logHeight, ← logHeight₁_eq_logHeight] at h
  rw [h, absLogHeight₁, absMulHeight₁]
  split_ifs
  rw [Real.log_rpow (mulHeight₁_pos _), div_eq_inv_mul]; rfl

theorem Curves.exists_openSubgroup {P : GalQ → Prop} (h : ∀ᶠ σ in 𝓝 1, P σ) : ∃ H : OpenSubgroup GalQ, ∀ σ ∈ H, P σ := by
  obtain ⟨K, _, k⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar _).1 h
  exact ⟨⟨K.fixingSubgroup, K.fixingSubgroup_isOpen⟩, k⟩

theorem Curves.modN_mul {ι : Type} [Fintype ι] (n : ℕ) (A B : Matrix ι ι ℤ_[ℓ]) :
    Theta.padicMatrixToZModPow n (A * B) = Theta.padicMatrixToZModPow n A * Theta.padicMatrixToZModPow n B := Matrix.map_mul

namespace Family
variable (X : Family ℓ g)

def shortest (z : Fin X.m → ℂ) : HomologyBasisIndex g → ℤ := Classical.epsilon fun a : HomologyBasisIndex g → ℤ => a ≠ 0 ∧
  ∀ t : HomologyBasisIndex g → ℤ, t ≠ 0 → ‖X.period z fun i => a i‖ ≤ ‖X.period z fun i => t i‖

def thin (z : Fin X.m → ℂ) : ℝ := (‖X.period z fun i => X.shortest z i‖ ^ 2)⁻¹

theorem thin_nonneg (z) : 0 ≤ X.thin z := inv_nonneg.2 (sq_nonneg _)

def skewExp (g : ℕ) : ℕ := (exists_reduced (HomologyBasisIndex g) (EuclideanSpace ℂ (Fin g))).choose

def skew (z : Fin X.m → ℂ) : ℝ := (2 + X.thin z) ^ skewExp g

theorem one_le_skew (z) : 1 ≤ X.skew z := one_le_pow₀ (by linarith [X.thin_nonneg z])

def IsReduced (z : Fin X.m → ℂ) (U : GL (HomologyBasisIndex g) ℤ) : Prop :=
  ∀ a, ‖a‖ ≤ X.skew z * ‖X.period z (intMat ℝ U.val *ᵥ a)‖ ∧ ‖X.period z (intMat ℝ U.val *ᵥ a)‖ ≤ X.skew z * ‖a‖

def reduced (z : Fin X.m → ℂ) : GL (HomologyBasisIndex g) ℤ := Classical.epsilon (X.IsReduced z)

variable {X}

theorem shortest_spec (hg : 0 < g) (z) : X.shortest z ≠ 0 ∧
    ∀ t : HomologyBasisIndex g → ℤ, t ≠ 0 → ‖X.period z fun i => X.shortest z i‖ ≤ ‖X.period z fun i => t i‖ :=
  have : Nonempty (HomologyBasisIndex g) := ⟨.inl ⟨0, hg⟩⟩
  Classical.epsilon_spec (exists_shortest (X.period z))

theorem Basic.isReduced (B : X.Basic) (hg : 0 < g) {z : Fin X.m → ℂ} (hz : X.IsPointOfBase z) : X.IsReduced z (X.reduced z) := by
  obtain ⟨ψ, d, p⟩ := B.principal hz
  obtain ⟨ne, le⟩ := shortest_spec hg z
  obtain ⟨U, hU, h⟩ := (exists_reduced (HomologyBasisIndex g) (EuclideanSpace ℂ (Fin g))).choose_spec (X.period z) (intMat ℝ ψ)
    (by rw [intMat, ← Int.cast_det, d, Int.cast_one]) p (2 + X.thin z) (by linarith [X.thin_nonneg z]) fun t ht => by
      have := X.thin_nonneg z
      have pos : 0 < ‖X.period z fun i => X.shortest z i‖ := by simpa [funext_iff] using ne
      grw [← le t ht]
      rw [thin]
      field_simp
      nlinarith [sq_nonneg (‖X.period z fun i => X.shortest z i‖ - 1)]
  exact Classical.epsilon_spec (p := X.IsReduced z) ⟨hU.unit, h⟩

theorem eventually_emb (x : Fin X.m → Qbar) :
    ∀ᶠ σ : GalQ in 𝓝 1, σ ∘ x = x ∧ ∀ v : AlgebraicPrime, v.p = 0 → (emb (σ • v)).comp σ = emb v ∧ emb (σ • v) ∘ x = emb v ∘ x := by
  filter_upwards [eventually_fixed x, eventually_fixed fun _ : Unit => i₀] with σ a b
  refine ⟨a, fun v h => ⟨emb_smul h (congrFun b ()), ?_⟩⟩
  rw [← emb_smul h (congrFun b ())]
  exact congrArg (_ ∘ ·) a.symm

variable (X) in
def thinAt (x : Fin X.m → Qbar) (v : AlgebraicPrime) : ℝ := if v.p = 0 then X.thin (emb v ∘ x) else 0

theorem thinAt_nonneg (x v) : 0 ≤ X.thinAt x v := by unfold thinAt; split_ifs; exacts [X.thin_nonneg _, le_rfl]

theorem locConst_thinAt (x) : AlgebraicPrime.LocConst (X.thinAt x) := exists_openSubgroup <| (eventually_emb x).mono fun σ h v => by
  by_cases z : v.p = 0 <;> simp [thinAt, z, h.2 v]

theorem Arithmetic.integral_thinAt (A : X.Arithmetic) (hg : 0 < g) :
    ∃ C : ℝ, ∀ x, X.IsPointOfBase x → ∫ v in {v : AlgebraicPrime | v.p = 0}, X.thinAt x v ≤ C * height x := by
  obtain ⟨C, H⟩ := A.masser
  refine ⟨C + C, fun x hx => ?_⟩
  let K := IntermediateField.adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  have : NumberField K := {}
  let y (i : Fin X.m) : K := ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hy : height y = height x := congrArg (1 + ·) <| Finset.sum_congr rfl fun i _ =>
    (absLogHeight_map (AlgHom.id ℚ K) (y i)).trans (absLogHeight_map K.val (y i)).symm
  have M := H K y (fun e => X.shortest (e ∘ y)) ((on_map_iff (algebraMap K Qbar)).1 hx) fun e => (shortest_spec hg _).1
  rw [hy] at M
  have z : (AlgebraicPrime.base 0).p = 0 := AlgebraicPrime.base_p (.inl rfl)
  have k (e : Qbar →+* ℂ) := integral_le_expect K e (F := fun e => X.thin (e ∘ y)) fun _ => X.thin_nonneg _
  have a := k (emb (.base 0))
  have b := k ((starRingEnd ℂ).comp (emb (.base 0)))
  have e := AlgebraicPrime.setIntegral_over (.base 0) (locConst_thinAt x).measurable
  rw [z] at e
  rw [e, ← integral_inv_eq_self, add_mul]
  refine le_trans ?_ (add_le_add (a.2.trans M) (b.2.trans M))
  rw [← integral_add a.1 b.1]
  refine integral_mono_of_nonneg (.of_forall fun _ => thinAt_nonneg _ _) (a.1.add b.1) (.of_forall fun σ => ?_)
  simp only [thinAt, AlgebraicPrime.smul_p, z, if_true]
  rcases emb_eq_or (v := σ⁻¹ • .base 0) z (e := (emb (.base 0)).comp σ) fun a => (emb_spec z).1 _ with h | h <;> rw [← h]
  exacts [le_add_of_nonneg_right (X.thin_nonneg _), le_add_of_nonneg_left (X.thin_nonneg _)]

theorem Basic.eventually_modN_gal_eq_one (B : X.Basic) {x : Fin X.m → Qbar} (hx : X.IsPointOfBase x) (n : ℕ) :
    ∀ᶠ σ : GalQ in 𝓝 1, Theta.padicMatrixToZModPow n (X.gal σ x) = 1 := by
  have e : Theta.padicMatrixToZModPow n (X.gal 1 x) = 1 := by rw [B.gal_one hx]; exact Matrix.map_one _ (map_zero _) (map_one _)
  simp only [← e, ← Matrix.ext_iff, eventually_all]
  intro i j
  filter_upwards [Metric.tendsto_nhds.1 (((B.continuous_gal hx).matrix_elem i j).tendsto 1) ((ℓ : ℝ) ^ (-n : ℤ))
    (zpow_pos (by exact_mod_cast (Fact.out : ℓ.Prime).pos) _)] with σ h
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 ((dist_eq_norm _ _).symm.trans_le h.le)
  rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at this

variable (X) in
structure GoodAt (q : ℕ) (x : Fin X.m → Qbar) (v : AlgebraicPrime) : Prop where
  prime : v.p.Prime
  large : max X.p₀ q ≤ v.p
  integral (i) : v.abs (x i) ≤ 1

theorem GoodAt.near {q x v} {y : Fin X.m → Qbar} {e : ℝ} (h : X.GoodAt q x v) (he : 0 < e)
    (c : ∀ i, v.abs (x i - y i) ≤ Real.exp (-(e * Real.log v.p))) : Near v.abs x y := fun i =>
  ⟨h.integral i, (c i).trans_lt <| Real.exp_lt_one_iff.2 <| neg_neg_of_pos <|
    mul_pos he (Real.log_pos (by exact_mod_cast h.prime.one_lt))⟩

theorem Basic.isUnit_red' (B : X.Basic) {p v} {x y : Fin X.m → Qbar} (hv : IsPrimeOver p v) (hp : X.p₀ ≤ p) (hx : X.IsPointOfBase x)
    (hy : X.IsPointOfBase y) (h : Near v x y) : IsUnit (X.red v x y) := .of_mul_eq_one_right _ (B.red_mul_red hv hp hx hy h)

open Classical in
def toGL (A : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : GL (HomologyBasisIndex g) ℤ_[ℓ] := if h : IsUnit A then h.unit else 1

theorem toGL_val {A : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]} (h : IsUnit A) : (toGL A).val = A := by simp [toGL, h]

variable (X) in
def bettiAt (x : Fin X.m → Qbar) (v : AlgebraicPrime) : GL (HomologyBasisIndex g) ℤ_[ℓ] :=
  if v.p = 0 then toGL (X.betti x (emb v) * intMat ℤ_[ℓ] (X.reduced (emb v ∘ x)).val) else 1

theorem Basic.bettiAt_val (B : X.Basic) {x : Fin X.m → Qbar} (hx : X.IsPointOfBase x) {v : AlgebraicPrime} (h : v.p = 0) :
    (X.bettiAt x v).val = X.betti x (emb v) * intMat ℤ_[ℓ] (X.reduced (emb v ∘ x)).val := by
  simp only [bettiAt, h, if_true]
  exact toGL_val ((B.isUnit_betti hx _).mul ((Units.isUnit _).map (Int.castRingHom ℤ_[ℓ]).mapMatrix))

def toTheta (B : X.Basic) (A : X.Arithmetic) (hg : 0 < g) (q : ℕ) : Theta.Family ℓ (HomologyBasisIndex g) where
  two_le := by simp; omega
  Pt := {x : Fin X.m → Qbar // X.IsPointOfBase x}
  h x := height x.1
  one_le_h x := one_le_height x.1
  betti x := X.bettiAt x
  locConst_betti x n := exists_openSubgroup <| by
    filter_upwards [eventually_emb x.1, B.eventually_modN_gal_eq_one x.2 n] with σ h one v
    by_cases z : v.p = 0
    · have := B.betti_gal x.2 (emb (σ • v)) σ
      rw [h.1, (h.2 v z).1] at this
      rw [B.bettiAt_val x.2 z, B.bettiAt_val x.2 (v := σ • v) z, this, (h.2 v z).2, mul_assoc, modN_mul, one, one_mul]
    · simp [bettiAt, z]
  skew x v := X.skew (emb v ∘ x)
  one_le_skew _ _ := X.one_le_skew _
  mild_skew := mild_of_integral (u := fun x => X.thinAt x.1) (k := skewExp g) (fun x => one_le_height x.1)
    (fun _ => locConst_thinAt _) (fun _ => thinAt_nonneg _) (fun x => (A.integral_thinAt hg).choose_spec x.1 x.2)
    fun x v h => by simp [thinAt, h, skew]
  Good x := X.GoodAt q x
  Cong v e x y := X.GoodAt q x v ∧ X.GoodAt q y v ∧ ∀ i, v.abs (x.1 i - y.1 i) ≤ Real.exp (-(e * Real.log v.p))
  carry v x y := toGL (X.red v.abs x y)
  prime h := h.prime
  good _ h := ⟨h.1, h.2.1⟩
  cong_open {v e x y} n he h := by
    refine exists_openSubgroup ?_
    filter_upwards [eventually_fixed x.1, eventually_fixed y.1, B.eventually_modN_gal_eq_one x.2 n, B.eventually_modN_gal_eq_one y.2 n]
      with σ fx fy ox oy
    have ex (i : Fin X.m) : σ.symm (x.1 i) = x.1 i := σ.symm_apply_eq.2 (congrFun fx i).symm
    have ey (i : Fin X.m) : σ.symm (y.1 i) = y.1 i := σ.symm_apply_eq.2 (congrFun fy i).symm
    have gx : X.GoodAt q x (σ • v) := ⟨h.1.prime, h.1.large, by simpa [ex] using h.1.integral⟩
    have c : ∀ i, (σ • v).abs (x.1 i - y.1 i) ≤ Real.exp (-(e * Real.log (σ • v).p)) := by simpa [ex, ey] using h.2.2
    refine ⟨⟨gx, ⟨h.1.prime, h.1.large, by simpa [ey] using h.2.1.integral⟩, c⟩, ?_⟩
    have hv := v.isPrimeOver h.1.prime
    have hw := (σ • v).isPrimeOver h.1.prime
    have l := le_of_max_le_left h.1.large
    have := congrArg (Theta.padicMatrixToZModPow n) (B.red_gal (σ := σ) hv hw (by simp) l x.2 y.2 (h.1.near he h.2.2))
    rw [toGL_val (B.isUnit_red' hv l x.2 y.2 (h.1.near he h.2.2)), toGL_val (B.isUnit_red' hw l x.2 y.2 (gx.near he c))]
    rwa [modN_mul, modN_mul, ox, oy, fx, fy, one_mul, mul_one] at this

end Family

namespace Moduli
variable (M : Moduli ℓ) (hg : 0 < g) (hg' : 0 < g')

def extra : ℕ := Classical.epsilon fun q => (Family.toTheta (M.basic hg) (M.arithmetic hg) hg q).HasCurves

def p₁ : ℕ := max (M.family g).p₀ (M.extra hg)

theorem p₀_le : (M.family g).p₀ ≤ M.p₁ hg := le_max_left _ _

def theta : Theta.Family ℓ (HomologyBasisIndex g) := Family.toTheta (M.basic hg) (M.arithmetic hg) hg (M.extra hg)

variable {M hg hg'} {x y : (M.theta hg).Pt} {v : AlgebraicPrime}

theorem theta_h : (M.theta hg).h x = height x.1 := rfl

theorem theta_good : (M.theta hg).Good x v ↔ v.p.Prime ∧ M.p₁ hg ≤ v.p ∧ ∀ i, v.abs (x.1 i) ≤ 1 :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem theta_cong {e : ℝ} : (M.theta hg).Cong v e x y ↔ (M.theta hg).Good x v ∧ (M.theta hg).Good y v ∧
    ∀ i, v.abs (x.1 i - y.1 i) ≤ Real.exp (-(e * Real.log v.p)) := .rfl

theorem theta_near {e : ℝ} (he : 0 < e) (h : (M.theta hg).Cong v e x y) : Near v.abs x.1 y.1 := h.1.near he h.2.2

theorem theta_carry {e : ℝ} (he : 0 < e) (h : (M.theta hg).Cong v e x y) :
    ((M.theta hg).carry v x y).val = (M.family g).red v.abs x.1 y.1 :=
  Family.toGL_val ((M.basic hg).isUnit_red' (v.isPrimeOver h.1.prime) (le_of_max_le_left h.1.large) x.2 y.2 (theta_near he h))

theorem theta_carry_inv {e : ℝ} (he : 0 < e) (h : (M.theta hg).Cong v e x y) :
    ((M.theta hg).carry v x y)⁻¹.val = (M.family g).red v.abs y.1 x.1 := Units.inv_eq_of_mul_eq_one_left <| by
  rw [theta_carry he h]
  exact (M.basic hg).red_mul_red (v.isPrimeOver h.1.prime) (le_of_max_le_left h.1.large) x.2 y.2 (theta_near he h)

theorem theta_betti (h : v.p = 0) : ((M.theta hg).betti x v).val =
    (M.family g).betti x.1 (emb v) * intMat ℤ_[ℓ] ((M.family g).reduced (emb v ∘ x.1)).val := (M.basic hg).bettiAt_val x.2 h

theorem theta_hasMatrix {y : (M.theta hg').Pt} (h : v.p = 0) {u} {f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ}
    (e : u * (M.family g).betti x.1 (emb v) = (M.family g').betti y.1 (emb v) * intMat ℤ_[ℓ] f) :
    (M.theta hg).HasMatrix (M.theta hg') x y v u
      (((M.family g').reduced (emb v ∘ y.1))⁻¹.val * f * ((M.family g).reduced (emb v ∘ x.1)).val) := by
  rw [Theta.Family.HasMatrix, theta_betti h, theta_betti h, ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc,
    ← intMat_mul, ← intMat_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem theta_isHom {y : (M.theta hg').Pt} {e c u} (h : (M.family g).IsHomAt (M.family g') x.1 y.1 e c u) :
    (M.theta hg).IsHom (M.theta hg') x y u c := fun v hv => by
  obtain ⟨f, L, hL, per, eq⟩ := M.rigid e (emb v) hg hg' x.2 y.2 h
  refine ⟨_, theta_hasMatrix hv eq, fun i j => ?_⟩
  have a := ((M.basic hg).isReduced hg (x.2.map (emb v)) (Pi.single j 1)).2
  set A := ((M.family g').reduced (emb v ∘ y.1))⁻¹.val * f * ((M.family g).reduced (emb v ∘ x.1)).val with hA
  have b := ((M.basic hg').isReduced hg' (y.2.map (emb v)) (intMat ℝ A *ᵥ Pi.single j 1)).1
  have k : ((M.family g').reduced (emb v ∘ y.1)).val * A = f * ((M.family g).reduced (emb v ∘ x.1)).val := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [mulVec_mulVec, ← intMat_mul, k, intMat_mul ℝ f, ← mulVec_mulVec, ← per] at b
  rw [Pi.norm_single, norm_one, mul_one] at a
  refine le_trans (by simp) ((norm_le_pi_norm _ i).trans (b.trans ?_))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (L.le_of_opNorm_le_of_le hL a) (zero_le_one.trans (Family.one_le_skew _ _))

end Moduli

class Moduli.Germs (M : Moduli ℓ) : Prop where
  out {g : ℕ} (hg : 0 < g) : (M.theta hg).HasCurves

instance (M : Moduli ℓ) [M.Germs] (hg : 0 < g) : (M.theta hg).HasCurves := Moduli.Germs.out hg

end ShtukaTheory.Abelian
