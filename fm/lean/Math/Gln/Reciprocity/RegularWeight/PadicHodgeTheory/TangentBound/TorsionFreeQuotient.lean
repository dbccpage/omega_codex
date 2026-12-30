import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
section

open IsLocalRing
open scoped PeriodModule.TorsionFreeQuotientRing

namespace PeriodModule
namespace TorsionFreeQuotientComplete
open TorsionFreeQuotientRing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicHodge.PadicCoeffField p}

theorem sT {R : Type} [CommRing R] (I : Ideal R) (n : ℕ) : (I ^ n • ⊤ : Submodule R R) = I ^ n := by
  rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one]

theorem ne_top (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : Ideal.span {(p : A.R)} ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (p_mem A)))

theorem krull (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (N : Ideal A.R) (x : A.R) (h : ∀ k, x ∈ N ⊔ maximalIdeal A.R ^ k) : x ∈ N := by
  have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := A.R ⧸ N) (maximalIdeal A.R)
    (maximalIdeal.isMaximal _).ne_top
  have key : ∀ k, Ideal.Quotient.mk N x ∈ ((maximalIdeal A.R) ^ k • ⊤ : Submodule A.R (A.R ⧸ N)) := by
    intro k
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (h k)
    have : Ideal.Quotient.mk N x = b • (1 : A.R ⧸ N) := by
      rw [← e, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add, Algebra.smul_def, mul_one]; rfl
    rw [this]; exact Submodule.smul_mem_smul hb trivial
  have : Ideal.Quotient.mk N x ∈ (⨅ i : ℕ, (maximalIdeal A.R) ^ i • ⊤ : Submodule A.R (A.R ⧸ N)) :=
    (Submodule.mem_iInf _).2 key
  rw [hb] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

theorem haus (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : IsHausdorff (Ideal.span {(p : Q A)}) (Q A) := by
  refine ⟨fun x hx => ?_⟩
  have key : ∀ n, x ∈ ((Ideal.span {(p : A.R)}) ^ n • ⊤ : Submodule A.R (Q A)) := by
    intro n
    have := hx n
    rw [SModEq.sub_mem, sub_zero, sT, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at this
    obtain ⟨c, hc⟩ := this
    have e : x = ((p : A.R) ^ n) • c := by rw [← hc, Algebra.smul_def, mul_comm]; simp
    rw [e]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) trivial
  have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := Q A) (Ideal.span {(p : A.R)}) (ne_top A)
  have : x ∈ (⨅ i : ℕ, (Ideal.span {(p : A.R)}) ^ i • ⊤ : Submodule A.R (Q A)) := (Submodule.mem_iInf _).2 key
  rw [hb] at this
  exact this

theorem prec (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : IsPrecomplete (Ideal.span {(p : Q A)}) (Q A) := by
  refine ⟨fun f hf => ?_⟩
  have step : ∀ n, ∃ d : A.R, Ideal.Quotient.mk (tI A) ((p : A.R) ^ n * d) = f (n + 1) - f n := by
    intro n
    have := hf (Nat.le_succ n)
    rw [SModEq.sub_mem, sT, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at this
    obtain ⟨c, hc⟩ := this
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨-d, ?_⟩
    rw [map_mul, map_neg, map_pow, map_natCast, mul_neg, mul_comm, hc, neg_sub]
  choose d hd using step
  obtain ⟨b0, hb0⟩ := Ideal.Quotient.mk_surjective (f 0)
  let g : ℕ → A.R := fun n => b0 + ∑ k ∈ Finset.range n, (p : A.R) ^ k * d k
  have hgf : ∀ n, Ideal.Quotient.mk (tI A) (g n) = f n := by
    intro n
    induction n with
    | zero => simp [g, hb0]
    | succ n ih =>
      have : g (n + 1) = g n + (p : A.R) ^ n * d n := by simp only [g, Finset.sum_range_succ]; ring
      rw [this, map_add, ih, hd]; ring
  have hgc : ∀ m n, m ≤ n → g n - g m ∈ Ideal.span {(p : A.R) ^ m} := by
    intro m n hmn
    have : g n - g m = ∑ k ∈ Finset.Ico m n, (p : A.R) ^ k * d k := by
      simp only [g]; rw [← Finset.sum_range_add_sum_Ico _ hmn]; ring
    rw [this]
    exact Ideal.sum_mem _ fun k hk =>
      Ideal.mem_span_singleton.2 (Dvd.dvd.mul_right (pow_dvd_pow _ (Finset.mem_Ico.1 hk).1) _)
  have hle : ∀ m, Ideal.span {(p : A.R) ^ m} ≤ maximalIdeal A.R ^ m := fun m => by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact Ideal.pow_mem_pow (p_mem A) m
  obtain ⟨L, hL⟩ := A.complete.toIsPrecomplete.prec' g (fun {m n} hmn => by
    rw [SModEq.sub_mem, sT, ← neg_sub]
    exact neg_mem (hle m (hgc m n hmn)))
  refine ⟨Ideal.Quotient.mk (tI A) L, fun n => ?_⟩
  have h1 : g n - L ∈ Ideal.span {(p : A.R) ^ n} := by
    refine krull A _ _ fun k => ?_
    have e : g n - L = -(g (max n k) - g n) + (g (max n k) - L) := by ring
    rw [e]
    refine Submodule.add_mem_sup (neg_mem (hgc n _ (le_max_left _ _))) ?_
    have := hL (max n k)
    rw [SModEq.sub_mem, sT] at this
    exact Ideal.pow_le_pow_right (le_max_right _ _) this
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
  rw [SModEq.sub_mem, sT, Ideal.span_singleton_pow, Ideal.mem_span_singleton', ← hgf, ← map_sub, ← hc]
  exact ⟨Ideal.Quotient.mk (tI A) c, by rw [map_mul, map_pow, map_natCast]⟩

theorem coef (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : PadicHodge.Coef p (Q A) := ⟨tf A, { toIsHausdorff := haus A, toIsPrecomplete := prec A }⟩

end
end TorsionFreeQuotientComplete
end PeriodModule
end
section

open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace EmbeddingwiseDivisibility
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem p_unit : IsUnit (p : BmaxPlusWithCoefficients p A) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := BmaxPlusWithCoefficients p A) (p : AmaxWithCoefficients p A)
  simpa using this

theorem iter_phi (z : BmaxPlusWithCoefficients p A) (n : ℕ) (h : (mφ p A).B z = (p : BmaxPlusWithCoefficients p A) ^ n * z) (k : ℕ) :
    ((mφ p A).B)^[k] z = (p : BmaxPlusWithCoefficients p A) ^ (n * k) * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_natCast, h]
    ring

theorem xi_cancel (hA : Coef p A) (j : ℕ) {a b : BdRPlusWithCoefficients p A} (h : xiD p A ^ j * a = xiD p A ^ j * b) : a = b := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    exact ih (sub_eq_zero.1 (deRham_eq_zero_of_xi_mul_eq_zero hA _ (by linear_combination h)))

theorem xi_dvd_cancel (hA : Coef p A) (j k : ℕ) {a : BdRPlusWithCoefficients p A} (h : xiD p A ^ (j + k) ∣ xiD p A ^ j * a) :
    xiD p A ^ k ∣ a := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, xi_cancel hA j (by rw [hd]; ring)⟩

theorem exists_eq_t_pow_mul_of_frobenius_eigen (hA : Coef p A) (j : ℕ) : ∀ (n : ℕ) (z : BmaxPlusWithCoefficients p A), j ≤ n →
    (mφ p A).B z = (p : BmaxPlusWithCoefficients p A) ^ n * z → xiD p A ^ j ∣ io hA z →
    ∃ z', z = tB p A ^ j * z' ∧ (mφ p A).B z' = (p : BmaxPlusWithCoefficients p A) ^ (n - j) * z' := by
  induction j with
  | zero => intro n z _ h _; exact ⟨z, by simp, by simpa using h⟩
  | succ j ih =>
    intro n z hj h hd
    have h1 : tB p A ∣ (mφ p A).B z := fs4 hA z fun m => by
      rw [iter_phi z n h, map_mul, map_pow, map_natCast]
      exact Dvd.dvd.mul_left ((dvd_pow_self _ (Nat.succ_ne_zero j)).trans hd) _
    obtain ⟨q, hq⟩ := h1
    obtain ⟨u, hu⟩ := (p_unit (p := p) (A := A)).pow n
    obtain ⟨z1, rfl⟩ : ∃ z1, z = tB p A * z1 := by
      rw [h, ← hu] at hq
      exact ⟨↑u⁻¹ * q, by
        calc z = ↑u⁻¹ * (↑u * z) := by rw [Units.inv_mul_cancel_left]
          _ = _ := by rw [hq]; ring⟩
    have e1 : tB p A * ((p : BmaxPlusWithCoefficients p A) * (mφ p A).B z1 - (p : BmaxPlusWithCoefficients p A) ^ n * z1) = 0 := by
      have := h; rw [map_mul, t_phi] at this; linear_combination this
    have e2 := sub_eq_zero.1 (eq_zero_of_t_mul_eq_zero₂ hA _ e1)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hφ1 : (mφ p A).B z1 = (p : BmaxPlusWithCoefficients p A) ^ n' * z1 := p_unit.mul_left_cancel (by rw [e2]; ring)
    obtain ⟨w, hw⟩ := associated_io_tB_xiD hA
    have h2 : xiD p A ^ (1 + j) ∣ xiD p A ^ 1 * io hA z1 := by
      have e5 : xiD p A ^ 1 * io hA z1 = io hA (tB p A) * io hA z1 * w := by rw [← hw]; ring
      rw [e5, add_comm]
      exact Dvd.dvd.mul_right (by rwa [map_mul] at hd) _
    obtain ⟨z', e3, e4⟩ := ih n' z1 (by omega) hφ1 (xi_dvd_cancel hA 1 j h2)
    exact ⟨z', by rw [e3, pow_succ]; ring, by rw [Nat.add_sub_add_right]; exact e4⟩

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem xiD_pow_dvd_eS_mul_of_dvd (σ : Sg E) (j : ℕ) (z : BdRPlusWithCoefficients p (OE E)) (h : G.xiBdRPlus p ^ j ∣ G.piD σ z) :
    xiD p (OE E) ^ j ∣ eS E σ * z := by
  obtain ⟨c, hc⟩ := h
  refine ⟨eS E σ * jD p _ c, G.deRhamProj_ext fun τ => ?_⟩
  simp only [map_mul, map_pow, G.deRhamProj_embeddingIdempotent, G.deRhamProj_xi, G.deRhamProj_inclusion]
  split_ifs with h
  · subst h; rw [hc]; ring
  · ring

theorem xi_pow_dvd_of_idempotent_mul (j : ℕ) (z : BdRPlusWithCoefficients p (OE E)) (h : ∀ σ : Sg E, xiD p (OE E) ^ j ∣ eS E σ * z) :
    xiD p (OE E) ^ j ∣ z := by
  rw [← one_mul z, ← G.isIdem_embeddingIdempotent.1.complete, Finset.sum_mul]
  exact Finset.dvd_sum fun σ _ => h σ

theorem fix_open (σ : Sg E) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ a : E, g (σ a) = σ a := by
  let b := Module.finBasis ℚ_[p] E
  refine ⟨⨅ i, MulAction.stabilizer (Γ p) (σ (b i)), ?_, fun g hg a => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  · have hg' : ∀ i, g (σ (b i)) = σ (b i) := fun i => MulAction.mem_stabilizer_iff.1 (Subgroup.mem_iInf.1 hg i)
    have e : σ a = ∑ i, b.repr a i • σ (b i) := by
      conv_lhs => rw [← b.sum_repr a]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => σ.toLinearMap.map_smul _ _
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun i _ => (g.toLinearEquiv.map_smul _ _).trans (by
      rw [AlgEquiv.toLinearEquiv_apply, hg'])

end
end EmbeddingwiseDivisibility
end PeriodModule
end
section

open PadicHodge
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodCoordinateOrder
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem pi_aB (σ : Sg E) (δ : Γ p) (hδ : Cmp δ σ) (a : OE E) :
    G.piD σ (io (integers_isCoefficientRing E) (BreuilKisin.aB (OE E) a)) = G.fD p (δ⁻¹ (a : Qp p)) := by
  rw [BreuilKisin.aB, RingHom.comp_apply, io_rB_eq_rD, G.deRhamProj_coeff]
  exact congrArg _ (hδ _)

theorem projection_galois (σ : Sg E) (h : Γ p) (hh : ∀ a : E, h (σ a) = σ a) (y : BmaxPlusWithCoefficients p (OE E)) :
    G.piD σ (io (integers_isCoefficientRing E) (BreuilKisin.gB (OE E) h y)) = σDp h (G.piD σ (io (integers_isCoefficientRing E) y)) := by
  have e1 := (drs (OE E) (integers_isCoefficientRing E)).iota_σ h y
  rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)] at e1
  rw [BreuilKisin.gB, e1, ← G.deRhamProj_galois h σ]
  exact congrArg (fun τ => G.piD τ (gD _ h (io (integers_isCoefficientRing E) y))) (AlgHom.ext fun a => (hh a).symm)

theorem projection_padicInt (σ : Sg E) (c : ℤ_[p]) :
    G.piD σ (io (integers_isCoefficientRing E) (W.zB p (OE E) c)) = G.fD p (algebraMap ℤ_[p] (Qp p) c) := by
  rw [W.zB, RingHom.comp_apply, io_rB_eq_rD, RingHom.comp_apply, ← jD_aD_eq_rD_iR, G.deRhamProj_inclusion, G.algClosureToBdRPlus_padicInt]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inv_pi {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)} {N : ℕ} {x : ι → BmaxPlusWithCoefficients p (OE E)}
    (hx : IsTwistedInvariant H V N x) (δ : Γ p) (σ : Sg E) (hδ : Cmp δ σ) (h : Γ p) (hH : h ∈ H)
    (hh : ∀ a : E, h (σ a) = σ a) :
    (V h).map (fun a => G.fD p (δ⁻¹ ((a : OE E) : Qp p))) *ᵥ (fun i => σDp h (G.piD σ (io (integers_isCoefficientRing E) (x i)))) =
      G.fD p (epsL h) ^ N • fun i => G.piD σ (io (integers_isCoefficientRing E) (x i)) := by
  funext i
  have := congrArg (fun v => G.piD σ (io (integers_isCoefficientRing E) (v i))) (hx h hH)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow,
    pi_aB σ δ hδ, projection_galois σ h hh, projection_padicInt] at this ⊢
  rw [this, cyclotomicCharacter_val_eq_algebraMap]

theorem unit_pow (u : (Qp p)ˣ) (w : ℤ) (N : ℕ) (h : 0 ≤ (N : ℤ) + w) :
    G.fD p ((u ^ w : (Qp p)ˣ) : Qp p) * G.fD p (u : Qp p) ^ N = G.fD p (u : Qp p) ^ ((N : ℤ) + w).toNat := by
  rw [← map_pow, ← map_mul, ← map_pow]
  congr 1
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
  congr 1
  omega

theorem unit_inv (u : (Qp p)ˣ) (w : ℤ) :
    G.fD p ((u ^ w : (Qp p)ˣ) : Qp p) * G.fD p ((u ^ (-w) : (Qp p)ˣ) : Qp p) = 1 := by
  rw [← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, map_one]

theorem coord_eig (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (Vd : Γ p → Matrix ι ι (BdRPlus p))
    (M : GL ι (BdRPlus p)) (w : ι → ℤ) (N : ℕ) (Y : ι → BdRPlus p)
    (hM : ∀ g ∈ U, Vd g * M.val.map (σDp g) *
      Matrix.diagonal (fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = M.val)
    (hY : ∀ g ∈ U, Vd g *ᵥ (fun i => σDp g (Y i)) = G.fD p (epsL g) ^ N • Y)
    (j : ℕ) (hj : ∀ s, (j : ℤ) ≤ N + w s) (i : ι) : Z.tD p ^ j ∣ Y i := by
  obtain ⟨c, rfl⟩ : ∃ c, Y = M.val *ᵥ c :=
    ⟨(M⁻¹).val *ᵥ Y, by rw [Matrix.mulVec_mulVec, M.mul_inv, Matrix.one_mulVec]⟩
  have key : ∀ g ∈ U, ∀ s, σDp g (c s) = G.fD p (epsL g) ^ ((N : ℤ) + w s).toNat * c s := by
    intro g hg s
    have hD : Matrix.diagonal (fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) *
        Matrix.diagonal (fun l => G.fD p ((epsL g ^ (-w l) : (Qp p)ˣ) : Qp p)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun l => unit_inv _ _)
    have h1 : Vd g * M.val.map (σDp g) =
        M.val * Matrix.diagonal (fun l => G.fD p ((epsL g ^ (-w l) : (Qp p)ˣ) : Qp p)) := by
      have := congrArg (· * Matrix.diagonal (fun l => G.fD p ((epsL g ^ (-w l) : (Qp p)ˣ) : Qp p))) (hM g hg)
      rw [← this, Matrix.mul_assoc (Vd g * _), hD, Matrix.mul_one]
    have h2 : (fun i => σDp g ((M.val *ᵥ c) i)) = M.val.map (σDp g) *ᵥ (fun s => σDp g (c s)) := by
      funext i; exact RingHom.map_mulVec _ _ _ _
    have h3 := hY g hg
    rw [h2, Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul] at h3
    have h4 := congrArg (fun v => (M⁻¹).val *ᵥ v) h3
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, M.inv_mul, Matrix.one_mul, Matrix.one_mulVec] at h4
    have h5 := congrFun h4 s
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h5
    have h6 := unit_inv (epsL g) (w s)
    rw [← unit_pow (epsL g) (w s) N (by linarith [hj s]), ← one_mul (σDp g (c s)), ← h6, mul_assoc, h5]
    ring
  have ht : ∀ s, Z.tD p ^ j ∣ c s := fun s =>
    (pow_dvd_pow (Z.tD p) (show j ≤ ((N : ℤ) + w s).toNat by have := hj s; omega)).trans (Z.tate_dvd hU _ _ (c s) (fun g hg => by
      rw [key g hg s, sub_self]; exact dvd_zero _) _ le_rfl (.inl le_rfl))
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun s _ => Dvd.dvd.mul_left (ht s) _

theorem pow_dvd_projection_of_hasIntegralEigenbasis {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)} {N : ℕ} {x : ι → BmaxPlusWithCoefficients p (OE E)}
    (hH : IsOpen (H : Set (Γ p))) (hx : IsTwistedInvariant H V N x) (δ : Γ p) (σ : Sg E) (hδ : Cmp δ σ) (w : ι → ℤ)
    (hw : HasBdRPlusEigenbasis V δ w) (j : ℕ) (hj : ∀ s, (j : ℤ) ≤ N + w s) (i : ι) :
    G.xiBdRPlus p ^ j ∣ G.piD σ (io (integers_isCoefficientRing E) (x i)) := by
  obtain ⟨U, M, hU, hM⟩ := hw
  obtain ⟨U2, hU2, hfix⟩ := EmbeddingwiseDivisibility.fix_open σ
  refine (Z.associated_tBdRPlus_xi.pow_pow (n := j)).symm.dvd.trans ?_
  exact coord_eig (H ⊓ U ⊓ U2) ((hH.inter hU).inter hU2) _ M w N _ (fun g hg => hM g hg.1.2)
    (fun g hg => inv_pi hx δ σ hδ g hg.1.1 (hfix g hg.2)) j hj i

end
end PeriodCoordinateOrder
end PeriodModule
end
section

open PadicHodge
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace TwistedPeriodCancellation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem unit_mul_t_pow_mul_cancel (hA : Coef p A) {z : BmaxPlusWithCoefficients p A} (hz : IsUnit z) (m : ℕ) {a b : BmaxPlusWithCoefficients p A}
    (h : (z * tB p A) ^ m * a = (z * tB p A) ^ m * b) : a = b := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    exact ih (hz.mul_left_cancel (sub_eq_zero.1 (eq_zero_of_t_mul_eq_zero₂ hA _ (by linear_combination h))))

theorem ex_cmp {E : PadicCoeffField p} (σ : Sg E) : ∃ δ : Γ p, Cmp δ σ := by
  obtain ⟨δ, hδ⟩ := G.ex_ext σ
  exact ⟨δ⁻¹, fun a => by rw [inv_inv]; exact (hδ a).symm⟩

end
end TwistedPeriodCancellation

theorem ordP (p : ℕ) [Fact p.Prime] : InvariantGivesPeriod p := by
  intro E _ ι _ _ H V g N k w x _ hV hw _ hk hgN hx0 hx hφ
  have hA := integers_isCoefficientRing E
  obtain ⟨m, hm⟩ : ∃ m, m = N - g := ⟨_, rfl⟩
  have h1 : ∀ σ i, xiD p (OE E) ^ (m + k σ) ∣ eS E σ * io hA (x i) := fun σ i => by
    obtain ⟨δ, hδ⟩ := TwistedPeriodCancellation.ex_cmp σ
    exact EmbeddingwiseDivisibility.xiD_pow_dvd_eS_mul_of_dvd σ _ _ (PeriodCoordinateOrder.pow_dvd_projection_of_hasIntegralEigenbasis hV.op hx δ σ hδ (w δ) (hw δ) _ (fun s => by
      have := hk δ σ s hδ; push_cast; omega) i)
  have h2 : ∀ i, xiD p (OE E) ^ m ∣ io hA (x i) := fun i =>
    EmbeddingwiseDivisibility.xi_pow_dvd_of_idempotent_mul m _ fun σ => (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (h1 σ i)
  have h3 : ∀ i, ∃ z', x i = tB p (OE E) ^ m * z' ∧
      (mφ p (OE E)).B z' = (p : BmaxPlusWithCoefficients p (OE E)) ^ (N - m) * z' :=
    fun i => EmbeddingwiseDivisibility.exists_eq_t_pow_mul_of_frobenius_eigen hA m N (x i) (by omega) (hφ i) (h2 i)
  choose x' hx1 hx2 using h3
  have hNm : N - m = g := by omega
  refine ⟨x', ⟨fun i => ?_, fun h hh => ?_, fun σ i => ?_⟩, ?_⟩
  · rw [← hNm]; exact hx2 i
  · funext i
    have e := congrFun (hx h hh) i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
    simp only [hx1, map_mul, map_pow, W.σ_t] at e
    refine TwistedPeriodCancellation.unit_mul_t_pow_mul_cancel hA (show IsUnit (W.zB p (OE E) (chi h)) from isUnit_bmaxPlus_padicInt_of_ne_zero (W.chi_ne h)) m ?_
    rw [Finset.mul_sum]
    have hN : N = m + g := by omega
    calc _ = ∑ j, BreuilKisin.aB (OE E) (V h i j) * ((W.zB p (OE E) (chi h) * tB p (OE E)) ^ m *
          BreuilKisin.gB (OE E) h (x' j)) := Finset.sum_congr rfl fun j _ => by ring
      _ = _ := e
      _ = _ := by rw [hN]; ring
  · rw [xD_id_apply, ← coe_bmaxToDeRham_eq_iota hA]
    obtain ⟨u, hu⟩ := associated_io_tB_xiD hA
    have e : eS E σ * io hA (x i) * ↑u ^ m = xiD p (OE E) ^ m * (eS E σ * io hA (x' i)) := by
      rw [hx1 i, map_mul, map_pow, ← hu]; ring
    exact EmbeddingwiseDivisibility.xi_dvd_cancel hA m (k σ) (e ▸ dvd_mul_of_dvd_left (h1 σ i) _)
  · intro h0
    apply hx0
    funext i
    simp [hx1 i, h0]

end PeriodModule
end
section

open PadicHodge PadicHodge.W TotallyRealModularity.H.k
open scoped TensorProduct

namespace PeriodModule
namespace CrisCyclotomicPeriodFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eps_one : ep p ^ p ≠ 1 := fun h => eps_ne (by rw [h, sub_self])

theorem lam_phi : extA good_φ (lam (ep p ^ p)) = p * lam (ep p ^ p) := by
  have s := levelCoprimality_of_untilt_eq_one (p := p) untilt_epsilonRoot_pow_eq_one_and_ne_one.1
  have h := s.ex.map (extA good_φ)
  rw [map_pow, ainfExtension_algebraMap_of_good, frobenius_teichmuller_ainf₂] at h
  rw [← lam_pow s p]
  exact ((s.pow p).eq h).symm

theorem lam_sig (g : Γ p) : extA (good_σ g) (lam (ep p ^ p)) =
    iC p (algebraMap ℤ_[p] _ (chi g)) * lam (ep p ^ p) := by
  rw [lam_σ (levelCoprimality_of_untilt_eq_one untilt_epsilonRoot_pow_eq_one_and_ne_one.1), lam_eq untilt_epsilonRoot_pow_eq_one_and_ne_one.1 (chi g)]
  intro k
  rw [untilt_rt_galois_ep_pow_eq_cyclotomicCharacter g k, map_pow, map_pow]
  rfl

theorem lam_unit' : IsUnit (algebraMap _ (Bcris p) (lam (ep p ^ p))) := lam_unit untilt_epsilonRoot_pow_eq_one_and_ne_one.1 eps_one

abbrev BQ' (p : ℕ) [Fact p.Prime] : Type := Qp p ⊗[ℤ_[p]] Bcris p

abbrev lt : BQ' p := (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (lam (ep p ^ p))

theorem lt_sig (g : Γ p) : algClosureTensorMap (σB g) (lt (p := p)) = algebraMap (Qp p) _ (epsL g) * lt := by
  rw [lt, tmap_tmul_acris, lam_sig, tmul_acris_padicInt_mul, one_mul]
  rfl

theorem lt_phi : coeffTensorMap (Qp p) (φB (p := p)) (lt (p := p)) = algebraMap (Qp p) _ (p : Qp p) * lt := by
  have e : coeffTensorMap (Qp p) (φB (p := p)) (lt (p := p)) = (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (extA good_φ (lam (ep p ^ p))) := by
    simp only [lt, coeffTensorMap, Algebra.TensorProduct.map_tmul, φB, extendBcris_acrisToBcris]; rfl
  rw [e, lam_phi, show (p : Acris p) * lam (ep p ^ p) = iC p (algebraMap ℤ_[p] _ (p : ℤ_[p])) * lam (ep p ^ p) by
    simp, tmul_acris_padicInt_mul, one_mul, map_natCast]

theorem lt_unit : IsUnit (lt (p := p)) :=
  lam_unit'.map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))

theorem rep (H : Subgroup (Γ p)) (ho : IsOpen (H : Set (Γ p))) : IsRepL H (dgL fun _ : Fin 1 => epsL (p := p)) := by
  refine ⟨ho, fun a _ b _ => Units.ext ?_, ?_⟩
  · simp [dgL, Matrix.diagonal_mul_diagonal, cyclotomicCharacter_map_mul]
  · show ContinuousOn (fun g : Γ p => Matrix.diagonal fun _ : Fin 1 => ((epsL g : (Qp p)ˣ) : Qp p)) _
    exact (continuous_pi fun _ => by simpa using cont_eps (p := p) 1).matrix_diagonal.continuousOn

theorem inv_sig (g : Γ p) (u : (BQ' p)ˣ) (hu : u.val = lt) :
    algebraMap (Qp p) _ (epsL g : Qp p) * algClosureTensorMap (σB g) (u⁻¹ : (BQ' p)ˣ).val = (u⁻¹ : (BQ' p)ˣ).val := by
  have h : algClosureTensorMap (σB g) (u⁻¹ : (BQ' p)ˣ).val * (algebraMap (Qp p) _ (epsL g : Qp p) * u.val) = 1 := by
    rw [hu, ← lt_sig, ← map_mul, ← hu, Units.inv_mul, map_one]
  linear_combination (u⁻¹ : (BQ' p)ˣ).val * h - (algebraMap (Qp p) _ (epsL g : Qp p) * algClosureTensorMap (σB g) (u⁻¹ : (BQ' p)ˣ).val) * u.mul_inv

theorem pow_phi (f : ℕ) : ((coeffTensorMap (Qp p) (φB (p := p))) ^ f) (lt (p := p)) = algebraMap (Qp p) _ ((p : Qp p) ^ f) * lt := by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, AlgHom.mul_apply, lt_phi, map_mul, ih, AlgHom.commutes, map_pow, map_pow]; ring

theorem inv_phi (f : ℕ) (u : (BQ' p)ˣ) (hu : u.val = lt) :
    ((coeffTensorMap (Qp p) (φB (p := p))) ^ f) (u⁻¹ : (BQ' p)ˣ).val =
      (u⁻¹ : (BQ' p)ˣ).val * algebraMap (Qp p) _ ((p : Qp p) ^ f)⁻¹ := by
  set F := (coeffTensorMap (Qp p) (φB (p := p))) ^ f
  set a := algebraMap (Qp p) (BQ' p) ((p : Qp p) ^ f)
  set b := algebraMap (Qp p) (BQ' p) ((p : Qp p) ^ f)⁻¹
  have hab : a * b = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)), map_one]
  have h : F (u⁻¹ : (BQ' p)ˣ).val * (a * u.val) = 1 := by
    rw [hu, ← pow_phi, ← map_mul, ← hu, Units.inv_mul, map_one]
  linear_combination ((u⁻¹ : (BQ' p)ˣ).val * b) * h - (F (u⁻¹ : (BQ' p)ˣ).val * u.val * (u⁻¹ : (BQ' p)ˣ).val) * hab -
    F (u⁻¹ : (BQ' p)ˣ).val * u.mul_inv

end
end CrisCyclotomicPeriodFrobenius

theorem cyclotomicCrystallineFrobenius_holds (p : ℕ) [Fact p.Prime] : CyclotomicCrystallineFrobenius₂ p := by
  intro H f ho _
  obtain ⟨u, hu⟩ := CrisCyclotomicPeriodFrobenius.lt_unit (p := p)
  let W : GL (Fin 1) (EichlerShimuraIwahori.BQ p) :=
    Units.map (Matrix.scalar (Fin 1) : EichlerShimuraIwahori.BQ p →+* Matrix (Fin 1) (Fin 1) (EichlerShimuraIwahori.BQ p)).toMonoidHom u⁻¹
  have hW : ∀ g ∈ H, act σB (dgL fun _ : Fin 1 => epsL) g W.val = W.val := by
    intro g _
    ext i j
    fin_cases i; fin_cases j
    simp [W, act, dgL, Matrix.mul_apply]
    exact CrisCyclotomicPeriodFrobenius.inv_sig g u hu
  refine ⟨⟨CrisCyclotomicPeriodFrobenius.rep H ho, W, hW⟩, W, hW, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp [W, Matrix.mul_apply]
  rw [← AlgHom.coe_pow]
  exact CrisCyclotomicPeriodFrobenius.inv_phi f u hu
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule.TiltResidueGenerator
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem untilt_fix {H : Subgroup (Γ p)} {x : Fl p} (hg : ∀ g ∈ H, σF g x = x) :
    ∀ g ∈ H, σC g (x.untilt : ℂ_[p]) = x.untilt := fun g hg' => by
  have := congrArg (fun y : PadicComplexIntegers₃ p => (y : ℂ_[p])) (untilt_σF g x)
  rw [hg g hg'] at this
  exact this.symm

theorem pow_f {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) {x : Fl p}
    (hx : IsFrobeniusPeriodic x) (hg : ∀ g ∈ H, σF g x = x) : x ^ p ^ f = x := by
  obtain ⟨a, ha, e⟩ := (tate H hH (x.untilt : ℂ_[p])).1 (untilt_fix hg)
  have hn : ‖a‖ ≤ 1 := by rw [← PadicComplex.norm_extends, ← e]; exact nOC _
  have h1 := hf.2 a ha hn
  refine IsFrobeniusPeriodic.eq (by obtain ⟨n, hn, h⟩ := hx; exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h]⟩) hx ?_
  rw [tiltNorm_sub_lt_one_iff_untilt, map_pow]
  push_cast
  rw [e]
  have e2 : ((a ^ p ^ f - a : Qp p) : ℂ_[p]) = (a : ℂ_[p]) ^ p ^ f - a :=
    ((algebraMap (Qp p) ℂ_[p]).map_sub _ _).trans (congrArg (· - _) (map_pow _ _ _))
  rw [← e2, PadicComplex.norm_extends]
  exact h1

theorem residueDegree_of_fixed_pow {H : Subgroup (Γ p)} {j : ℕ} (hj : 0 < j)
    (h : ∀ x : Fl p, IsFrobeniusPeriodic x → (∀ g ∈ H, σF g x = x) → x ^ p ^ j = x) : EichlerShimuraIwahori.ResidueFieldDegreeDivides H j := by
  refine ⟨hj, fun a ha hn => ?_⟩
  obtain ⟨y, hy⟩ := untilt_surj (⟨a, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ : PadicComplexIntegers₃ p)
  obtain ⟨r, hr, hd⟩ := exists_residue_rep_tiltNorm_sub_lt_one y
  have hy' : ∀ g ∈ H, nF (σF g y - y) < 1 := fun g hg => by
    rw [tiltNorm_sub_lt_one_iff_untilt, untilt_σF, hy]
    have : ((σO g ⟨(a : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ : PadicComplexIntegers₃ p) : ℂ_[p]) = a := by
      change σC g (a : ℂ_[p]) = a
      rw [σC_coe, ha g hg]
    rw [this, sub_self, norm_zero]
    exact one_pos
  have hrg : ∀ g ∈ H, σF g r = r := fun g hg => IsFrobeniusPeriodic.eq (hr.σ g) hr (by
    refine (tiltNorm_sub_le_max_sub_sub _ (σF g y) _).trans_lt (max_lt ?_ ((tiltNorm_sub_le_max_sub_sub _ y _).trans_lt (max_lt (hy' g hg) hd)))
    rw [← map_sub, tiltNorm_galois₃, tiltNorm_sub_comm]
    exact hd)
  have e := h r hr hrg
  have h2 : nF (y ^ p ^ j - y) < 1 := by
    refine (tiltNorm_sub_le_max_sub_sub _ (r ^ p ^ j) _).trans_lt (max_lt ?_ (by rw [e, tiltNorm_sub_comm]; exact hd))
    rw [← sub_pow_char_pow, tiltNorm_pow₃]
    exact pow_lt_one₀ (tiltNorm_nonneg₄ _) hd (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  rw [tiltNorm_sub_lt_one_iff_untilt, map_pow, hy] at h2
  have e2 : ((a ^ p ^ j - a : Qp p) : ℂ_[p]) = (a : ℂ_[p]) ^ p ^ j - a :=
    ((algebraMap (Qp p) ℂ_[p]).map_sub _ _).trans (congrArg (· - _) (map_pow _ _ _))
  rw [← PadicComplex.norm_extends, e2]
  exact_mod_cast h2

variable (p) in
def tiltFixedSubring (H : Subgroup (Γ p)) (f : ℕ) : Subring (Fl p) where
  carrier := {x | x ^ p ^ f = x ∧ ∀ g ∈ H, σF g x = x}
  mul_mem' := fun a b => ⟨by rw [mul_pow, a.1, b.1], fun g hg => by rw [map_mul, a.2 g hg, b.2 g hg]⟩
  add_mem' := fun a b => ⟨by rw [add_pow_char_pow, a.1, b.1], fun g hg => by rw [map_add, a.2 g hg, b.2 g hg]⟩
  one_mem' := ⟨one_pow _, fun g _ => map_one _⟩
  zero_mem' := ⟨zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), fun g _ => map_zero _⟩
  neg_mem' := fun {x} a => ⟨(map_neg (iterateFrobenius (Fl p) p f) x).trans (congrArg _ a.1),
    fun g hg => by rw [map_neg, a.2 g hg]⟩

theorem ex_gen {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : RDx H f) :
    ∃ r : Fl p, IsFrobeniusPeriodic r ∧ (∀ g ∈ H, σF g r = r) ∧ ∀ a b, a < b → b < f → r ^ p ^ a ≠ r ^ p ^ b := by
  have f0 := hf.1.1
  have hfin : Finite (tiltFixedSubring p H f) := ((O.fin_fix (R := Fl p) (q := p ^ f)
    (Nat.one_lt_pow f0.ne' (Fact.out : p.Prime).one_lt)).subset fun x hx => hx.1).to_subtype
  let _ : Field (tiltFixedSubring p H f) := (Finite.isField_of_domain (tiltFixedSubring p H f)).toField
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (tiltFixedSubring p H f)ˣ)
  refine ⟨((u : tiltFixedSubring p H f) : Fl p), ⟨f, f0, (u : tiltFixedSubring p H f).2.1⟩, (u : tiltFixedSubring p H f).2.2,
    fun a b hab hbf e => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hr : ((u : tiltFixedSubring p H f) : Fl p) ^ p ^ (d + 1) = u := by
    refine (frobenius_inj (Fl p) p).iterate a ?_
    simp only [iterate_frobenius]
    rw [← pow_mul, ← pow_add, add_comm, ← add_assoc]
    exact e.symm
  have all : ∀ x ∈ tiltFixedSubring p H f, x ^ p ^ (d + 1) = x := by
    intro x hx
    by_cases hx0 : (⟨x, hx⟩ : tiltFixedSubring p H f) = 0
    · have : x = 0 := congrArg Subtype.val hx0
      rw [this, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers (y := Units.mk0 _ hx0)).2 (hu _)
    have hx' : x = ((u : tiltFixedSubring p H f) : Fl p) ^ n := by
      have := congrArg (fun v : (tiltFixedSubring p H f)ˣ => ((v : tiltFixedSubring p H f) : Fl p)) hn
      simpa using this.symm
    rw [hx', ← pow_mul, mul_comm, pow_mul, hr]
  have := hf.2 (d + 1) (residueDegree_of_fixed_pow d.succ_pos fun x hx hg => all x ⟨pow_f hH hf.1 hx hg, hg⟩)
  exact absurd (Nat.le_of_dvd d.succ_pos this) (by omega)

end
end PeriodModule.TiltResidueGenerator
end
section

open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule.InvariantPeriodAverage
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem fB_apply_of_ainf (a : Ainf p) : BreuilKisin.fB (p := p) A (BreuilKisin.iB (p := p) A a) = BreuilKisin.iB (p := p) A (φA a) := BreuilKisin.GaloisInvariantsOfPeriods.B_i (mφ p A) a
theorem gB_iB_apply_ainf (g : Γ p) (a : Ainf p) : BreuilKisin.gB A g (BreuilKisin.iB (p := p) A a) = BreuilKisin.iB (p := p) A (σA g a) := BreuilKisin.GaloisInvariantsOfPeriods.B_i (mσ A g) a
theorem galoisAction_coefficient (g : Γ p) (a : A) : BreuilKisin.gB A g (BreuilKisin.aB (p := p) A a) = BreuilKisin.aB (p := p) A a := BreuilKisin.GaloisInvariantsOfPeriods.B_a (mσ A g) a
theorem frobenius_padicInt (z : ℤ_[p]) : BreuilKisin.fB (p := p) A (W.zB p A z) = W.zB p A z :=
  (fB_apply_of_ainf (algebraMap ℤ_[p] (Ainf p) z)).trans (congrArg (BreuilKisin.iB (p := p) A) (φA.commutes z))
theorem fB_apply_gB (g : Γ p) (y : BmaxPlusWithCoefficients p A) : BreuilKisin.fB (p := p) A (BreuilKisin.gB A g y) = BreuilKisin.gB A g (BreuilKisin.fB (p := p) A y) := (σB_φB g y).symm

variable {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)} {N : ℕ}

theorem inv_smul {y : ι → BmaxPlusWithCoefficients p (OE E)} (hy : IsTwistedInvariant H V N y) {s : BmaxPlusWithCoefficients p (OE E)} (hs : ∀ g ∈ H, BreuilKisin.gB (OE E) g s = s) :
    IsTwistedInvariant H V N (s • y) := fun h hh => by
  have e : (fun i => BreuilKisin.gB (OE E) h ((s • y) i)) = s • fun i => BreuilKisin.gB (OE E) h (y i) := funext fun i => by
    simp [Pi.smul_apply, smul_eq_mul, map_mul, hs h hh]
  rw [e, Matrix.mulVec_smul, hy h hh, smul_comm]

theorem inv_sum {κ : Type} (S : Finset κ) {y : κ → ι → BmaxPlusWithCoefficients p (OE E)} (hy : ∀ k ∈ S, IsTwistedInvariant H V N (y k)) :
    IsTwistedInvariant H V N (∑ k ∈ S, y k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro h _
    simp only [Finset.sum_empty, Pi.zero_apply, map_zero, smul_zero]
    exact Matrix.mulVec_zero _
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    intro h hh
    have e : (fun i => BreuilKisin.gB (OE E) h ((y a + ∑ k ∈ S, y k) i)) =
        (fun i => BreuilKisin.gB (OE E) h (y a i)) + fun i => BreuilKisin.gB (OE E) h ((∑ k ∈ S, y k) i) := funext fun i => by
      simp only [Pi.add_apply, map_add]
    rw [e, Matrix.mulVec_add, hy a (Finset.mem_insert_self a S) h hh,
      ih (fun k hk => hy k (Finset.mem_insert_of_mem hk)) h hh, smul_add]

theorem invariant_frobenius {y : ι → BmaxPlusWithCoefficients p (OE E)} (hy : IsTwistedInvariant H V N y) : IsTwistedInvariant H V N (fun i => BreuilKisin.fB (p := p) (OE E) (y i)) := fun h hh => by
  have e1 : (fun i => BreuilKisin.gB (OE E) h (BreuilKisin.fB (p := p) (OE E) (y i))) = BreuilKisin.fB (p := p) (OE E) ∘ fun i => BreuilKisin.gB (OE E) h (y i) :=
    funext fun i => (fB_apply_gB h (y i)).symm
  have e2 : ((V h).map (BreuilKisin.aB (p := p) (OE E))).map (BreuilKisin.fB (p := p) (OE E)) = (V h).map (BreuilKisin.aB (p := p) (OE E)) := by
    ext i j; exact BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient _
  funext i
  rw [e1, ← e2, ← RingHom.map_mulVec, hy h hh]
  simp [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, frobenius_padicInt]

theorem inv_iter {y : ι → BmaxPlusWithCoefficients p (OE E)} (hy : IsTwistedInvariant H V N y) (j : ℕ) :
    IsTwistedInvariant H V N (fun i => (BreuilKisin.fB (p := p) (OE E))^[j] (y i)) := by
  induction j with
  | zero => exact hy
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact invariant_frobenius ih

theorem σ_iter {g : Γ p} {c : Ainf p} (hc : σA g c = c) (j : ℕ) : σA g (φA^[j] c) = φA^[j] c := by
  induction j with
  | zero => exact hc
  | succ j ih => rw [Function.iterate_succ_apply', σA_φA, ih]

def term (f N : ℕ) (c : Ainf p) (w : BmaxPlusWithCoefficients p (OE E)) (j : ℕ) : BmaxPlusWithCoefficients p (OE E) :=
  (p : BmaxPlusWithCoefficients p (OE E)) ^ (N * (f - 1 - j)) * BreuilKisin.iB (p := p) (OE E) (φA^[j] c) * (BreuilKisin.fB (p := p) (OE E))^[j] w

def frobeniusAverage (f N : ℕ) (c : Ainf p) (y : ι → BmaxPlusWithCoefficients p (OE E)) : ι → BmaxPlusWithCoefficients p (OE E) :=
  ∑ j ∈ Finset.range f, ((p : BmaxPlusWithCoefficients p (OE E)) ^ (N * (f - 1 - j)) * BreuilKisin.iB (p := p) (OE E) (φA^[j] c)) •
    fun i => (BreuilKisin.fB (p := p) (OE E))^[j] (y i)

omit [Fintype ι] [DecidableEq ι] in
theorem frobeniusAverage_apply (f N : ℕ) (c : Ainf p) (y : ι → BmaxPlusWithCoefficients p (OE E)) (i : ι) :
    frobeniusAverage f N c y i = ∑ j ∈ Finset.range f, term f N c (y i) j := by
  simp only [frobeniusAverage, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, term]

theorem inv_avg {f : ℕ} {c : Ainf p} {y : ι → BmaxPlusWithCoefficients p (OE E)} (hy : IsTwistedInvariant H V N y) (hc : ∀ g ∈ H, σA g c = c) :
    IsTwistedInvariant H V N (frobeniusAverage f N c y) :=
  inv_sum _ fun j _ => inv_smul (inv_iter hy j) fun g hg => by
    rw [map_mul, map_pow, map_natCast, gB_iB_apply_ainf, σ_iter (hc g hg)]

omit [Fintype ι] [DecidableEq ι] in
theorem phi_avg {f : ℕ} {c : Ainf p} {y : ι → BmaxPlusWithCoefficients p (OE E)}
    (hy : ∀ i, (BreuilKisin.fB (p := p) (OE E))^[f] (y i) = (p : BmaxPlusWithCoefficients p (OE E)) ^ (f * N) * y i) (hc : φA^[f] c = c) (i : ι) :
    BreuilKisin.fB (p := p) (OE E) (frobeniusAverage f N c y i) = (p : BmaxPlusWithCoefficients p (OE E)) ^ N * frobeniusAverage f N c y i := by
  let T : ℕ → BmaxPlusWithCoefficients p (OE E) := fun j =>
    (p : BmaxPlusWithCoefficients p (OE E)) ^ (N * (f - j)) * BreuilKisin.iB (p := p) (OE E) (φA^[j] c) * (BreuilKisin.fB (p := p) (OE E))^[j] (y i)
  have h1 : ∀ j ∈ Finset.range f, BreuilKisin.fB (p := p) (OE E) (term f N c (y i) j) = T (j + 1) := fun j hj => by
    have : f - 1 - j = f - (j + 1) := by omega
    simp only [term, T, map_mul, map_pow, map_natCast, fB_apply_of_ainf, Function.iterate_succ_apply', this]
  have h2 : ∀ j ∈ Finset.range f, (p : BmaxPlusWithCoefficients p (OE E)) ^ N * term f N c (y i) j = T j := fun j hj => by
    have : N * (f - j) = N + N * (f - 1 - j) := by
      have := Finset.mem_range.1 hj
      rw [show f - j = 1 + (f - 1 - j) by omega, mul_add, mul_one]
    simp only [term, T, this, pow_add]
    ring
  rw [frobeniusAverage_apply, map_sum, Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  have e1 := Finset.sum_range_succ' T f
  have e2 := Finset.sum_range_succ T f
  have e3 : T f = T 0 := by
    simp only [T, Nat.sub_self, Nat.sub_zero, mul_zero, pow_zero, one_mul, hc, hy i,
      Function.iterate_zero, id]
    rw [mul_comm N f]; ring
  rw [e3] at e2
  exact add_right_cancel (e1.symm.trans e2)

end
end PeriodModule.InvariantPeriodAverage
end
section

open PadicHodge
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule.TeichmullerIterateVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem iterate_frobenius_teichmuller (x : Fl p) (j : ℕ) : φA^[j] (tm x) = tm (x ^ p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, frobenius_teichmuller_ainf, ← pow_mul, ← pow_succ]

theorem iter_pow (a : Ainf p) (k j : ℕ) : φA^[j] (a ^ k) = (φA^[j] a) ^ k := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_pow, Function.iterate_succ_apply']

theorem isUnit_of_residueClosure_ne_zero {x : Fl p} (hx : IsFrobeniusPeriodic x) (h0 : x ≠ 0) : IsUnit x := by
  obtain ⟨n, hn, h⟩ := hx
  obtain ⟨m, hm⟩ : ∃ m, p ^ n = m + 2 :=
    ⟨p ^ n - 2, by have := Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt; omega⟩
  have e : x * x ^ (m + 1) = x * 1 := by rw [← pow_succ', ← hm, h, mul_one]
  have e2 := mul_left_cancel₀ h0 e
  exact isUnit_iff_exists_inv.2 ⟨x ^ m, by rw [← pow_succ', e2]⟩

theorem unit_diff {a b : Fl p} (ha : IsFrobeniusPeriodic a) (hb : IsFrobeniusPeriodic b) (hne : a ≠ b) :
    IsUnit (tm a - tm b : Ainf p) := by
  rw [A_unit, map_sub]
  have : c0 (tm a) = a ∧ c0 (tm b) = b := ⟨WittVector.teichmuller_coeff_zero p a, WittVector.teichmuller_coeff_zero p b⟩
  rw [this.1, this.2]
  obtain ⟨n, hn, h1, h2⟩ := ha.two hb
  exact isUnit_of_residueClosure_ne_zero ⟨n, hn, by rw [sub_pow_char_pow, h1, h2]⟩ (sub_ne_zero.2 hne)

theorem p_unit (E : PadicCoeffField p) : IsUnit (p : BmaxPlusWithCoefficients p (OE E)) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := BmaxPlusWithCoefficients p (OE E)) (p : AmaxWithCoefficients p (OE E))
  simpa using this

theorem kill {E : PadicCoeffField p} {ι : Type} {f N : ℕ} (f0 : 0 < f) {r : Fl p} (hr : IsFrobeniusPeriodic r)
    (hd : ∀ a b, a < b → b < f → r ^ p ^ a ≠ r ^ p ^ b) {y : ι → BmaxPlusWithCoefficients p (OE E)}
    (h : ∀ k < f, InvariantPeriodAverage.frobeniusAverage f N (tm r ^ k) y = 0) : y = 0 := by
  funext i
  let v : ℕ → BmaxPlusWithCoefficients p (OE E) := fun j => BreuilKisin.iB (p := p) (OE E) (tm (r ^ p ^ j))
  let z : ℕ → BmaxPlusWithCoefficients p (OE E) := fun j =>
    (p : BmaxPlusWithCoefficients p (OE E)) ^ (N * (f - 1 - j)) * (BreuilKisin.fB (p := p) (OE E))^[j] (y i)
  let M : Matrix (Fin f) (Fin f) (BmaxPlusWithCoefficients p (OE E)) := Matrix.transpose (Matrix.vandermonde fun j : Fin f => v j)
  have hM : M *ᵥ (fun j : Fin f => z j) = 0 := by
    funext k
    have e := congrFun (h k k.2) i
    rw [InvariantPeriodAverage.frobeniusAverage_apply, Pi.zero_apply] at e
    rw [Pi.zero_apply, ← e]
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => v j ^ (k : ℕ) * z j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [InvariantPeriodAverage.term, v, z, iter_pow, iterate_frobenius_teichmuller, map_pow]
    ring
  have hdet : IsUnit M.det := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun a _ => ?_
    refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun b hb => ?_
    have hab : (a : ℕ) < b := Fin.lt_def.1 (Finset.mem_Ioi.1 hb)
    rw [← map_sub]
    refine (unit_diff ?_ ?_ (hd a b hab b.2).symm).map _
    · obtain ⟨n, hn, e⟩ := hr; exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, e]⟩
    · obtain ⟨n, hn, e⟩ := hr; exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, e]⟩
  have hz : (fun j : Fin f => z j) = 0 := by
    rw [← Matrix.one_mulVec (fun j : Fin f => z j), ← Matrix.nonsing_inv_mul M hdet, ← Matrix.mulVec_mulVec, hM,
      Matrix.mulVec_zero]
  have h0 := congrFun hz ⟨0, f0⟩
  simp only [z, Pi.zero_apply, Function.iterate_zero, id] at h0
  exact ((p_unit E).pow _).mul_right_eq_zero.1 h0

end
end PeriodModule.TeichmullerIterateVanishing

namespace PeriodModule
theorem phiF (p : ℕ) [Fact p.Prime] : FrobeniusPowerDescent p := by
  intro E _ ι _ _ H V f N y _ hV hf hy0 hinv hphi
  have hH := hV.op
  obtain ⟨r, hr, hrg, hd⟩ := TiltResidueGenerator.ex_gen hH hf
  have hcf : ∀ k, φA^[f] (tm r ^ k) = tm r ^ k := fun k => by
    rw [TeichmullerIterateVanishing.iter_pow, TeichmullerIterateVanishing.iterate_frobenius_teichmuller, TiltResidueGenerator.pow_f hH hf.1 hr hrg]
  have hcg : ∀ k, ∀ g ∈ H, σA g (tm r ^ k) = tm r ^ k := fun k g hg => by
    rw [map_pow]
    exact congrArg (· ^ k) ((WittVector.map_teichmuller _ _ _).trans (congrArg tm (hrg g hg)))
  by_cases h : ∃ k < f, InvariantPeriodAverage.frobeniusAverage f N (tm r ^ k) y ≠ 0
  · obtain ⟨k, -, hk⟩ := h
    exact ⟨_, hk, InvariantPeriodAverage.inv_avg hinv (hcg k), InvariantPeriodAverage.phi_avg hphi (hcf k)⟩
  · push Not at h
    exact absurd (TeichmullerIterateVanishing.kill hf.1.1 hr hd h) hy0
end PeriodModule
end
