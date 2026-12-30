import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.LatticeTwist
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.FrobeniusDivisibility
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Irreducible.Main

noncomputable section

open NumberField Matrix FontaineMazurTheory.Local.Lattice FontaineMazurTheory.Local.Infinity
open FontaineMazurTheory.Character (AdicBase IsGoodFrobenius IsTate)
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Hodge.Twist

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {ℓ w r : ℕ} [Fact ℓ.Prime] {B : AdicBase ℓ} {bad : Finset ℕ} {H H₀ : Subgroup Gal(Ω/ℚ)}
  {ψ : K → ℂ} {τ Ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {s : InfinitePlace B.E} {σ : PadicAlgCl ℓ →+* ℂ} {U : K → Matrix (Fin r) (Fin r) ℂ}
  {v : T.Place}

theorem realises_conj (h : T.Realises σ H w τ U) : T.Realises ((starRingEnd ℂ).comp σ) H w τ fun k => (U k).map conj where
  map_mul a b := by rw [h.map_mul a b, Matrix.map_mul]
  unitary m := mem_unitaryGroup_iff.2 <| by
    have := congrArg (starRingEnd ℂ).mapMatrix (mem_unitaryGroup_iff.1 (h.unitary m))
    rwa [_root_.map_mul, _root_.map_one] at this
  zero m := by simp [h.zero m]
  rank_eq := h.rank_eq
  lipschitz := h.lipschitz.imp fun _ k a b i j => by rw [map_apply, map_apply, ← _root_.map_sub, Complex.norm_conj]; exact k ..
  trace_eq v hp good κ i := by rw [← AddMonoidHom.map_trace, h.trace_eq v hp good, map_div₀, _root_.map_pow, Complex.conj_ofReal]; rfl

variable (T w ψ U) in
def IsMonomial (v : T.Place) : Prop := ∃ (P Q : Matrix (Fin r) (Fin r) ℂ) (a : Fin r → Fin (w + 1)), Q * P = 1 ∧
  ∀ φ ∈ localSet (T.kernel v), T.gal φ.sheet = 1 → ∀ i, P i ᵥ* U φ.sheet = (ψ φ.sheet ^ (a i).1 * conj (ψ φ.sheet) ^ (w - a i)) • P i

theorem IsMonomial.conjugate : IsMonomial T w ψ U v → IsMonomial T w (fun k => conj (ψ k)) (fun k => (U k).map conj) v :=
  fun ⟨P, Q, a, inv, e⟩ => ⟨P.map conj, Q.map conj, a, by rw [← Matrix.map_mul, inv]; simp, fun φ m one i => funext fun k => by
    simpa [vecMul, dotProduct] using congrArg conj (congrFun (e φ m one i) k)⟩

theorem isMonomial {h a} (chart : T.IsComplexChart v ψ h) (e : HasExponents (w + 2) (fun z => U (h z).sheet) a)
    (inner : ∀ i, 0 < a i ∧ a i < w + 2) : IsMonomial T w ψ U v := by
  obtain ⟨Q, unit, eq⟩ := e.exists_unitary
  refine ⟨star Q, Q, fun i => ⟨a i - 1, by have := inner i; omega⟩, unit.2, fun φ m one i => ?_⟩
  obtain ⟨z, rfl⟩ := (chart.mem_range φ).2 ⟨m, one⟩
  have norm : ‖ψ (h z).sheet‖ = 1 := by simp [chart.character]
  rw [← mul_apply_eq_vecMul, eq, ← mul_assoc, ← mul_assoc, unit.1, one_mul]
  ext k
  rw [diagonal_mul]
  refine congrArg (· * star Q i k) ?_
  rw [← Complex.inv_eq_conj norm, inv_pow, ← div_eq_mul_inv, ← zpow_natCast_sub_natCast₀ (norm_ne_zero_iff.1 (by simp [norm]))]
  simp only [unitaryChar, ← chart.character, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  have := inner i
  congr 1; omega

variable {x : Gal(Ω/ℚ) →* B.Adic} {R : H →* Matrix (Fin r) (Fin r) B.Adic}

theorem exists_twists {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ} (tate : IsTate χ) (cx : IsChar bad H x) (ex : ∀ g, B.toCl (x g) = χ g)
    (hx : ∀ p φ, IsGoodFrobenius bad p φ → x φ = p) (form : IsForm B bad (w + 2) τ R) (hU : T.Realises σ H (w + 2) τ U)
    (conductor : T.LogConductor) (sub : T.bad ⊆ bad) (line : IsLine T σ H₀ 1 Ψ ψ) (le : H ≤ H₀)
    {R₁ R₂ : H₀ →* Matrix (Fin 1) (Fin 1) B.Adic} (form₁ : IsForm B bad 1 Ψ R₁) (form₂ : IsForm B bad 1 (fun g => χ g ^ 1 * Ψ g⁻¹) R₂)
    {E : Subfield (PadicAlgCl ℓ)} (agree : ∀ y, B.j y ∈ E → B.embedding s y = σ (B.j y))
    (values : ∀ p φ, IsGoodFrobenius bad p φ → τ φ ∈ E ∧ Ψ φ ∈ E) :
    ∃ V : Fin (w + 1) → Rep T B.toBase (Fin r), (∀ j, (V j).sub = H) ∧ (∀ j, NoPoles.IsWeightZero (V j) s bad) ∧
      (∀ v, (T.prime v).Prime → T.prime v ∉ bad → T.gal (T.sheet v) ∈ H → ∃ U : Matrix (Fin r) (Fin r) ℂ, ∀ j, ∃ c : 𝓞 B.E,
        ‖B.emb c‖ ≤ T.prime v ^ w ∧ B.emb c s • (V j).real (T.sheet v) = U ∧
        algebraMap _ B.Adic c • (V j).adic (T.gal (T.sheet v)) = x (T.gal (T.sheet v))⁻¹ • IsForm.adic R (T.gal (T.sheet v))) ∧
      ∀ v, IsMonomial T w ψ U v → Submodule.span ℂ {l : Fin r → ℂ | ∃ j, ∀ φ ∈ localSet (T.kernel v),
        T.gal φ.sheet = 1 → l ᵥ* (V j).real φ.sheet = l} = ⊤ := by
  have agrees {t : Gal(Ω/ℚ) → _} (m : ∀ p φ, IsGoodFrobenius bad p φ → t φ ∈ E) : Agrees bad s σ t :=
    fun p φ g y e => e ▸ agree y (e ▸ m p φ g)
  obtain ⟨y, y', f, f', norm⟩ : ∃ y y', IsFactor T bad s H 1 y ψ ∧ IsFactor T bad s H 1 y' (fun k => conj (ψ k)) ∧ ∀ g ∈ H, y g * y' g = x g := by
    have f := isFactor form₁ line le sub (agrees fun p φ g => (values p φ g).2)
    refine ⟨_, _, f, isFactor form₂ (line.dual tate) le sub (agrees fun p φ g => ?_), fun g m => B.toCl_injective ?_⟩
    · rw [pow_one, ← ex, hx p φ g, _root_.map_natCast, line.apply_inv]
      exact mul_mem (natCast_mem E p) (inv_mem (values p φ g).2)
    have := congrArg B.toCl (f.char.inv_mul m)
    simp only [_root_.map_mul, _root_.map_one, form₁.trace_adic, form₂.trace_adic, ex] at this ⊢
    linear_combination χ g * this
  have degree (a : Fin (w + 1)) : a + (w - a) = w := by omega
  have product {A : Type} [CommMonoid A] (a : Fin (w + 1)) (p q : A) : p ^ a.1 * q ^ (w - a) * (q ^ a.1 * p ^ (w - a)) = (p * q) ^ w := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, mul_comm q, ← pow_add, degree]
  have unit {k} (m : T.gal k ∈ H) : ψ k * conj (ψ k) = 1 := by simp [Complex.mul_conj', line.norm_eq (le m)]
  have monomial {y y' ψ ψ'} (f : IsFactor T bad s H 1 y ψ) (f' : IsFactor T bad s H 1 y' ψ') (a : Fin (w + 1)) :
      IsFactor T bad s H w (y ^ a.1 * y' ^ (w - a)) (ψ ^ a.1 * ψ' ^ (w - a)) := by
    simpa only [degree] using (f.pow a).mul (f'.pow (w - a))
  choose V eH adic real zero using fun a =>
    exists_isWeightZero cx hx form hU conductor sub (agrees fun p φ g => (values p φ g).1) (monomial f' f a)
  simp only [Pi.mul_apply, Pi.pow_apply] at adic real
  refine ⟨V, eH, zero, fun v hp good m => ⟨((√(T.prime v) : ℝ) : ℂ) ^ w • U (T.sheet v), fun a => ?_⟩, ?_⟩
  · obtain ⟨c, e, bound, value⟩ := (monomial f f' a).values v hp good 1
    simp only [inv_one, one_mul, mul_one, Pi.mul_apply, Pi.pow_apply] at e bound value
    refine ⟨c, bound.trans ?_, ?_, ?_⟩
    · gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, le_self_pow₀ (mod_cast hp.one_le) two_ne_zero⟩
    · rw [value, real, smul_smul, mul_assoc, product, unit m, one_pow, mul_one]
    · rw [← e, adic, smul_smul, mul_left_comm, product, norm _ m, pow_succ', mul_assoc, ← mul_pow, cx.inv_mul m, one_pow, mul_one]
  rintro v ⟨P, Q, a, inv, e⟩
  refine top_unique fun l _ => ?_
  rw [← vecMul_one l, ← inv, ← vecMul_vecMul, vecMul_eq_sum]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a i, fun φ m one => ?_⟩)
  rw [real, vecMul_smul, e φ m one, smul_smul, mul_comm, product, unit (one ▸ H.one_mem), one_pow, one_smul]

theorem divides_of_not_hasPole (hx : ∀ p φ, IsGoodFrobenius bad p φ → x φ = p) (form : IsForm B bad w τ R)
    {V : Rep T B.toBase (Fin r)} (eH : V.sub = H) (adic : ∀ g, V.adic g = x g⁻¹ • IsForm.adic R g) (h : ¬Poles.HasPole V bad) :
    Divides 1 H τ := by
  have : NeZero r := ⟨form.pos.ne'⟩
  refine ⟨bad, fun p φ g i m α mem => ?_⟩
  have int : IsIntegral ℤ (V.adic (φ ^ i)) := by_contra fun n => h ⟨p, φ, i, g, eH.ge m, n⟩
  let ρ := B.toCl.mapMatrix.toMonoidHom.comp R
  rw [Character.eigenvalues_eq_roots ρ (fun g => (form.trace_eq g).symm.trans (AddMonoidHom.map_trace ..)) ⟨_, m⟩] at mem
  have value : B.toCl (x (φ ^ i)⁻¹) = ((p : PadicAlgCl ℓ) ^ i)⁻¹ :=
    (map_inv (B.toCl.toMonoidHom.comp x) _).trans (by simp [hx p φ g])
  have eq : B.toCl.mapMatrix (V.adic (φ ^ i)) = ((p : PadicAlgCl ℓ) ^ i)⁻¹ • ρ ⟨_, m⟩ := by
    rw [adic, IsForm.adic_coe ⟨_, m⟩, ← value]; ext; exact _root_.map_mul B.toCl _ _
  have spec : α / p ^ (i * 1) ∈ spectrum (PadicAlgCl ℓ) (B.toCl.mapMatrix (V.adic (φ ^ i))) := by
    rw [eq, mul_one, div_eq_inv_mul]
    exact (spectrum.smul_mem_smul_iff (r := Units.mk0 ((p : PadicAlgCl ℓ) ^ i)⁻¹ (by simp [g.1.ne_zero]))).2
      (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots mem))
  obtain ⟨f, monic, zero⟩ : IsIntegral ℤ (B.toCl.mapMatrix (V.adic (φ ^ i))) := map_isIntegral_int _ int
  have := spectrum.subset_polynomial_aeval _ (f.map (algebraMap ℤ (PadicAlgCl ℓ))) ⟨_, spec, rfl⟩
  rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, zero, spectrum.zero_eq] at this
  exact ⟨f, monic, (Polynomial.eval_map ..).symm.trans this⟩

end FontaineMazurTheory.Local.Hodge.Twist
