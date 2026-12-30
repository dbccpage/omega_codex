import Mathlib
import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.ChevalleyReplicas
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Chevalley.Mostow

noncomputable section
namespace AbelianMotives.Polar
open Matrix MvPolynomial
open scoped ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

abbrev Poly (n : Type) : Type := MvPolynomial ((n × n) ⊕ (n × n)) ℂ

def point (g : GL n ℂ) : (n × n) ⊕ (n × n) → ℂ := Sum.elim (fun e => g.val e.1 e.2) fun e => (g⁻¹).val e.1 e.2

def ev (g : GL n ℂ) : Poly n →+* ℂ := MvPolynomial.eval (point g)

theorem ev_C (g : GL n ℂ) (a : ℂ) : ev g (C a) = a := eval_C a

theorem ev_X (g : GL n ℂ) (e) : ev g (X e) = point g e := eval_X e

theorem continuous_point (e) : Continuous fun g : GL n ℂ => point g e := by
  rcases e with e | e
  exacts [Units.continuous_val.matrix_elem e.1 e.2, Units.continuous_coe_inv.matrix_elem e.1 e.2]

theorem continuous_ev (p : Poly n) : Continuous fun g : GL n ℂ => ev g p :=
  p.continuous_eval.comp (continuous_pi continuous_point)

def substitute (a b : GL n ℂ) (p : Poly n) : Poly n := bind₁ (Sum.elim
  (fun e => ∑ l, (∑ k, C (a.val e.1 k) * X (.inl (k, l))) * C (b.val l e.2))
  fun e => ∑ l, (∑ k, C ((b⁻¹).val e.1 k) * X (.inr (k, l))) * C ((a⁻¹).val l e.2)) p

theorem ev_substitute (g a b : GL n ℂ) (p : Poly n) : ev g (substitute a b p) = ev (a * g * b) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [substitute, bind₁_C_right, ev_C]
  | add p q h h' => simp only [substitute, map_add] at h h' ⊢; rw [h, h']
  | mul_X p e h =>
    simp only [substitute, map_mul, bind₁_X_right] at h ⊢
    rw [h, ev_X]
    congr 1
    rcases e with e | e <;>
      simp only [Sum.elim_inl, Sum.elim_inr, map_sum, map_mul, ev_C, ev_X, point, _root_.mul_inv_rev, ← mul_assoc, Units.val_mul,
        Matrix.mul_apply]

def IsAlgebraic (G : Subgroup (GL n ℂ)) : Prop := ∃ S : Set (Poly n), ∀ g, g ∈ G ↔ ∀ p ∈ S, ev g p = 0

def IsCompletelyReducible (G : Subgroup (GL n ℂ)) : Prop := ∀ W : Submodule ℂ (n → ℂ), (∀ g : G, ∀ w ∈ W, g.1.val *ᵥ w ∈ W) →
  ∃ W' : Submodule ℂ (n → ℂ), (∀ g : G, ∀ w ∈ W', g.1.val *ᵥ w ∈ W') ∧ IsCompl W W'

def expGL (A : Matrix n n ℂ) : GL n ℂ where
  val := NormedSpace.exp A
  inv := NormedSpace.exp (-A)
  val_inv := by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
  inv_val := by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel, NormedSpace.exp_zero]

theorem coe_expGL (A : Matrix n n ℂ) : (expGL A).val = NormedSpace.exp A := rfl

theorem expGL_neg (A : Matrix n n ℂ) : expGL (-A) = (expGL A)⁻¹ := Units.ext rfl

theorem expGL_smul_add (a b : ℂ) (A : Matrix n n ℂ) : expGL ((a + b) • A) = expGL (a • A) * expGL (b • A) := Units.ext <| by
  rw [Units.val_mul, coe_expGL, coe_expGL, coe_expGL, add_smul,
    Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left a).smul_right b)]

def HasPolarForm (G : Subgroup (GL n ℂ)) : Prop := ∀ g ∈ G, ∃ P : Matrix n n ℂ, P.IsHermitian ∧
  (∀ t : ℝ, expGL ((t : ℂ) • P) ∈ G) ∧ (g * expGL (-P)).val ∈ unitaryGroup n ℂ

theorem IsAlgebraic.isClosed (ha : IsAlgebraic G) : IsClosed (G : Set (GL n ℂ)) := by
  obtain ⟨S, h⟩ := ha
  have : (G : Set (GL n ℂ)) = ⋂ p ∈ S, {g | ev g p = 0} := by
    ext g; exact (h g).trans (Set.mem_iInter₂ (s := fun p (_ : p ∈ S) => {g : GL n ℂ | ev g p = 0})).symm
  rw [this]
  exact isClosed_biInter fun p _ => isClosed_eq (continuous_ev p) continuous_const

theorem IsAlgebraic.conj (ha : IsAlgebraic G) (u : GL n ℂ) : IsAlgebraic (G.map (MulAut.conj u).toMonoidHom) := by
  obtain ⟨S, h⟩ := ha
  refine ⟨substitute u⁻¹ u '' S, fun g => ?_⟩
  rw [Set.forall_mem_image]
  simp only [ev_substitute]
  refine Iff.trans ⟨?_, fun m => ⟨_, m, ?_⟩⟩ (h _)
  · rintro ⟨x, m, rfl⟩
    have : u⁻¹ * (MulAut.conj u).toMonoidHom x * u = x := by change u⁻¹ * (u * x * u⁻¹) * u = x; group
    rwa [this]
  · change u * (u⁻¹ * g * u) * u⁻¹ = g
    group

theorem differentiable_dual_exp {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [FiniteDimensional ℂ B] (L : B →ₗ[ℂ] ℂ) (A : B) :
    Differentiable ℂ fun z : ℂ => L (NormedSpace.exp (z • A)) := by
  have := FiniteDimensional.complete ℂ B
  exact L.toContinuousLinearMap.differentiable.comp fun z => (hasDerivAt_exp_smul_const A z).differentiableAt

theorem differentiable_exp_apply (A : Matrix n n ℂ) (i j) : Differentiable ℂ fun z : ℂ => NormedSpace.exp (z • A) i j :=
  @differentiable_dual_exp (Matrix n n ℂ) Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
    (inferInstanceAs (FiniteDimensional ℂ (Matrix n n ℂ))) (entryLinearMap ℂ ℂ i j) A

open Filter Topology in
theorem IsAlgebraic.expGL_mem (ha : IsAlgebraic G) {A : Matrix n n ℂ} (h : ∀ t : ℝ, expGL ((t : ℂ) • A) ∈ G) (z : ℂ) :
    expGL (z • A) ∈ G := by
  obtain ⟨S, hS⟩ := ha
  refine (hS _).2 fun p m => ?_
  have d : Differentiable ℂ fun z : ℂ => ev (expGL (z • A)) p := by
    clear m
    induction p using MvPolynomial.induction_on with
    | C c => simp only [ev_C]; exact differentiable_const c
    | add p q a b => simp only [map_add]; exact a.add b
    | mul_X p e a =>
      simp only [map_mul, ev_X]
      refine a.mul ?_
      rcases e with e | e
      · exact differentiable_exp_apply A e.1 e.2
      · have := differentiable_exp_apply (-A) e.1 e.2
        simp only [smul_neg] at this
        exact this
  have t : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    (Complex.continuous_ofReal.tendsto' _ _ (by simp)).inf (by simp)
  exact (d.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial
    (t.frequently (.of_forall fun t => (hS _).1 (h t) p m)) (Set.mem_univ z)

theorem isCompact_unitary : IsCompact {g : GL n ℂ | g.val ∈ unitaryGroup n ℂ} := by
  have b : IsCompact (unitaryGroup n ℂ : Set (Matrix n n ℂ)) :=
    (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary
      fun _ m i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary m i j)
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (b.prod (b.image MulOpposite.continuous_op))).of_isClosed_subset
    (b.isClosed.preimage Units.continuous_val) fun g (h : g.val ∈ unitaryGroup n ℂ) => ⟨h, (g⁻¹).val, ?_, rfl⟩
  rw [Units.inv_eq_of_mul_eq_one_left h.1]
  exact Unitary.star_mem h

open MeasureTheory in
theorem exists_average {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] (f : Y → GL n ℂ) (hf : Continuous f) (p : Poly n) (c : Y → ℂ)
    (hc : Continuous c) : ∃ q : Poly n, ∀ x, ev x q = ∫ h, c h * ev (x * f h) p ∂μ := by
  have int (x) (p : Poly n) {c : Y → ℂ} (hc : Continuous c) : Integrable (fun h => c h * ev (x * f h) p) μ :=
    (hc.mul ((continuous_ev p).comp (continuous_const.mul hf))).integrable_of_hasCompactSupport (.of_compactSpace _)
  induction p using MvPolynomial.induction_on generalizing c with
  | C a => exact ⟨C (∫ h, c h * a ∂μ), fun x => by simp only [ev_C]⟩
  | add p q a b =>
    obtain ⟨⟨p', a⟩, q', b⟩ := And.intro (a c hc) (b c hc)
    exact ⟨p' + q', fun x => by simp only [map_add, mul_add, a, b, integral_add (int x p hc) (int x q hc)]⟩
  | mul_X p e a =>
    obtain ⟨l, r, he⟩ : ∃ l r : n → (n × n) ⊕ (n × n), ∀ x y : GL n ℂ, point (x * y) e = ∑ k, point x (l k) * point y (r k) := by
      rcases e with e | e
      · exact ⟨fun k => .inl (e.1, k), fun k => .inl (k, e.2), fun x y => by
          simp only [point, Sum.elim_inl, Units.val_mul, Matrix.mul_apply]⟩
      · exact ⟨fun k => .inr (k, e.2), fun k => .inr (e.1, k), fun x y => by
          simp only [point, Sum.elim_inr, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply, mul_comm]⟩
    have cont (k) : Continuous fun h => c h * point (f h) (r k) := hc.mul ((continuous_point _).comp hf)
    choose q hq using fun k => a _ (cont k)
    refine ⟨∑ k, X (l k) * q k, fun x => ?_⟩
    simp only [map_sum, map_mul, ev_X, hq, ← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (int x p (cont k)).const_mul _]
    congr 1
    ext h
    simp only [he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

theorem IsAlgebraic.mem_of_entries (ha : IsAlgebraic G) {g : GL n ℂ} (h : ∀ q : MvPolynomial (n × n) ℂ,
    (∀ s ∈ G, q.eval (fun e => s.val e.1 e.2) = 0) → q.eval (fun e => g.val e.1 e.2) = 0) : g ∈ G := by
  obtain ⟨S, hS⟩ := ha
  refine (hS _).2 fun p m => ?_
  have d (s : GL n ℂ) : (mvPolynomialX n n ℂ).det.eval (fun e => s.val e.1 e.2) = s.val.det := by
    rw [RingHom.map_det, mvPolynomialX_mapMatrix_eval]
  have adj (s : GL n ℂ) (i j) : ((mvPolynomialX n n ℂ).adjugate i j).eval (fun e => s.val e.1 e.2) = s.val.det * (s⁻¹).val i j := by
    have e1 := RingHom.map_adjugate (MvPolynomial.eval fun e : n × n => s.val e.1 e.2) (mvPolynomialX n n ℂ)
    rw [mvPolynomialX_mapMatrix_eval] at e1
    have e2 : s.val.adjugate = s.val.det • (s⁻¹).val := by
      rw [← Units.mul_inv_cancel_right s.val.adjugate s, adjugate_mul, smul_mul_assoc, one_mul]
    exact congrFun₂ (e1.trans e2) i j
  obtain ⟨N, q, e⟩ : ∃ (N : ℕ) (q : MvPolynomial (n × n) ℂ), ∀ s : GL n ℂ,
      q.eval (fun e => s.val e.1 e.2) = s.val.det ^ N * ev s p := by
    clear m
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨0, C c, fun s => by rw [eval_C, ev_C, pow_zero, one_mul]⟩
    | add p q a b =>
      obtain ⟨⟨N, p', a⟩, M, q', b⟩ := And.intro a b
      refine ⟨N + M, (mvPolynomialX n n ℂ).det ^ M * p' + (mvPolynomialX n n ℂ).det ^ N * q', fun s => ?_⟩
      simp only [map_add, map_mul, map_pow, d, a, b]
      ring
    | mul_X p e a =>
      obtain ⟨N, q, a⟩ := a
      rcases e with e | e
      · exact ⟨N, q * X e, fun s => by rw [map_mul, map_mul, a, eval_X, ev_X, mul_assoc]; rfl⟩
      · refine ⟨N + 1, q * (mvPolynomialX n n ℂ).adjugate e.1 e.2, fun s => ?_⟩
        rw [map_mul, map_mul, a, adj, ev_X, show point s (.inr e) = (s⁻¹).val e.1 e.2 from rfl]
        ring
  have := h q fun s hs => by rw [e, (hS s).1 hs p m, mul_zero]
  rw [e] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ g.det_ne_zero)

open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.SatoTate in
theorem IsAlgebraic.mem_of_zariski (ha : IsAlgebraic G) {g : GL n ℂ} (h : g.val ∈ zariski (Units.val '' (G : Set (GL n ℂ)))) :
    g ∈ G := ha.mem_of_entries fun q z => by
  have : IsPoly fun x : Matrix n n ℂ => q.eval fun e => x e.1 e.2 := by
    clear z
    induction q using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact .const c
    | add p q a b => simp only [map_add]; exact a.add b
    | mul_X p e a => simp only [map_mul, eval_X]; exact a.mul (IsPoly.id.entry e.1 e.2)
  exact h _ this.mem (Set.forall_mem_image.2 z)

open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.SatoTate in
theorem exists_log (g : GL n ℂ) : ∃ P : Matrix n n ℂ, P.IsHermitian ∧ (g * expGL (-P)).val ∈ unitaryGroup n ℂ ∧
    ∀ t : ℂ, NormedSpace.exp (t • P) ∈ zariski (Set.range fun j : ℕ => (star g.val * g.val) ^ j) := by
  have p : (star g.val * g.val).PosDef := .conjTranspose_mul_self g.val (mulVec_injective_of_isUnit g.isUnit)
  have z (i) : (p.1.eigenvalues i : ℂ) ≠ 0 := mod_cast (p.eigenvalues_pos i).ne'
  obtain ⟨Φ, e, s, x⟩ : ∃ Φ : (n → ℂ) →ₐ[ℂ] Matrix n n ℂ, star g.val * g.val = Φ (p.1.eigenvalues ·) ∧
      (∀ x, star (Φ x) = Φ (star x)) ∧ ∀ x, NormedSpace.exp (Φ x) = Φ fun i => Complex.exp (x i) :=
    let c := Unitary.conjStarAlgAut ℂ _ p.1.eigenvectorUnitary
    ⟨c.toAlgEquiv.toAlgHom.comp (diagonalAlgHom ℂ), p.1.spectral_theorem,
      fun x => (map_star c _).symm.trans congr(c $(diagonal_conjTranspose x)), fun x => by
        have := Matrix.exp_units_conj (Unitary.toUnits p.1.eigenvectorUnitary) (diagonal x)
        rw [Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ] at this
        exact this⟩
  let l : n → ℂ := fun i => ((Real.log (p.1.eigenvalues i) / 2 : ℝ) : ℂ)
  have pw (t : ℂ) : NormedSpace.exp (t • Φ l) = Φ fun i => (p.1.eigenvalues i : ℂ) ^ (t / 2) := by
    rw [← map_smul, x]
    congr 1
    ext i
    rw [Complex.cpow_def_of_ne_zero (z i), ← Complex.ofReal_log (p.eigenvalues_pos i).le]
    congr 1
    simp only [l, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have herm : (Φ l).IsHermitian := (s l).trans (congrArg Φ (funext fun i => Complex.conj_ofReal _))
  refine ⟨Φ l, herm, mem_unitaryGroup_iff'.2 ?_, fun t => ?_⟩
  · have h1 : star (NormedSpace.exp (-Φ l)) = NormedSpace.exp (-Φ l) := herm.neg.exp
    rw [Units.val_mul, coe_expGL, star_mul, h1, mul_assoc, ← mul_assoc _ g.val, ← neg_one_smul ℂ, pw]
    refine (congrArg (fun y => _ * (y * _)) e).trans ?_
    simp only [← map_mul]
    rw [← map_one Φ]
    congr 1
    ext i
    simp only [Pi.mul_apply, Pi.one_apply]
    rw [mul_left_comm, ← Complex.cpow_add _ _ (z i), show (-1 / 2 + -1 / 2 : ℂ) = -1 by ring, Complex.cpow_neg_one,
      mul_inv_cancel₀ (z i)]
  have := (IsChevalleyReplica.pi (fun a => (‖a‖ : ℂ) ^ (t / 2)) (p.1.eigenvalues ·)).mem_zariski (by simp)
    (by simp [Complex.mul_cpow_ofReal_nonneg])
  simp only [Function.comp_def, Complex.norm_of_nonneg (p.eigenvalues_pos _).le] at this
  rw [pw]
  exact zariski.map this Φ (Set.forall_mem_range.2 fun j => subset_zariski ⟨j, by rw [map_pow, ← e]⟩) (.linear Φ.toLinearMap)

theorem exists_polar (g : GL n ℂ) : ∃ P : Matrix n n ℂ, P.IsHermitian ∧ (g * expGL (-P)).val ∈ unitaryGroup n ℂ :=
  (exists_log g).imp fun _ h => ⟨h.1, h.2.1⟩

theorem IsAlgebraic.hasPolarForm (ha : IsAlgebraic G) (s : ∀ g ∈ G, star g ∈ G) : HasPolarForm G := fun g hg => by
  obtain ⟨P, h1, h2, h3⟩ := exists_log g
  refine ⟨P, h1, fun t => ha.mem_of_zariski (GaussianFoundations.SlidingFunctions.SatoTate.zariski_mono ?_ (h3 t)), h2⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨(star g * g) ^ j, G.pow_mem (G.mul_mem (s g hg) hg) j, by rw [Units.val_pow_eq_pow_val]; rfl⟩

theorem exists_selfAdjoint (hr : IsCompletelyReducible G) (ha : IsAlgebraic G) :
    ∃ u : GL n ℂ, ∀ g ∈ G.map (MulAut.conj u).toMonoidHom, star g ∈ G.map (MulAut.conj u).toMonoidHom := by
  let e := Fintype.equivFin n
  let R := reindexAlgEquiv ℂ ℂ e
  let ρ : G →* Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
    { toFun g := R g.1.val
      map_one' := map_one R
      map_mul' a b := map_mul R _ _ }
  let φ := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  have act (g : G) (v : n → ℂ) : ρ g *ᵥ φ v = φ (g.1.val *ᵥ v) := by
    refine (submatrix_mulVec_equiv g.1.val _ e.symm e.symm).trans ?_
    have : (φ v ∘ e.symm.symm) = v := funext fun i => congrArg v (e.symm_apply_apply i)
    rw [this]
    rfl
  obtain ⟨x, hx⟩ := GaussianFoundations.SlidingFunctions.Chevalley.mostow ρ fun V hV => by
    obtain ⟨W, rfl⟩ := (Submodule.orderIsoMapComap φ).surjective V
    obtain ⟨W', h1, h2⟩ := hr W fun g w hw => by
      obtain ⟨y, hy, e'⟩ := hV g _ (Submodule.mem_map_of_mem (f := φ.toLinearMap) hw)
      obtain rfl : y = g.1.val *ᵥ w := φ.injective (e'.trans (act g w))
      exact hy
    refine ⟨Submodule.orderIsoMapComap φ W', ?_, (Submodule.orderIsoMapComap φ).isCompl h2⟩
    rintro g _ ⟨w, hw, rfl⟩
    exact ⟨_, h1 g w hw, (act g w).symm⟩
  let u : GL n ℂ := Units.map R.symm.toMulEquiv.toMonoidHom x
  have hu (g : G) : x.val * ρ g * x⁻¹.val = R (u * g.1 * u⁻¹).val := by
    change _ = R (R.symm x.val * g.1.val * R.symm x⁻¹.val)
    rw [map_mul, map_mul, R.apply_symm_apply, R.apply_symm_apply]
    rfl
  have evR (q : MvPolynomial (n × n) ℂ) (A : Matrix n n ℂ) :
      (rename (Prod.map e e) q).eval (fun i => R A i.1 i.2) = q.eval fun i => A i.1 i.2 := by
    rw [eval_rename]
    congr 2
    ext i
    change A (e.symm (e i.1)) (e.symm (e i.2)) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  refine ⟨u, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  refine (ha.conj u).mem_of_entries fun q z => ?_
  have := hx (rename (Prod.map e e) q) (fun s => by rw [hu, evR]; exact z _ ⟨s.1, s.2, rfl⟩) ⟨g, hg⟩
  rw [hu] at this
  exact (evR q (u * g * u⁻¹).valᴴ).symm.trans this

theorem exists_hasPolarForm (hr : IsCompletelyReducible G) (ha : IsAlgebraic G) :
    ∃ u : GL n ℂ, HasPolarForm (G.map (MulAut.conj u).toMonoidHom) :=
  (exists_selfAdjoint hr ha).imp fun u s => (ha.conj u).hasPolarForm s

end AbelianMotives.Polar
