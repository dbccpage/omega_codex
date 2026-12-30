import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.Field
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace SteinbergRankThree
open Half GaussianFoundations GaussianFoundations.Motives Topology Polynomial Special

variable [Datum] {δ : D}

theorem Special.aeval_matL (δ) : aeval (matL δ) ((poly δ).map embL) = 0 := by
  rw [← map_aeval_eq_aeval_map (φ := embL) (ψ := matL) (RingHom.ext fun a => (matL_algebraMap a).symm)]; simp

theorem Inert.independent_pow (h : Inert δ) {α : Cl} (r : aeval α ((poly δ).map embL) = 0) : LinearIndependent ℚ_[ℓ] fun i : Fin 3 => α ^ i.1 := by
  have i := linearIndependent_pow (K := ℚ_[ℓ]) α
  rwa [← minpoly.eq_of_irreducible_of_monic h.irreducible r ((monic_poly δ).map embL), natDegree_map, natDegree_poly] at i

theorem Inert.independent_rows (h : Inert δ) : LinearIndependent ℚ_[ℓ] fun i : Fin 3 => (matL δ ^ i.1) 2 := by
  obtain ⟨α, r⟩ := IsAlgClosed.exists_aeval_eq_zero Cl _ (degree_pos_of_irreducible h.irreducible).ne'
  refine Fintype.linearIndependent_iff.2 fun v e => Fintype.linearIndependent_iff.1 (h.independent_pow r) v ?_
  obtain ⟨a, b, k⟩ | k := h.irreducible.isCoprime_or_dvd (∑ i, v i • X ^ i.1)
  · rw [mul_comm b] at k
    have e : (∑ i, v i • matL δ ^ i.1) 2 = 0 := by ext j; simpa [Matrix.sum_apply] using congrFun e j
    have k : (∑ i, v i • matL δ ^ i.1) * aeval (matL δ) b = 1 := by simpa [aeval_matL] using congrArg (aeval (matL δ)) k
    simpa [Matrix.mul_apply_eq_vecMul, e] using congrFun₂ k 2 2
  · simpa using aeval_eq_zero_of_dvd_aeval_eq_zero k r

theorem Inert.existsUnique_eigen (h : Inert δ) {α : Cl} (r : aeval α ((poly δ).map embL) = 0) : ∃! z : Hs, z.Eigen (matL δ) α := by
  have o := (monic_poly δ).map embL
  have i := h.independent_pow r
  have c := aeval_matL δ
  have j := h.independent_rows
  obtain ⟨b, e⟩ : ∃ b : Module.Basis (Fin 3) ℚ_[ℓ] (Fin 3 → ℚ_[ℓ]), ∀ i, b i = (matL δ ^ i.1) 2 :=
    ⟨basisOfLinearIndependentOfCardEqFinrank j (by simp), by simp⟩
  let φ := b.constr ℚ_[ℓ] fun i => α ^ i.1
  have k (i : Fin 3) : φ ((matL δ ^ i.1) 2) = α ^ i.1 := by rw [← e]; exact b.constr_basis ..
  have p (n : ℕ) : φ ((matL δ ^ n) 2) = α ^ n := by
    have l : (X ^ n %ₘ (poly δ).map embL).natDegree < 3 := by simpa using natDegree_modByMonic_lt (X ^ n) o h.irreducible.ne_one
    rw [← aeval_X_pow (R := ℚ_[ℓ]) α, ← aeval_X_pow (R := ℚ_[ℓ]) (matL δ), ← aeval_modByMonic_eq_self_of_root r,
      ← aeval_modByMonic_eq_self_of_root c, aeval_eq_sum_range' l, aeval_eq_sum_range' l, Finset.sum_range, Finset.sum_range]
    simp only [← k, ← map_smul, ← map_sum]; exact congrArg φ (by ext; simp [Matrix.sum_apply])
  obtain ⟨z, v⟩ : ∃ z : Hs, ∀ i, z.vec i = φ ((1 : M3 ℚ_[ℓ]) i) := by
    have := (Matrix.linearIndependent_rows_of_isUnit (isUnit_one (M := M3 ℚ_[ℓ]))).map' φ
      (LinearMap.ker_eq_bot.2 (b.injective_constr_of_linearIndependent (R₂ := ℚ_[ℓ]) i))
    exact ⟨⟨fun i => φ ((1 : M3 ℚ_[ℓ]) i), by simpa using p 0, this⟩, fun _ => rfl⟩
  have f : z.form = φ := (Pi.basisFun _ _).ext fun i => by
    rw [show Pi.basisFun ℚ_[ℓ] _ i = (1 : M3 ℚ_[ℓ]) i by ext; simp [Matrix.one_eq_pi_single], z.form_one, v]
  refine ⟨z, fun i => ?_, fun y t => ?_⟩
  · have : φ ∘ₗ (matL δ).vecMulLinear = α • φ := b.ext fun i => by
      rw [LinearMap.smul_apply, e, p, smul_eq_mul, ← pow_succ', ← p, pow_succ]; simp [e, Matrix.mul_apply_eq_vecMul]
    simpa [f, v, ← Matrix.mul_apply_eq_vecMul] using LinearMap.congr_fun this ((1 : M3 ℚ_[ℓ]) i)
  · have q (n : ℕ) : y.Eigen (matL δ ^ n) (α ^ n) := by
      induction n with
      | zero => simpa using y.eigen_algebraMap 1
      | succ n k => simpa [pow_succ] using k.mul t
    have : y.form = φ := b.ext fun i => by rw [e, p, (q _).eq]
    ext i; rw [← y.form_one, this, v]

theorem Inert.existsUnique_special (h : Inert δ) {β : Qbar} (r : (poly δ).eval₂ embE β = 0) :
    ∃! x : Special, ∃ a, x.incl a = δ ∧ x.emb a = β := by
  obtain ⟨z, e, u⟩ := h.existsUnique_eigen (α := qbar β) (by
    rw [aeval_def, eval₂_map, ← qbar.map_zero, ← r, hom_eval₂]; exact eval₂_congr (RingHom.ext (by simp [embE])) rfl rfl)
  refine ⟨⟨z, δ, ⟨_, e⟩, h⟩, ⟨⟨δ, _, e⟩, rfl, qbar.injective ((qbar_emb ..).trans e.eq)⟩, ?_⟩
  rintro x ⟨a, rfl, rfl⟩
  exact Special.ext (u _ (by simpa using x.eigen a))

theorem Inert.exists_special (h : Inert δ) : ∃ x : Special, δ ∈ x.pt.field := by
  obtain ⟨β, r⟩ := IsAlgClosed.exists_eval₂_eq_zero embE (poly δ) (degree_pos_of_irreducible (irreducible_poly h.1)).ne'
  obtain ⟨x, ⟨a, rfl, -⟩, -⟩ := h.existsUnique_special r
  exact ⟨x, x.incl_mem a⟩

theorem Special.eval₂_poly (x : Special) (a) : (poly (x.incl a)).eval₂ embE (x.emb a) = 0 := by
  rw [← x.emb_comp, ← hom_eval₂, _root_.map_eq_zero, ← aeval_def]
  exact x.incl_injective (by simp [← aeval_algHom_apply])

instance : Countable Special := by
  choose a i using exists_generator
  have := AlgebraicClosure.isAlgebraic ℚ
  have : Countable Qbar := Cardinal.mk_le_aleph0_iff.1 (by simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar)
  exact Function.Injective.countable (f := fun x : Special => (x.incl (a x), x.emb (a x))) fun x y e =>
    ((i y).existsUnique_special (y.eval₂_poly _)).unique ⟨_, Prod.ext_iff.1 e⟩ ⟨_, rfl, rfl⟩

theorem exists_inert_mem {V : Set Addr} {u} (h : V ∈ 𝓝 u) : ∃ δ, Inert δ ∧ addr δ ∈ V := by
  obtain ⟨C, c, k⟩ := exists_compact_matL ((continuous_add_const u).tendsto' 0 u (zero_add u) h)
  obtain ⟨m, i⟩ := exists_add_mem c
  obtain ⟨δ, a, b⟩ := k (-u) (-m)
  exact ⟨δ, inert_of_mem (by simpa using i _ b), by simpa using a⟩

theorem Split.exists_inert {K : Type} [CommRing K] [TopologicalSpace K] (s : Split K) {V : Set (M3 K)} (h : IsOpen V) (n : V.Nonempty) :
    ∃ δ, Inert δ ∧ s.mat (addr δ) ∈ V :=
  n.elim fun m i => exists_inert_mem ((h.preimage s.continuous_mat).mem_nhds (x := s.single m) (by simpa [s.mat_single]))

theorem Special.exists_range_ne : ∃ x y : Special, x.emb.fieldRange ≠ y.emb.fieldRange := by
  let s := realSplit (Classical.arbitrary _)
  let : Algebra E ℝ := (s.val.comp (algebraMap E Scal)).toAlgebra
  obtain ⟨δ, i, t⟩ := s.exists_inert (V := {m | m.trace ^ 2 < 2 * m.adjugate.trace}) (isOpen_lt (by fun_prop) (by fun_prop))
    ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 0], by simp [Matrix.trace_fin_three]⟩
  have t : algebraMap E ℝ (divisionReducedTrace δ) ^ 2 < 2 * algebraMap E ℝ (reducedSecondCoeffBase δ) := by
    simpa [trace_adjugate_eq_reducedMiddleCoeff s.mat s.val s.mat_algebraMap, RingHom.algebraMap_toAlgebra (s.val.comp _)] using t
  obtain ⟨x, m⟩ := i.exists_special
  obtain ⟨a, rfl⟩ := x.exists_incl m
  by_contra! h
  have k : ((poly (x.incl a)).map (algebraMap E x.F)).Splits := .of_splits_map x.emb (IsAlgClosed.splits _) fun β r => by
    rw [map_map, emb_comp, mem_roots_map (monic_poly _).ne_zero] at r
    obtain ⟨y, ⟨b, -, e⟩, -⟩ := i.existsUnique_special r
    exact (h y x).le ⟨b, e⟩
  obtain ⟨c, r⟩ : ∃ c : ℝ, aeval c (minpoly E a) = 0 := by
    by_contra! n
    simpa using (irreducible_of_degree_le_three_of_not_isRoot (p := (poly (x.incl a)).map (algebraMap E ℝ)) (by simp)
      (by simpa [x.minpoly_of_notMem i.1] using n)).natDegree_le_two
  have k := k.map ((PowerBasis.ofAdjoinEqTop (.of_finite E a) (x.adjoin_eq_top i.1)).lift c (by simpa using r) : x.F →+* ℝ)
  rw [map_map, AlgHom.comp_algebraMap] at k
  obtain ⟨u, v, w, e⟩ := Multiset.card_eq_three.1 (k.natDegree_eq_card_roots.symm.trans (by simp))
  have k := k.eval_eq_prod_roots_of_monic ((monic_poly _).map _)
  rw [e] at k; simp [poly] at k
  rw [show algebraMap E ℝ (divisionReducedTrace (x.incl a)) = u + v + w by linarith [k 0, k 1, k 2],
    show algebraMap E ℝ (reducedSecondCoeffBase (x.incl a)) = u * v + v * w + w * u by linarith [k 0, k 1, k 2]] at t
  linarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]

instance : Nonempty Special := Special.exists_range_ne.nonempty

end SteinbergRankThree
