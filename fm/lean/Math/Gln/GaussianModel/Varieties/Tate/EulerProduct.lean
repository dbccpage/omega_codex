import Gln.GaussianModel.Foundations.Zeros.Statement
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.SixExponentials

noncomputable section

namespace GaussianVarieties.Tate
open Complex Filter Topology Module ComplexConjugate GaussianFoundations.Statement

structure Euler (f : ℕ → ℂ → ℂ) (N r : ℕ) (L : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : 1 < s.re → HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => (f p s)⁻¹) (L s / (s - 1) ^ r)
  holomorphic (s : ℂ) : 0 < s.re → DifferentiableAt ℂ L s
  riemann (s : ℂ) : 0 < s.re → L s = 0 → s.re = 1 / 2

variable {f f' : ℕ → ℂ → ℂ} {N r r' : ℕ} {L L' : ℂ → ℂ}

theorem Euler.mul (h : Euler f N r L) (k : Euler f' N r' L') : Euler (f * f') N (r + r') (L * L') where
  hasProd s l := by simpa only [Pi.mul_apply, mul_inv, div_mul_div_comm, pow_add] using (h.1 s l).mul (k.1 s l)
  holomorphic s l := (h.2 s l).mul (k.2 s l)
  riemann s l z := (mul_eq_zero.1 z).elim (h.3 s l) (k.3 s l)

theorem Euler.mono (h : Euler f N r L) (a : ∀ p, p.Prime → ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (f p) s ∧ f p s ≠ 0) {M : ℕ} (l : N ≤ M) : ∃ L, Euler f M r L := by
  let S := {p ∈ Finset.Ico N M | p.Prime}
  refine ⟨fun s => (∏ p ∈ S, f p s) * L s, fun s b => ?_, fun s l => .mul (.fun_finsetProd fun p m => (a p (Finset.mem_filter.1 m).2 s l).1) (h.2 s l),
    fun s l z => h.3 s l (eq_zero_of_ne_zero_of_mul_left_eq_zero (Finset.prod_ne_zero_iff.2 fun p m => (a p (Finset.mem_filter.1 m).2 s l).2) z)⟩
  have A := (hasProd_subtype_iff_mulIndicator (f := (f · s)) (s := S)).1 (S.hasProd (f · s))
  have B := (hasProd_subtype_iff_mulIndicator (f := fun p => (f p s)⁻¹) (s := {p | p.Prime ∧ N ≤ p})).1 (h.1 s b)
  rw [mul_div_assoc]
  refine (hasProd_subtype_iff_mulIndicator (f := fun p => (f p s)⁻¹) (s := {p | p.Prime ∧ M ≤ p})).2 ((A.mul B).congr_fun fun p => ?_)
  have := fun h => (a p h s (by linarith)).2
  simp only [Set.mulIndicator_apply, S, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
  grind

theorem exists_exp {χ : ℝ → Circle} (c : Continuous χ) (m : ∀ x y, χ (x + y) = χ x * χ y) : ∃ t : ℝ, ∀ x, χ x = .exp (t * x) := by
  obtain ⟨θ, ⟨z, e⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨χ, c⟩ 0 0 (by simpa [eq_comm] using m 0 0)
  replace e (x) : Circle.exp (θ x) = χ x := congrFun e x
  have (x : ℝ) : (θ <| x + ·) = (θ x + θ ·) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun y => by simp [Circle.exp_add, e, m]) 0 (by simp [z])
  exact ⟨θ 1, fun x => (e x).symm.trans (congrArg _ (by simpa [mul_comm] using map_real_smul (AddMonoidHom.mk' θ fun x => congrFun (this x)) θ.2 x 1))⟩

variable {G V : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

structure Algebraic (U : Representation ℂ (Multiplicative ℝ × G) V) (K : Subgroup G) (g : ℕ → G) : Prop where
  continuous (v) : Continuous (U · v)
  norm (z v) : ‖U z v‖ = ‖v‖
  ker : ∀ k ∈ K, ∀ v, U (1, k) v = v
  algebraic : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ c : ℂ, ∀ v ≠ 0, U (.ofAdd (Real.log p), g p) v = c • v → IsAlgebraic ℚ c

variable {U : Representation ℂ (Multiplicative ℝ × G) V} {K : Subgroup G} {g : ℕ → G}

variable (U) in
def fixed : Submodule ℂ V := Representation.invariants (U.comp (.inr ..))

omit [TopologicalSpace G] [FiniteDimensional ℂ V] in
@[simp] theorem mem_fixed {v} : v ∈ fixed U ↔ ∀ h, U (1, h) v = v := .rfl

variable (U g) in
def factor (p : ℕ) (s : ℂ) : ℂ := (1 - (p : ℂ) ^ (-s) • U (.ofAdd (Real.log p), g p)).det

omit [FiniteDimensional ℂ V] in
theorem Algebraic.inner (a : Algebraic U K g) (z v w) : inner ℂ v (U z w) = inner ℂ (U z⁻¹ v) w := by
  simpa using LinearIsometry.inner_map_map ⟨U z, a.norm z⟩ (U z⁻¹ v) w

variable (H : ∀ n (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ), (∀ k ∈ K, π k = 1) →
  ∃ F, IsLFunction (fun p => π (g p)⁻¹) N (finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')) F)
include H

theorem Algebraic.euler_scalar (a : Algebraic U K g) {t : ℝ} (e : ∀ x h, U (.ofAdd x, h) = (Circle.exp (t * x) : ℂ) • U (1, h)) :
    ∃ L, Euler (factor U g) N (finrank ℂ (fixed U)) L := by
  have six : fixed U = ⊥ ∨ t = 0 := or_iff_not_imp_left.2 fun n => by
    obtain ⟨v, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
    have p := Fin.valEmbedding (n := 3).trans (Nat.frequently_atTop_iff_infinite.1
      ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually a.algebraic)).natEmbedding
    exact GaussianFoundations.Motives.Classic.eq_zero_of_three_primes (Subtype.val_injective.comp p.injective) (fun i => (p i).2.1) fun i =>
      (p i).2.2 (p i).2.1 _ v n (by rw [e, LinearMap.smul_apply, mem_fixed.1 m]; rfl)
  let b := stdOrthonormalBasis ℂ V
  let π : G →ₜ* Matrix _ _ ℂ := ⟨(LinearMap.toMatrixAlgEquiv b.toBasis).toMonoidHom.comp (U.comp (.inr ..)),
    continuous_matrix fun i j => ((continuous_const (y := b i)).inner (𝕜 := ℂ) ((a.continuous (b j)).comp (.prodMk_right 1))).congr fun h => by
      simp [LinearMap.toMatrixAlgEquiv_apply, b.repr_apply_apply]⟩
  have hπ (h) : π h = LinearMap.toMatrix b.toBasis b.toBasis (U (1, h)) := rfl
  obtain ⟨F, h⟩ := H _ π fun k m => by rw [hπ, show U (1, k) = 1 from LinearMap.ext (a.ker k m), LinearMap.toMatrix_one]
  rw [← b.toBasis.equivFun.symm.finrank_map_eq, Submodule.map_equiv_eq_comap_symm, show Submodule.comap _ _ = fixed U by
    ext v; simp [hπ, sub_eq_zero, LinearMap.toMatrix_mulVec_repr, -OrthonormalBasis.coe_toBasis_repr]] at h
  refine ⟨fun s => conj (F (conj (s - t * I))), fun s l => ?_, fun s l => (differentiableAt_conj_conj_iff.2 (h.holomorphic.differentiableAt
    ((isOpen_re_gt 0).mem_nhds (by simpa using l)))).comp s (differentiableAt_id.sub_const (t * I)),
    fun s l z => by simpa using h.riemann _ (by simpa) ((map_eq_zero _).1 z)⟩
  · convert (h.hasProd (conj (s - t * I)) (by simpa)).map conj continuous_conj using 2 with p
    on_goal 2 => exact six.elim (fun h => by simp [Submodule.finrank_eq_zero.2 h]) fun h => by simp [h]
    have p0 : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.2.1.ne_zero
    rw [Function.comp_apply, map_inv₀, starRingEnd_apply, ← Matrix.det_conjTranspose, factor, ← LinearMap.det_toMatrix b.toBasis, e, smul_smul, map_sub,
      map_smul, LinearMap.toMatrix_one, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul]
    congr 4
    · simp only [cpow_def_of_ne_zero p0, ← natCast_log]
      generalize Real.log p.1 = x
      simp [← exp_conj, ← exp_add]; ring_nf
    · ext i j; simp [hπ, LinearMap.toMatrix_apply, b.repr_apply_apply, a.inner (1, g p)]

theorem Algebraic.euler (a : Algebraic U K g) : ∃ L, Euler (factor U g) N (finrank ℂ (fixed U)) L := by
  induction d : finrank ℂ V using Nat.strong_induction_on generalizing V with | _ n ih
  rcases subsingleton_or_nontrivial V with _ | _
  · exact a.euler_scalar H (t := 0) fun _ _ => Subsingleton.elim ..
  choose c h using fun x : ℝ => End.exists_eigenvalue (U (.ofAdd x, 1))
  by_cases! e : ∀ x, End.eigenspace (U (.ofAdd x, 1)) (c x) = ⊤
  · replace e (x v) : U (.ofAdd x, 1) v = c x • v := End.mem_eigenspace_iff.1 ((e x).ge trivial)
    have mul (x y h) : U (.ofAdd (x + y), h) = c x • U (.ofAdd y, h) := LinearMap.ext fun v => by simp [← e, ← End.mul_apply, ← map_mul]
    obtain ⟨v, v1⟩ := exists_norm_eq V zero_le_one
    have k (x) : Inner.inner ℂ v (U (.ofAdd x, 1) v) = c x := by simp [e, v1]
    obtain ⟨t, ht⟩ := exists_exp (χ := fun x => ⟨c x, mem_sphere_zero_iff_norm.2 (by simpa [e, norm_smul, v1] using a.norm (.ofAdd x, 1) v)⟩)
      (((continuous_const.inner ((a.continuous v).comp (continuous_ofAdd.prodMk continuous_const))).congr k).subtype_mk _)
      fun x y => Subtype.ext <| show c _ = c x * c y by rw [← k, mul, LinearMap.smul_apply, inner_smul_right, k]
    exact a.euler_scalar H (t := t) fun x h => by rw [← ht]; simpa using mul x 0 h
  obtain ⟨x, e⟩ := e
  set P := End.eigenspace (U (.ofAdd x, 1)) (c x)
  have p (z) : P ≤ P.comap (U z) := End.mapsTo_genEigenspace_of_comm (.map (Commute.prod (.all ..) (.one_left _)) U) _ _
  have q (z) : Pᗮ ≤ Pᗮ.comap (U z) := fun v m u k => (a.inner ..).trans (m _ (p _ k))
  have sub (P : Submodule ℂ V) (p) (e : P ≠ ⊤) := ih _ (d ▸ Submodule.finrank_lt e) (U := U.subrepresentation P p)
    ⟨fun v => (a.continuous v).subtype_mk _, fun z v => a.norm z v, fun k m v => Subtype.ext (a.ker k m v),
      a.algebraic.mono fun _ h i c v n e => h i c v (by simpa) congr($(e).1)⟩ rfl
  obtain ⟨_, E⟩ := sub P p e
  obtain ⟨_, E'⟩ := sub Pᗮ q (mt P.orthogonal_eq_top_iff.1 (h x))
  let T := P.prodEquivOfIsCompl Pᗮ P.isCompl_orthogonal
  have hT (z v) : U z (T v) = T (U.subrepresentation P p z v.1, U.subrepresentation _ q z v.2) := map_add (U z) ..
  generalize U.subrepresentation P p = U₁, U.subrepresentation _ q = U₂, T = T at *
  have fix (v) : T v ∈ fixed U ↔ v.1 ∈ fixed U₁ ∧ v.2 ∈ fixed U₂ := by simp [hT, Prod.ext_iff, forall_and]
  rw [show factor U g = factor U₁ g * factor U₂ g from funext₂ fun p s => ?_, ← (LinearEquiv.ofBijective
    ((T.toLinearMap ∘ₗ (fixed U₁).subtype.prodMap (fixed U₂).subtype).codRestrict (fixed U) fun v => (fix _).2 ⟨v.1.2, v.2.2⟩) ⟨?_, ?_⟩).finrank_eq, finrank_prod]
  · exact ⟨_, E.mul E'⟩
  · exact fun u v h => (Subtype.val_injective.prodMap Subtype.val_injective) (T.injective congr($(h).1))
  · rintro ⟨v, m⟩
    obtain ⟨v, rfl⟩ := T.surjective v
    exact ⟨(⟨_, ((fix v).1 m).1⟩, ⟨_, ((fix v).1 m).2⟩), rfl⟩
  · simp only [Pi.mul_apply, factor]
    rw [← LinearMap.det_prodMap, ← LinearMap.det_conj _ T.symm]
    exact congrArg _ (LinearMap.ext fun v => by simp [hT, Prod.ext_iff])

theorem Algebraic.eventually_euler (a : Algebraic U K g) : ∀ᶠ M in atTop, ∃ L, Euler (factor U g) M (finrank ℂ (fixed U)) L := by
  obtain ⟨L, h⟩ := a.euler H
  refine (eventually_ge_atTop N).mono fun _ => h.mono fun p i s l => ⟨?_, fun z => ?_⟩
  · unfold factor
    simp only [← LinearMap.det_toMatrix (finBasis ℂ V), map_sub, map_smul, Matrix.det_apply', Matrix.sub_apply, Matrix.smul_apply,
      cpow_def_of_ne_zero (Nat.cast_ne_zero.2 i.ne_zero)]
    fun_prop
  obtain ⟨v, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.det_eq_zero_iff_ker_ne_bot.1 z)
  exact (Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.2 i.one_lt) (neg_neg_of_pos l)).ne <| by
    simpa [norm_smul, a.norm, n, norm_natCast_cpow_of_pos i.pos] using congr(‖$(sub_eq_zero.1 m)‖)

end GaussianVarieties.Tate
