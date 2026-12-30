import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Specialisation

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule Pair MvPowerSeries
open SteinbergRankThree (Entries)
open Fintype (card)
open scoped Pointwise

variable [SteinbergRankThree.Datum] {𝕜 𝕜' : Coef} {ι V 𝒜 α Row Rel : Type} [Fintype ι] [Fintype V] [Fintype α] [Fintype Row] [DecidableEq Row] [CommRing 𝒜] [Algebra 𝕜.int 𝒜]
  {w : ι → ℝ} {D : ℕ} {W : ℝ}

theorem Pair.T_mul_mem {τ : Tub 𝕜 ι} {j f t} (h : τ.T j ∈ τ.E) (m : f ∈ τ.cut w D t) : τ.T j * f ∈ τ.cut w D (w j + t) :=
  mul_mem_of_cut m (fun _ n => smul_mem_cut (mul_mem h n)) fun b l x n => by
    rw [← mul_assoc, ← pow_one (τ.T j), ← mon_single, ← mon_add]
    exact mon_mem_cut (by simp [Finsupp.weight_single]; linarith) n

theorem exists_truncations {S : Set (α → MvPowerSeries ι Cl)} (h : ∀ f ∈ S, ∀ a, f a ∈ integralSeries₃ ι 𝕜) {n : ℕ} (l : card α * n ^ card ι ≤ card Row) :
    ∃ p : Row → α → MvPolynomial ι 𝕜.int, ∀ 𝕜' ≥ 𝕜, ∀ Z : α → Submodule 𝕜'.int (MvPowerSeries ι Cl), (∀ a i, ∀ g ∈ integralSeries₃ ι 𝕜', X i ^ n * g ∈ Z a) →
      span 𝕜'.int (.range fun r a => MvPolynomial.aeval X (p r a)) ⊔ .pi .univ Z = span 𝕜'.int S ⊔ .pi .univ Z := by
  classical
  let B := span 𝕜.int (.range fun p : α × box ι n => (Pi.single p.1 (mon X p.2.1) : α → MvPowerSeries ι Cl))
  let T := span 𝕜.int (.image2 (fun i g => X i ^ n * g) .univ (integralSeries₃ ι 𝕜 : Set (MvPowerSeries ι Cl)))
  obtain ⟨b, c, e⟩ := exists_span_eq (inf_le_left (a := B) (b := span 𝕜.int S ⊔ .pi .univ fun _ => T))
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := b) (β := Row) (by simpa using c.trans (by rw [Fintype.card_prod, Fintype.card_coe]; simpa [box] using l))
  have (f : b) : ∃ p : α → MvPolynomial ι 𝕜.int, (fun a => MvPolynomial.aeval X (p a)) = f.1 :=
    (span_le (p := ((MvPolynomial.aeval (R := 𝕜.int) (X : ι → MvPowerSeries ι Cl)).toLinearMap.compLeft α).range)).2 (Set.range_subset_iff.2 fun p =>
      ⟨Pi.single p.1 (.monomial p.2 1), funext fun a => by by_cases e : a = p.1 <;> simp [e, MvPolynomial.aeval_monomial, mon]⟩) (e.le (subset_span f.2)).1
  choose p E using this
  refine ⟨Function.extend j p 0, fun 𝕜' l Z z => ?_⟩
  have t : (Submodule.pi .univ fun _ => T) ≤ res l (.pi .univ Z) := fun f m a k =>
    (span_le (p := res l (Z a))).2 (Set.image2_subset_iff.2 fun i _ g m => z a i g (integers_mono₅ l m)) (m a k)
  refine le_antisymm (sup_le (span_le.2 (Set.range_subset_iff.2 fun r => ?_)) le_sup_right) (sup_le (span_le.2 fun f m => ?_) le_sup_right)
  · by_cases k : ∃ f, j f = r
    · obtain ⟨f, rfl⟩ := k
      obtain ⟨x, a, y, b, k⟩ := mem_sup.1 (e.le (subset_span f.2)).2
      exact mem_sup.2 ⟨x, span_le_res l _ a, y, t b, by rw [j.injective.extend_apply, E, k]⟩
    · simp only [Function.extend_apply' _ _ _ k, Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
  have : f ∈ B ⊔ .pi .univ fun _ => T := Finset.univ_sum_single f ▸ sum_mem fun a _ =>
    integralSeries_le_of_monomials (N := (B ⊔ .pi .univ fun _ => T).comap (.single 𝕜.int (fun _ => MvPowerSeries ι Cl) a)) (M := n) (fun d m => mem_sup_left (subset_span ⟨(a, ⟨d, m⟩), rfl⟩))
      (fun i g m => mem_sup_right (le_comap_single_pi (fun _ => T) (subset_span ⟨i, trivial, g, m, rfl⟩))) (h f m a)
  obtain ⟨x, a, y, b, k⟩ := mem_sup.1 this
  refine mem_sup.2 ⟨x, span_mono ?_ (span_le_res l _ (e.ge ⟨a, mem_sup.2 ⟨f, subset_span m, -y, neg_mem b, by simp [← k]⟩⟩)), y, t b, k⟩
  exact fun f m => ⟨j ⟨f, m⟩, by simp only [j.injective.extend_apply, E]⟩

namespace Pencil.Family

variable {L : Pencil 𝕜 ι V} {ζ : V → 𝒜} {z : V → Cl} (F : L.Family ζ) [Algebra 𝒜 𝕜'.int] {tay : 𝒜 →+* MvPowerSeries V Cl}

variable (𝕜' z tay) in
structure IsTaylor (Φ : F.E →+* MvPowerSeries V (MvPowerSeries ι Cl)) : Prop where
  value : F.IsValue 𝕜' z (constantCoeff.comp Φ)
  zero (a : 𝒜) : constantCoeff (tay a) = algebraMap 𝒜 𝕜'.int a
  int (a : 𝒜) (d) : coeff d (tay a) ∈ 𝕜'.int
  const (a : 𝒜) : Φ (algebraMap _ _ a) = MvPowerSeries.map MvPowerSeries.C (tay a)
  scalar (c : 𝕜.int) : tay (algebraMap _ _ c) = .C c.1
  u (j : L.κ) : Φ (F.u j) = .C (L.u j)
  T (b : ι) : ∃ y : V → (L.tube z 𝕜').E, Φ (F.T b) = .C (L.T z b) + ∑ v, monomial (.single v 1) (y v).1

theorem exists_isTaylor (l : 𝕜 ≤ 𝕜') (zero : ∀ a, constantCoeff (tay a) = algebraMap 𝒜 𝕜'.int a) (int : ∀ a d, coeff d (tay a) ∈ 𝕜'.int)
    (s : ∀ c : 𝕜.int, tay (algebraMap _ _ c) = .C c.1) {n : ℕ} (e : ∀ v, tay (ζ v) = .C (z v) + (ℓ : MvPowerSeries V Cl) ^ (L.C + n) * X v) : ∃ Φ, F.IsTaylor 𝕜' z tay Φ := by
  let c := MvPowerSeries.C (σ := V) (R := MvPowerSeries ι Cl)
  have := (constantCoeff (σ := V) (R := MvPowerSeries ι Cl)).charZero
  obtain ⟨Φ, a, u, T⟩ := F.lift (χ := (MvPowerSeries.map MvPowerSeries.C).comp tay) (u' := c ∘ L.u) (T' := fun b => c (L.T z b) + ∑ v, c (ℓ ^ n * L.u (L.y b (some v))) * X v)
    ⟨mul_right_injective₀ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero), fun q h => by
      rw [← map_zero c, ← h, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]; congr 1; ext1; simp [s, c, MvPowerSeries.algebraMap_apply]; rfl, fun b => by
      have := congrArg c (smul_inv_smul₀ (pow_ne_zero L.C ell_ne) (L.u (L.y b none) + ∑ v, z v • L.u (L.y b v)))
      rw [← Pencil.T] at this; simp only [smul_eq_C_mul, map_mul, map_pow, map_natCast, map_add, map_sum] at this
      rw [mul_add, this, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]; congr! 2; simp [e, c]; ring⟩
  refine ⟨Φ, ⟨l, fun v => by simpa [e] using (int (ζ v) 0).1, fun x => by simp [a, zero, MvPowerSeries.algebraMap_apply]; rfl, by simp [u, c], by simp [T, c]⟩, zero, int, a, s, u,
    fun b => ⟨fun v => ⟨ℓ ^ n * L.u (L.y b v), mul_mem (pow_mem (natCast_mem ..) _) (Algebra.mem_sup_right (subset_ring (Set.mem_range_self _)))⟩, ?_⟩⟩
  simp only [T, c, X, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]

def rowMap (𝕜' : Coef) (φ : F.E →+* MvPowerSeries ι Cl) (f : Row → α → F.E) : (Row → Cl) →ₗ[𝕜'.int] α → MvPowerSeries ι Cl :=
  (Fintype.linearCombination Cl fun r a => φ (f r a)).restrictScalars _

variable {F} {φ : F.E →+* MvPowerSeries ι Cl} {f : Row → α → F.E} {rel : Rel → Row → Row → 𝒜} {t : α → ℝ}

theorem rowMap_apply (x a) : F.rowMap 𝕜' φ f x a = ∑ r, x r • φ (f r a) := Finset.sum_apply ..

theorem mem_cube_one {x : Row → Cl} : x ∈ 𝕜.cube Row 1 ↔ ∀ r, x r ∈ 𝕜.int := by simp only [mem_cube, mem_int', norm_one]

theorem IsValue.rowMap (h : F.IsValue 𝕜' z φ) (x : Row → 𝒜) (a) : F.rowMap 𝕜' φ f (fun r => algebraMap 𝒜 𝕜'.int (x r)) a = φ (∑ r, x r • f r a) := by
  simp only [rowMap_apply, map_sum, h.map_smul, int_smul]

theorem IsValue.rowMap_mem (h : F.IsValue 𝕜' z φ) {x} (m : x ∈ 𝕜'.cube Row 1) (a) : F.rowMap 𝕜' φ f x a ∈ (L.tube z 𝕜').E := by
  rw [rowMap_apply]; exact sum_mem fun r _ => Subalgebra.smul_mem _ (h.mem_ring _) (⟨_, mem_cube_one.1 m r⟩ : 𝕜'.int)

theorem IsValue.rowMap_onto (h : F.IsValue 𝕜' z φ) (R : Rows (fun a => jetIdeal F.T w D (t a)) f rel) :
    (Submodule.pi .univ fun _ => (L.tube z 𝕜').E.toSubmodule) ≤ (𝕜'.cube Row 1).map (F.rowMap 𝕜' φ f) ⊔ .pi .univ fun a => (L.tube z 𝕜').cut w D (t a) := by
  classical
  refine (Submodule.pi_mono fun a _ => h.onto w D (t a)).trans ((pi_sup ..).trans_le (sup_le ?_ le_sup_right))
  conv_lhs => rw [← iSup_map_single]
  refine iSup_le fun a => (map_span_le ..).2 (Set.forall_mem_range.2 fun g => ?_)
  obtain ⟨x, m⟩ := R.onto (Pi.single a g)
  refine mem_sup.2 ⟨_, ⟨_, mem_cube_one.2 fun r => (algebraMap 𝒜 𝕜'.int (x r)).2, rfl⟩, _, fun b _ => ?_, add_sub_cancel ..⟩
  convert neg_mem (h.mem_cut (m b))
  rw [Pi.sub_apply, h.rowMap, map_sub, neg_sub, Pi.apply_single (fun _ => φ) fun _ => map_zero φ]; rfl

theorem IsValue.exists_ker (h : F.IsValue 𝕜' z φ) : ∃ c : ℕ, ∀ {w D} {t : α → ℝ} {Row : Type} [Fintype Row] {f} {rel : Rel → Row → Row → 𝒜},
    Rows (fun a => jetIdeal F.T w D (t a)) f rel → ∀ Z : Submodule 𝕜'.int (Row → Cl), (∀ j k, (fun r => (algebraMap 𝒜 𝕜'.int (rel j k r)).1) ∈ Z) →
      ∀ x ∈ 𝕜'.cube Row 1, (∀ a, F.rowMap 𝕜' φ f x a ∈ (L.tube z 𝕜').cut w D (t a)) → (ℓ : 𝕜'.int) ^ c • x ∈ Z := by
  classical
  obtain ⟨c, H⟩ := h.exists_kills
  refine ⟨c, fun {w D t Row _ f rel} R Z k x m e => ?_⟩
  obtain ⟨W, _, _, q, z⟩ : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module 𝕜'.int W) (q : (Row → Cl) →ₗ[𝕜'.int] W), q.ker = Z := ⟨_, _, _, Z.mkQ, Z.ker_mkQ⟩
  let := Module.compHom W (algebraMap 𝒜 𝕜'.int)
  have tower := IsScalarTower.of_compHom 𝒜 𝕜'.int W
  have s (x : Row → 𝕜'.int) : ∑ r, x r • q (Pi.single r 1) = q fun r => x r := by
    simp only [← _root_.map_smul, ← map_sum]; congr 1; ext; simp [Pi.single_apply, Subring.smul_def]
  obtain ⟨Λ, a, b⟩ := R.exists_lift (fun r => q (Pi.single r 1)) fun j c => (s _).trans (z.ge (k j c))
  have := Finset.sum_eq_zero (s := .univ) fun a _ => @H w D (t a) W _ _ _ tower (Λ ∘ₗ .single 𝒜 (fun _ => F.E) a) (fun g m => b _ fun c => by by_cases e : c = a <;> simp [e, m]) Row _
    (fun r => ⟨_, mem_cube_one.1 m r⟩) (f · a) (by simpa only [rowMap_apply, int_smul] using e a)
  rw [← Finset.smul_sum, Finset.sum_comm] at this
  simp only [← Finset.smul_sum, LinearMap.comp_apply, ← map_sum, LinearMap.coe_single, Finset.univ_sum_single, a, s] at this
  exact z.le ((_root_.map_smul ..).trans this)

namespace IsTaylor

variable {Φ : F.E →+* MvPowerSeries V (MvPowerSeries ι Cl)} (h : F.IsTaylor 𝕜' z tay Φ)

include h

theorem mem (g d) : coeff d (Φ g) ∈ (L.tube z 𝕜').E := by
  classical
  let S := (MvPowerSeries.map (σ := V) (L.tube z 𝕜').E.val.toRingHom).range
  have c {x} (m : x ∈ (L.tube z 𝕜').E) : .C x ∈ S := ⟨.C ⟨x, m⟩, map_C ..⟩
  obtain ⟨G, e⟩ := F.mem (S := S.comap Φ) (fun a => ⟨fun d => algebraMap 𝕜'.int _ ⟨_, h.int a d⟩, MvPowerSeries.ext fun d => by rw [h.const]; exact MvPowerSeries.algebraMap_apply (σ := ι) (A := Cl) (r := (⟨_, h.int a d⟩ : 𝕜'.int))⟩)
    (fun j => Subring.mem_comap.2 <| Set.mem_of_eq_of_mem (h.u j) (c (Algebra.mem_sup_right (subset_ring (Set.mem_range_self j)))))
    (fun b => (h.T b).elim fun y e => Subring.mem_comap.2 <| Set.mem_of_eq_of_mem e (S.add_mem (c (mem_join b)) (sum_mem fun v _ => ⟨monomial _ (y v), map_monomial ..⟩))) g
  exact e ▸ (coeff d G).2

theorem mem_cut {g t} (p : 0 ≤ W) (l : ∀ i, w i ≤ W) (m : g ∈ jetIdeal F.T w D t) (d) : coeff d (Φ g) ∈ (L.tube z 𝕜').cut w D (t - W * d.degree) := by
  classical
  induction m using span_induction generalizing d with
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem (a d) (b d)
  | smul g _ _ a =>
    rw [smul_eq_mul, map_mul, coeff_mul]
    exact sum_mem fun q m => mul_mem_cut (h.mem g q.1) (cut_anti (by gcongr; simp [← show q.1 + q.2 = d by simpa using m]) (a q.2))
  | mem g m =>
    obtain rfl | ⟨a, k, rfl⟩ := m
    · convert smul_mem_cut (h.mem 1 d) using 1
      simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_one]
    refine cut_anti (sub_le_sub_right k _) ?_; clear k
    induction a using induction_single generalizing d with
    | zero => exact le_cut (by simpa using mul_nonneg p d.degree.cast_nonneg) (h.mem _ _)
    | succ i a k =>
      obtain ⟨y, e⟩ := h.T i
      simp only [mon_add, mon_single, pow_one, map_mul, e, add_mul, Finset.sum_mul, map_add, map_sum, coeff_C_mul, coeff_monomial_mul, Finsupp.weight_single, one_smul]
      refine add_mem (cut_anti (add_sub_assoc ..).le (T_mul_mem (mem_join i) (k d))) (sum_mem fun v _ => ite_mem.2 ⟨fun m => ?_, fun _ => zero_mem _⟩)
      obtain ⟨d, rfl⟩ := exists_add_of_le m
      exact mul_mem_cut (y v).2 (cut_anti (by simp; linarith [l i]) (k _))

theorem aeval (p : MvPolynomial ι 𝕜.int) : Φ (p.aeval (F.u ∘ L.x)) = .C (p.aeval X) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply _ 𝒜, h.const, h.scalar, map_C, MvPowerSeries.algebraMap_apply]; rfl
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X _ i a => simp [a, h.u, L.u_x]

theorem exists_trivial (R : Rows (fun a => jetIdeal F.T w D (t a)) f rel) (p : 0 ≤ W) (l : ∀ i, w i ≤ W) :
    ∃ U : Matrix Row Row (MvPowerSeries V Cl), U.map (·.coeff 0) = 1 ∧ (∀ d, Entries 𝕜'.int (U.map (·.coeff d))) ∧
      ∀ (x : Row → 𝒜) (q : α → MvPolynomial ι 𝕜.int), (∀ a, ∑ r, x r • f r a - (q a).aeval (F.u ∘ L.x) ∈ jetIdeal F.T w D (t a)) → ∀ d ≠ 0,
        (fun r => coeff d (∑ c, U r c * tay (x c))) ∈
          𝕜'.cube Row 1 ⊓ (Submodule.pi .univ fun a => (L.tube z 𝕜').cut w D (t a - W * d.degree)).comap (F.rowMap 𝕜' (constantCoeff.comp Φ) f) := by
  classical
  have (d : V →₀ ℕ) (c : Row) : ∃ y ∈ 𝕜'.cube Row 1, (d = 0 → y = Matrix.col 1 c) ∧
      ∀ a, F.rowMap 𝕜' (constantCoeff.comp Φ) f y a - coeff d (Φ (f c a)) ∈ (L.tube z 𝕜').cut w D (t a) := by
    obtain rfl | n := eq_or_ne d 0
    · exact ⟨_, columns_one.le (col_mem 1 c), fun _ => rfl, fun a => by simp [rowMap_apply, Matrix.one_apply]⟩
    obtain ⟨_, ⟨y, m, rfl⟩, g, k, e⟩ := mem_sup.1 (h.value.rowMap_onto R (x := fun a => coeff d (Φ (f c a))) fun a _ => h.mem _ _)
    exact ⟨y, m, n.elim, fun a => by simpa [← congrFun e a] using k a trivial⟩
  choose y int zero near using this
  let U : Matrix Row Row (MvPowerSeries V Cl) := .of fun r c d => y d c r
  refine ⟨U, Matrix.ext fun r c => congrFun (zero 0 c rfl) r, fun d r c => mem_cube_one.1 (int d c) r, fun x q m d n => ?_⟩
  have e : (fun r => coeff d (∑ c, U r c * tay (x c))) = ∑ c, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, (⟨_, h.int (x c) p.1⟩ : 𝕜'.int) • y p.2 c := by
    ext r; simp only [map_sum, mul_comm (U r _), coeff_mul, Finset.sum_apply]; rfl
  refine e ▸ ⟨sum_mem fun c _ => sum_mem fun p _ => smul_mem _ _ (int p.2 c), fun a _ => ?_⟩
  have := sum_mem fun c (_ : c ∈ Finset.univ) => sum_mem fun p (_ : p ∈ Finset.HasAntidiagonal.antidiagonal d) => smul_mem _ (⟨_, h.int (x c) p.1⟩ : 𝕜'.int) (near p.2 c a)
  refine Set.mem_of_eq_of_mem ?_ (Submodule.add_mem _ (cut_anti (sub_le_self _ (by positivity)) this) (h.mem_cut p l (m a) d))
  simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_sub, Finset.sum_sub_distrib, map_sub, h.aeval, coeff_C, n, ite_false, sub_zero,
    Algebra.smul_def (x _), map_mul, h.const, coeff_mul, coeff_map]
  simp only [int_smul, smul_eq_C_mul, sub_add_cancel]

end IsTaylor

end Pencil.Family

end SteinbergForms.Deform.Tube
