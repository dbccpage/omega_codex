import Gln.GaussianModel.SteinbergForms.TrueCovers.Rank
import Gln.GaussianModel.SteinbergForms.TrueCovers.Defs
import Gln.GaussianModel.SteinbergForms.TrueCovers.Spin.LocalPoles
import Gln.GaussianModel.SteinbergForms.Automorphic.Average
import Gln.GaussianModel.Foundations.Laurent.Poisson.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Clifford
import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.Representations

noncomputable section
namespace SteinbergForms.Actual
open Filter Topology Finset Module MeasureTheory ComplexConjugate SteinbergRankThree.Analysis.Image
open QuaternionForms (S3 spinChar)
open GaussianFoundations.Laurent (Irrep)
open Automorphic (IsChar)
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {φ ψ : G → ℂ} {m d : ℕ}

theorem isCoefficient_of {ι : Type} [Fintype ι] (c : Continuous φ) (a b : ι → G → ℂ) (e : ∀ g h, φ (g * h) = ∑ i, a i g * b i h) : IsCoefficient φ :=
  ⟨c, _, _, _, fun g h => (e g h).trans ((Fintype.equivFin ι).symm.sum_comp _).symm⟩

variable (G) in
def coefficients : Subalgebra ℂ (G → ℂ) where
  carrier := {φ | IsCoefficient φ}
  algebraMap_mem' c := isCoefficient_of (ι := Unit) continuous_const (fun _ _ => c) 1 (by simp)
  add_mem' := fun ⟨c, _, a, b, e⟩ ⟨k, _, x, y, f⟩ => isCoefficient_of (c.add k) (Sum.elim a x) (Sum.elim b y) (by simp [e, f])
  mul_mem' := fun ⟨c, _, a, b, e⟩ ⟨k, _, x, y, f⟩ => isCoefficient_of (c.mul k) (fun i : _ × _ => a i.1 * x i.2) (fun i => b i.1 * y i.2) fun g h => by
    simp only [Pi.mul_apply, e, f, sum_mul_sum, Fintype.sum_prod_type, mul_mul_mul_comm]

theorem coefficient_of_charSpan (h : φ ∈ charSpan G) : IsCoefficient φ ∧ ∀ g k, φ (g * k) = φ (k * g) := by
  refine ⟨(Submodule.span_le (p := (coefficients G).toSubmodule)).2 (fun f m => ?_) h, fun g k =>
    Submodule.span_induction (fun _ ⟨_, c⟩ => IsChar.comm c g k) rfl (by simp +contextual) (by simp +contextual) h⟩
  obtain ⟨_, k : IsChar _ f⟩ := m
  have ⟨ρ, _, _, e⟩ := k
  exact isCoefficient_of k.continuous (fun (i : _ × _) g => ρ g i.1 i.2) (fun i g => ρ g i.2 i.1) (by simp [← e, Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply])

theorem coefficient_mul [ContinuousMul G] (x y : G) : IsCoefficient φ → IsCoefficient fun g => φ (x * g * y) := fun ⟨c, d, a, b, e⟩ =>
  ⟨by fun_prop, d, fun i g => a i (x * g), fun i g => b i (g * y), by simp [← e, mul_assoc]⟩

theorem finite_translates : IsCoefficient φ → FiniteDimensional ℂ (translates φ) := fun ⟨_, _, a, b, e⟩ =>
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  Submodule.finiteDimensional_of_le (S₂ := .span ℂ (.range b)) <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun g =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨(a · g), by ext; simp [e]⟩

omit [TopologicalSpace G] in
theorem rank_le {V : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) [FiniteDimensional ℂ W] (l : V →ₗ[ℂ] G → ℂ) (h : ∀ g, ∃ v ∈ W, ∀ k, l v k = φ (g * k)) :
    rank φ ≤ finrank ℂ W :=
  (Submodule.finrank_mono (t := W.map l) (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => (h g).imp fun _ => .imp_right funext))).trans (W.finrank_map_le l)

theorem exists_pieces (h : φ ∈ charSpan G) : ∃ (ι : Type) (_ : Fintype ι) (ρ : ι → Irrep G) (c : ι → ℂ),
    (∀ g, φ g = ∑ i, c i * ((ρ i).hom g).trace) ∧ ∑ i, (ρ i).dim ^ 2 = rank φ := by
  classical
  replace h : φ ∈ Submodule.span ℂ (.range fun (ρ : Irrep G) g => (ρ.hom g).trace) := Submodule.span_le.2 (fun f (m : ∃ d, IsChar d f) => m.elim fun _ k =>
    Automorphic.Curve.char_induction (P := fun _ f => f ∈ Submodule.span ℂ (.range fun (ρ : Irrep G) g => (ρ.hom g).trace)) k (zero_mem _) (fun _ _ => add_mem) fun ρ c u s =>
      Submodule.subset_span ⟨⟨_, ρ, c, (u · |>.symm), Nat.succ_pos _, s⟩, rfl⟩) h
  obtain ⟨c, sub, sum⟩ := Submodule.mem_span_set.1 h
  choose ρ e using fun i : c.support => sub i.2
  have val (g) : φ g = ∑ i : c.support, c i * ((ρ i).hom g).trace := by
    rw [← sum, Finsupp.sum, ← sum_coe_sort, Finset.sum_apply]; exact sum_congr rfl fun i _ => congr(c i * $(e i) g).symm
  have top := GaussianFoundations.SlidingFunctions.Packets.span_pi (ρ := fun i => (ρ i).hom.comp (⊤ : Subgroup G).subtype)
    (fun i => GaussianFoundations.SlidingFunctions.SatoTate.irreducible_of_unitary (ρ i).dim_pos (fun g => ⟨g⁻¹, (ρ i).star_eq g⟩) fun M k => (ρ i).schur M (k ⟨·, trivial⟩))
    fun i j k => Subtype.ext <| by rw [← e, ← e]; ext g; simpa [GaussianFoundations.SlidingFunctions.Systems.char] using congrFun k g
  let B : (∀ i, Matrix (Fin (ρ i).dim) (Fin (ρ i).dim) ℂ) →ₗ[ℂ] _ →ₗ[ℂ] ℂ := (LinearMap.mul ℂ _).compr₂ (∑ i : c.support, c i • Matrix.traceLinearMap _ ℂ ℂ ∘ₗ .proj i)
  have b (x y) : B x y = ∑ i : c.support, c i * (x i * y i).trace := by simp [B]
  let T := LinearMap.pi fun g => B.flip fun i => (ρ i).hom g
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x z => funext fun i => Matrix.ext_iff_trace_mul_right.2 fun y => by
    have := DFunLike.congr_fun (LinearMap.ext_on_range (f := B x) (g := 0) top fun g => congrFun z g) (Pi.single i y)
    rw [b, Fintype.sum_eq_single i (by simp +contextual [-Subtype.forall])] at this
    simpa [Finsupp.mem_support_iff.1 i.2] using this
  refine ⟨_, _, ρ, _, val, .trans (by simp [finrank_pi_fintype, finrank_matrix, sq]) ((LinearMap.finrank_range_of_inj inj).symm.trans ?_)⟩
  rw [← Submodule.map_top, ← top, Submodule.map_span, ← Set.range_comp, show Set.range _ = .range fun g h => φ (g * h) from ?_]; rfl
  ext; simp [funext_iff, T, b, val]

open Polynomial in
theorem mem_low {f : S3 → ℂ} : f ∈ low m ↔ ∃ P : ℂ[X], P.degree < m ∧ ∀ q : S3, P.eval ↑q.1.re = f q := by
  let U : Sequence ℂ := ⟨(Chebyshev.U ℂ ·), Chebyshev.degree_U_natCast ℂ⟩
  have : low m = (degreeLT ℂ m).map (.pi fun q : S3 => leval ↑q.1.re) := by
    rw [← U.span_degreeLT fun i _ => (leadingCoeff_ne_zero.2 (U.ne_zero i)).isUnit, Submodule.map_span, Set.image_image, low]
    congr 2; ext; simp [spinChar, U]
  simp [this, mem_degreeLT, funext_iff]

theorem low_of_rank {f : S3 → ℂ} (h : IsCoefficient f) (k : ∀ p q, f (p * q) = f (q * p)) (l : rank f < (m + 1) ^ 2) : f ∈ low m := by
  have := finite_translates h
  obtain ⟨_, _, ρ, c, e, sum⟩ := exists_pieces (φ := f) <| by
    let μ : Measure S3 := .haarMeasure ⊤
    have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
    obtain ⟨d, e, mem, sum⟩ := Analysis.exists_entries μ (translates f)
    have : (⟨f, h.continuous⟩ : C(S3, ℂ)) = ∑ i, (∫ y, f y * conj (e i y) ∂μ) • e i :=
      ContinuousMap.ext fun x => (sum ⟨f, h.continuous⟩ (fun g => Submodule.subset_span ⟨g, rfl⟩) x).trans (by simp)
    simpa [k (_⁻¹ * _)] using average_mem μ (this.symm ▸ sum_mem fun i _ => SMulMemClass.smul_mem _ (mem i) :
      (⟨f, h.continuous⟩ : C(S3, ℂ)) ∈ StarAlgebra.adjoin ℂ (entries S3 : Set C(S3, ℂ)))
  rw [show f = ∑ i, c i • fun g => ((ρ i).hom g).trace from funext fun g => by simp [e]]
  refine Submodule.sum_smul_mem _ _ fun i j => Submodule.subset_span ⟨(ρ i).dim - 1, ?_, funext fun g => ?_⟩
  · have := lt_of_pow_lt_pow_left' 2 ((single_le_sum (f := fun i => (ρ i).dim ^ 2) (by simp) j).trans_lt (sum.trans_lt l))
    have := (ρ i).dim_pos
    grind
  · rw [GaussianFoundations.Laurent.Poisson.trace_eq]; simp only [spinChar, Nat.cast_pred (ρ i).dim_pos]; rfl

open Polynomial in
theorem low_of_norm {f g : S3 → ℂ} (h : f ∈ low m) (k : g ∈ low d) (e : ∀ q, ‖f q‖ = ‖g q‖) : g ∈ low m := by
  obtain ⟨P, l, p⟩ := mem_low.1 h
  obtain ⟨Q, -, q⟩ := mem_low.1 k
  have := congrArg degree <| eq_of_infinite_eval_eq (P * P.map conj) (Q * Q.map conj) <|
    ((Set.Icc_infinite (show (-1 : ℝ) < 1 by simp)).image Complex.ofReal_injective.injOn).mono <| Set.image_subset_iff.2 fun t i => by
      have (R : ℂ[X]) : (R.map conj).eval ↑t = conj (R.eval ↑t) := by rw [← eval_map_apply, Complex.conj_ofReal]
      have re : (QuaternionForms.Spin.ofCircle (.exp t.arccos)).1.re = t := by simp [Real.cos_arccos i.1 i.2]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval_mul, this, Complex.mul_conj']
      rw [← re, p, q, e]
  refine mem_low.2 ⟨Q, lt_of_le_of_lt ?_ l, q⟩
  simp only [degree_mul, degree_map] at this
  generalize P.degree = a, Q.degree = b at this
  induction a <;> induction b <;> simp [← WithBot.coe_add, -Nat.cast_add] at this ⊢; omega

variable [ContinuousMul G]

theorem low_coset (h : IsCoefficient φ) (k : ∀ g x, φ (g * x) = φ (x * g)) {j : S3 →ₜ* G} {g} (c : ∀ q, Commute g (j q))
    (l : rank (fun q => φ (g * j q)) < (m + 1) ^ 2) : (fun q => φ (g * j q)) ∈ low m :=
  low_of_rank (by simpa only [mul_one] using! (coefficient_mul g 1 h).comp j) (fun p q => by rw [map_mul, map_mul, ← mul_assoc, k, (c q).left_comm]) l

theorem short_of_rank (h : IsCoefficient φ) (k : ∀ g x, φ (g * x) = φ (x * g)) {S : Subgroup G} (o : IsOpen (S : Set G))
    (l : finrank ℂ (Submodule.span ℂ (.range fun g (x : S) => φ (g * x))) < (m + 1) ^ 2) : Short m φ := fun j g c => by
  have := finite_translates h
  have : FiniteDimensional ℂ (Submodule.span ℂ (.range fun g (x : S) => φ (g * x))) := Submodule.finiteDimensional_of_le (S₂ := (translates φ).map (.funLeft ℂ ℂ (↑)))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ⟨_, Submodule.subset_span ⟨g, rfl⟩, rfl⟩))
  have mem (q) : j q ∈ S := (IsClopen.eq_univ (.preimage ⟨S.isClosed_of_isOpen o, o⟩ j.2) ⟨1, by simp⟩).ge trivial
  exact low_coset h k c <| l.trans_le' <| rank_le _ (.funLeft ℂ ℂ fun q => (⟨_, mem q⟩ : S)) fun q => ⟨_, Submodule.subset_span ⟨g * j q, rfl⟩, fun _ => by simp [mul_assoc]⟩

theorem Short.of_norm (s : Short m φ) (h : ψ ∈ charSpan G) (e : ∀ g, ‖φ g‖ = ‖ψ g‖) : Short m ψ := fun j g c =>
  low_of_norm (s j g c) (low_coset (coefficient_of_charSpan h).1 (coefficient_of_charSpan h).2 c (Nat.le_self_pow two_ne_zero _)) fun _ => e _

theorem exists_span (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (h : IsChar d fun g => (ρ g).trace) (s : ¬Short m fun g => (ρ g).trace) :
    ∃ j : S3 →ₜ* G, (m + 1) ^ 2 ≤ finrank ℂ (Submodule.span ℂ (.range (ρ ∘ j))) := by
  contrapose! s
  have ⟨a, b⟩ := coefficient_of_charSpan (Submodule.subset_span ⟨d, h⟩)
  exact fun j g c => low_coset a b c <| (s j).trans_le' <| rank_le _ (.pi fun q => Matrix.traceLinearMap _ ℂ ℂ ∘ₗ .mulLeftRight ℂ (ρ g, ρ (j q))) fun q =>
    ⟨_, Submodule.subset_span ⟨q, rfl⟩, fun _ => by simp [mul_assoc]⟩

theorem isStrong (ρ : G →ₜ* Matrix.unitaryGroup (Fin (m + 1)) ℂ) (s : ¬Short m fun g => (ρ g).1.trace) : IsStrong ρ := fun k pos M c => by
  obtain ⟨j, l⟩ := exists_span ((Submonoid.subtype _).comp ρ.1) ⟨(Submonoid.subtype _).comp ρ.1, continuous_subtype_val.comp ρ.2, (ρ · |>.2), fun _ => rfl⟩ s
  have all (A) : Commute M A := by
    refine Commute.span_right (R := ℂ) (Set.forall_mem_range.2 fun q => ?_) A
      ((Submodule.eq_of_le_of_finrank_le le_top (l.trans' (by simp [finrank_matrix, sq]))).ge trivial)
    obtain ⟨g, e⟩ := GaussianFoundations.Lie.S3.conj_of_re (show (QuaternionForms.Spin.ofCircle (.exp (k • (q.1.re.arccos / k)))).1.re = q.1.re by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]; simp [Real.cos_arccos (neg_le.1 (GaussianFoundations.Lie.S3.re_le (-q))) (GaussianFoundations.Lie.S3.re_le q)])
    rw [← e, Circle.exp_nsmul, map_pow, ← conj_pow, Function.comp_apply, map_pow j]; exact c _
  obtain ⟨z, rfl⟩ := Matrix.mem_range_scalar_of_commute_single fun _ _ _ => (all _).symm
  exact ⟨z, (Matrix.smul_one_eq_diagonal z).symm⟩

theorem exists_char (h : φ ∈ charSpan G) (s : ¬Short m φ) (l : rank φ ≤ (m + 1) ^ 2) : ∃ (c : ℂ) (ψ : _), IsChar (m + 1) ψ ∧ φ = c • ψ := by
  obtain ⟨_, _, ρ, c, e, sum⟩ := exists_pieces h
  have char (i) : IsChar (ρ i).dim fun g => ((ρ i).hom g).trace :=
    ⟨_, (ρ i).continuous, fun g => by simp [Matrix.mem_unitaryGroup_iff, (ρ i).star_eq, ← map_mul], fun _ => rfl⟩
  obtain ⟨i, s⟩ : ∃ i, ¬Short m fun g => ((ρ i).hom g).trace := not_forall.1 fun k => s fun j g x => by
    convert Submodule.sum_smul_mem _ (t := univ) c fun i _ => k i j g x; simp [e]
  obtain ⟨j, big⟩ := exists_span _ (char i) s
  replace big : (m + 1) ^ 2 ≤ (ρ i).dim ^ 2 := big.trans ((Submodule.finrank_le _).trans (by simp [finrank_matrix, sq]))
  have one (k) (n : k ≠ i) : False := ((single_lt_sum (f := fun i => (ρ i).dim ^ 2) n (mem_univ _) (mem_univ _) (pow_pos (ρ k).dim_pos 2) (by simp)).trans_eq sum).not_ge (l.trans big)
  rw [Fintype.sum_eq_single i fun k n => (one k n).elim] at sum
  exact ⟨c i, _, (char i).of_eq (Nat.pow_left_injective two_ne_zero (big.antisymm' (sum.trans_le l))) fun _ => rfl,
    funext fun g => (e g).trans (Fintype.sum_eq_single i fun k n => (one k n).elim)⟩

end SteinbergForms.Actual
