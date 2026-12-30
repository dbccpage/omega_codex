import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Gln.GaussianModel.Ramanujan.FormalSchemes.Defs

namespace RamanujanBound.Formal
open Polynomial Finset
variable {k Z ι : Type} [Field k]

namespace Cone

theorem onCone_pow (m n : ℕ) (a : Z → k) : onCone m a ^ n = onCone (m * n) (a ^ n) := funext fun _ => monomial_pow ..

noncomputable def part (n : ℕ) : (Z → k[X]) →ₗ[k] Z → k[X] := (monomial n ∘ₗ lcoeff k n).compLeft Z

theorem part_apply (n : ℕ) (f : Z → k[X]) (z : Z) : part n f z = monomial n ((f z).coeff n) := rfl

theorem part_onCone (m n : ℕ) (a : Z → k) : part n (onCone m a) = if m = n then onCone m a else 0 := by
  split_ifs <;> ext1 <;> simp [part_apply, onCone, coeff_monomial, *]

theorem part_mul (n : ℕ) (f g : Z → k[X]) : part n (f * g) = ∑ i ∈ antidiagonal n, part i.1 f * part i.2 g := by
  ext1
  simp only [part_apply, coeff_mul, Finset.sum_apply, Pi.mul_apply, map_sum, monomial_mul_monomial]
  exact sum_congr rfl fun _ h => by rw [mem_antidiagonal.1 h]

theorem exists_bound {S : Set (Z → k[X])} (hS : ∀ f ∈ S, ∃ n a, onCone n a = f) {f : Z → k[X]} (h : f ∈ Algebra.adjoin k S) :
    ∃ n, ∀ z, (f z).natDegree ≤ n := by
  refine Algebra.adjoin_induction (fun f m => ?_) (fun c => ⟨0, by simp⟩) ?_ ?_ h
  · obtain ⟨n, a, rfl⟩ := hS f m
    exact ⟨n, fun _ => natDegree_monomial_le _⟩
  · exact fun _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun z => natDegree_add_le_of_le (a z) (b z)⟩
  · exact fun _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun z => natDegree_mul_le_of_le (a z) (b z)⟩

theorem isIntegral [Fintype ι] {B : Subalgebra k (Z → k[X])} (bound : ∀ f : B, ∃ n, ∀ z, (f.1 z).natDegree ≤ n) {n : ℕ} (pos : 0 < n)
    {b : ι → Z → k} (hb : ∀ i, onCone n (b i) ∈ B) (fin : Module.Finite k (B ⧸ Ideal.span (.range fun i => (⟨_, hb i⟩ : B))))
    {m : ℕ} {a : Z → k} (ha : onCone m a ∈ B) : IsIntegral (Algebra.adjoin k (.range fun i => onCone n (b i))) (onCone m a) := by
  set R := Algebra.adjoin k (.range fun i => onCone n (b i))
  have : IsNoetherianRing R := isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  obtain ⟨l, v, hv⟩ := fin.exists_fin
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left v
  choose D hD using fun j => bound (v j)
  let M := Submodule.span R (.range fun j : Σ j, Fin (D j + 1) => part j.2 (v j.1).1)
  have mem (N) (f : B) : part N f.1 ∈ M := by
    induction N using Nat.strong_induction_on generalizing f with | _ N ih => ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (Submodule.eq_top_iff'.1 hv (Ideal.Quotient.mk _ f))
    obtain ⟨h, E⟩ := Ideal.mem_span_range_iff_exists_fun.1 <|
      Ideal.Quotient.eq.1 (hc.symm.trans (map_sum (Ideal.Quotient.mk _) (fun j => c j • v j) univ).symm)
    rw [← eq_sub_iff_add_eq.1 E]
    push_cast
    simp only [map_add, map_sum, map_smul, part_mul, part_onCone]
    refine add_mem (sum_mem fun i _ => sum_mem fun u hu => ?_) (sum_mem fun j _ => M.smul_of_tower_mem _ ?_)
    · split_ifs
      · rw [mul_comm]
        exact M.smul_mem ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ (ih _ (by rw [HasAntidiagonal.mem_antidiagonal] at hu; omega) _)
      · simp
    · obtain l | l := le_or_gt N (D j)
      · exact Submodule.subset_span ⟨⟨j, N, by omega⟩, rfl⟩
      · convert M.zero_mem
        ext1 z
        simp [part_apply, coeff_eq_zero_of_natDegree_lt ((hD j z).trans_lt l)]
  refine .of_mem_of_fg (Algebra.adjoin R {onCone m a}) (.of_le (T := M) (Submodule.fg_span (Set.finite_range _)) ?_) _ (Algebra.subset_adjoin rfl)
  rw [Algebra.adjoin_eq_span, Submodule.span_le, ← Submonoid.powers_eq_closure]
  rintro _ ⟨j, rfl⟩
  simpa [onCone_pow, part_onCone] using mem (m * j) ⟨_, pow_mem ha j⟩

theorem coeff_aeval {n : ℕ} (pos : 0 < n) (x : ι → k) (j : ℕ) (q : MvPolynomial ι k) :
    (q.aeval fun i => monomial n (x i)).coeff (n * j) = (q.homogeneousComponent j).aeval x := by
  induction q using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
  | monomial α c =>
    have : (MvPolynomial.monomial α c).aeval (fun i => monomial n (x i)) = C ((MvPolynomial.monomial α c).aeval x) * X ^ (n * α.degree) := by
      simp only [MvPolynomial.aeval_monomial]
      simp [← C_mul_X_pow_eq_monomial, mul_pow, Finsupp.prod, prod_mul_distrib, prod_pow_eq_pow_sum, pow_mul, Finsupp.degree_apply, mul_assoc]
    rw [this, coeff_C_mul_X_pow, MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
    by_cases h : j = α.degree <;> simp [h, pos.ne']

theorem isIntegralElem {A : Type} [CommRing A] [Algebra k A] {x : ι → A} {f : A} (h : IsIntegral (Algebra.adjoin k (.range x)) f) :
    (MvPolynomial.aeval (R := k) x).toRingHom.IsIntegralElem f := by
  obtain ⟨P, m, e⟩ := h
  obtain ⟨Q, E, -, m⟩ := lifts_and_natDegree_eq_and_monic (f := (MvPolynomial.aeval (R := k) x).toRingHom) (p := P.map (algebraMap _ A))
    ((lifts_iff_coeff_lifts _).2 fun n => coeff_map (p := P) (algebraMap _ A) n ▸ (Algebra.adjoin_range_eq_range_aeval k x).le (P.coeff n).2) (m.map _)
  exact ⟨Q, m, by rw [← eval_map, E, eval_map, e]⟩

theorem isIntegral_map {A C : Type} [CommRing A] [Algebra k A] [CommRing C] [Algebra k C] {B : Subalgebra k A} (φ : B →ₐ[k] C) {x : ι → B} {f : B}
    (h : IsIntegral (Algebra.adjoin k (.range fun i => (x i).1)) f.1) (hx : ∀ i, IsIntegral k (φ (x i))) : IsIntegral k (φ f) := by
  have : (MvPolynomial.aeval (R := k) x).toRingHom.IsIntegralElem f := .of_map (g := B.val.toRingHom) Subtype.val_injective <| by
    convert isIntegralElem h <;> first | rfl | ext <;> simp
  refine isIntegral_trans (A := integralClosure k C) _ <|
    RingHom.IsIntegralElem.of_comp (f := (MvPolynomial.aeval (R := k) fun i => (⟨_, hx i⟩ : integralClosure k C)).toRingHom) ?_
  convert this.map φ.toRingHom using 1 <;> first | rfl | ext <;> simp

end Cone

namespace Space
variable {p : ℕ} (𝔛 : Space k p) [Fintype ι] {m n : ℕ} {b : ι → 𝔛.Z → k} {a : 𝔛.Z → k}

theorem isIntegral_of_covers (pos : 0 < n) (hb : ∀ i, 𝔛.Regular n (b i)) (cover : ∀ z, ∃ i, b i z ≠ 0) (hm : 0 < m) (ha : 𝔛.Regular m a) :
    IsIntegral (Algebra.adjoin k (.range fun i => onCone n (b i))) (onCone m a) := by
  obtain ⟨e, he, x, hx, int⟩ := 𝔛.finite
  choose N l h deg hh E using fun j => 𝔛.proper he pos (hx j) hb cover
  have mul (j) (i) : 𝔛.Regular (e + l j) (x j * h j i) := fun z =>
    let ⟨U, u, f, hf, a⟩ := hx j z
    let ⟨V, v, g, hg, b⟩ := hh j i z
    ⟨U ⊓ V, ⟨u, v⟩, _, SetLike.mul_mem_graded (𝔛.res_mem inf_le_left hf) (𝔛.res_mem inf_le_right hg), fun y m => by simp [a, b]⟩
  let S : Set (𝔛.Z → k[X]) := {onCone m a} ∪ (.range fun i => onCone n (b i)) ∪ (.range fun j => onCone e (x j)) ∪
    .range fun j : _ × _ => onCone (e + l j.1) (x j.1 * h j.1 j.2)
  have hS : ∀ f ∈ S, ∃ n a, onCone n a = f ∧ 0 < n ∧ 𝔛.Regular n a := by
    rintro _ (((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    exacts [⟨_, _, rfl, hm, ha⟩, ⟨_, _, rfl, pos, hb i⟩, ⟨_, _, rfl, he, hx j⟩, ⟨_, _, rfl, by omega, mul _ _⟩]
  have : Algebra.FiniteType k (Algebra.adjoin k S) := .adjoin_of_finite (Set.toFinite _)
  have mb (i) : onCone n (b i) ∈ Algebra.adjoin k S := Algebra.subset_adjoin (.inl (.inl (.inr ⟨i, rfl⟩)))
  refine Cone.isIntegral (fun f => Cone.exists_bound (fun f m => (hS f m).imp fun _ => .imp fun _ => And.left) f.2) pos mb ?_
    (Algebra.subset_adjoin (.inl (.inl (.inl rfl))))
  set J : Ideal (Algebra.adjoin k S) := .span _
  suffices Algebra.IsIntegral k (_ ⧸ J) from Algebra.IsIntegral.finite (R := k) (A := Algebra.adjoin k S ⧸ J)
  have le : ⊤ ≤ (integralClosure k (Algebra.adjoin k S ⧸ J)).comap (Ideal.Quotient.mkₐ k J) := by
    rw [← Algebra.adjoin_adjoin_coe_preimage, Algebra.adjoin_le_iff]
    intro f m
    obtain ⟨d, c, eq, hd, hc⟩ := hS f m
    refine Cone.isIntegral_map (C := Algebra.adjoin k S ⧸ J) (Ideal.Quotient.mkₐ k J)
      (x := fun j => ⟨onCone e (x j), Algebra.subset_adjoin (.inl (.inr ⟨j, rfl⟩))⟩) (eq ▸ int d hd c hc) fun j => .of_pow (N j).succ_pos ?_
    convert isIntegral_zero (R := k) (B := _ ⧸ J)
    rw [← map_pow]
    refine Ideal.Quotient.eq_zero_iff_mem.2 <| Ideal.mem_span_range_iff_exists_fun.2
      ⟨fun i => ⟨_, Algebra.subset_adjoin (.inr ⟨(j, i), rfl⟩)⟩, Subtype.ext (funext fun z => ?_)⟩
    have := congrFun (E j) z
    simp only [Pi.pow_apply, Finset.sum_apply, Pi.mul_apply] at this
    simp [onCone, monomial_mul_monomial, pow_succ', this, mul_sum, mul_assoc, add_assoc, deg, mul_comm e]
  exact ⟨Ideal.Quotient.mk_surjective.forall.2 fun _ => le trivial⟩

theorem exists_equation (pos : 0 < n) (hb : ∀ i, 𝔛.Regular n (b i)) (cover : ∀ z, ∃ i, b i z ≠ 0) (ha : 𝔛.Regular n a) :
    ∃ (m : ℕ) (c : Fin m → MvPolynomial ι k), (∀ j, (c j).IsHomogeneous (m - j)) ∧ ∀ z, a z ^ m + ∑ j, (c j).aeval (b · z) * a z ^ j.1 = 0 := by
  obtain ⟨P, m, e⟩ := Cone.isIntegralElem (𝔛.isIntegral_of_covers pos hb cover pos ha)
  refine ⟨P.natDegree, fun j => (P.coeff j).homogeneousComponent _, fun _ => MvPolynomial.homogeneousComponent_isHomogeneous .., fun z => ?_⟩
  rw [eval₂_eq_sum_range, sum_range_succ_comm, m.coeff_natDegree, map_one, one_mul, sum_range] at e
  refine .trans ?_ (congrArg (fun f => (f z).coeff (n * P.natDegree)) e)
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, coeff_add, finsetSum_coeff]
  refine congrArg₂ _ (by simp [onCone]) (sum_congr rfl fun j _ => ?_)
  rw [show n * P.natDegree = n * (P.natDegree - j) + n * j by rw [← mul_add, Nat.sub_add_cancel j.2.le], onCone, monomial_pow, coeff_mul_monomial,
    ← Cone.coeff_aeval pos]
  exact congrArg (fun q : k[X] => q.coeff _ * _) (MvPolynomial.comp_aeval_apply (fun i => onCone n (b i)) (Pi.evalAlgHom k _ z) _).symm

end Space
end RamanujanBound.Formal
