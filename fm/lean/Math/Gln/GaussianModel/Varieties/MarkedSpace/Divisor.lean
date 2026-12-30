import Gln.GaussianModel.Varieties.Germ.BoundedSections

noncomputable section
namespace GaussianVarieties
open MvPolynomial TensorProduct

namespace Marked
variable {k R M N : Type} [Field k] [Ring R] [Algebra k R] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

def slice (l : R →ₗ[k] k) : R ⊗[k] M →ₗ[k] M := (TensorProduct.lid k M).toLinearMap ∘ₗ l.rTensor M

@[simp] theorem slice_tmul (l : R →ₗ[k] k) (r) (m : M) : slice l (r ⊗ₜ m) = l r • m := rfl

theorem mem_baseChange {A : Submodule k M} {v} : v ∈ A.baseChange R ↔ ∀ l, slice l v ∈ A := by
  classical
  refine ⟨fun ⟨v, e⟩ l => e ▸ by clear e; induction v <;> simp_all [add_mem, Submodule.smul_mem], fun h => ?_⟩
  let b := Module.Free.chooseBasis k R
  obtain ⟨c, rfl⟩ := eq_repr_basis_left b v
  exact sum_mem fun i m => Submodule.tmul_mem_baseChange_of_mem _ (by simpa [Finsupp.sum, Finsupp.single_apply, Finsupp.mem_support_iff.1 m] using h (b.coord i))

theorem slice_mul {B : Type} [CommRing B] [Algebra k B] (l : R →ₗ[k] k) (v : R ⊗[k] B) (y : B) : slice l (v * 1 ⊗ₜ y) = slice l v * y := by
  induction v <;> simp_all [add_mul]

theorem baseChange_map_mul {B : Type} [CommRing B] [Algebra k B] (A : Submodule k B) (y : B) :
    (A.map (.mulRight k y)).baseChange R = (A.baseChange R).map (.mulRight R ((1 : R) ⊗ₜ y)) := by
  simp [Submodule.baseChange_eq_span, Submodule.map_span, Set.image_image]

end Marked
open Marked

namespace Factor
variable (P : Factor)

abbrev ideal : Ideal (MvPolynomial P.Var Qbar) := .span (MvPolynomial.map (Int.castRingHom Qbar) '' P.eqs)

theorem X_mul_mem {j f} (h : X j * f ∈ P.ideal) : f ∈ P.ideal := by
  let e := algebraTensorAlgEquiv (σ := P.Var) ℚ Qbar
  have key (v) : e v ∈ P.ideal ↔ ∀ l, slice l v ∈ Ideal.span (MvPolynomial.map (Int.castRingHom ℚ) '' P.eqs) := by
    rw [show P.ideal = ((Ideal.span (MvPolynomial.map (Int.castRingHom ℚ) '' P.eqs)).map (Algebra.TensorProduct.includeRight (R := ℚ) (A := Qbar))).map e by
      simp [Ideal.map_span, Set.image_image, e, MvPolynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom Qbar)], ← Ideal.mem_comap, Ideal.comap_map_of_bijective _ e.bijective]
    exact (SetLike.ext_iff.1 (Ideal.map_includeRight_eq _) v).trans mem_baseChange
  obtain ⟨v, rfl⟩ := e.surjective f
  exact (key v).2 fun l => P.regular j _ (by rw [mul_comm, ← slice_mul]; exact (key (v * 1 ⊗ₜ X j)).1 (by simpa [e, mul_comm] using h) l)

variable {P}

theorem monomial_mul_mem {E : P.Var → ℕ} {n : ℕ} : ∀ {f}, (∏ j, X j ^ E j) ^ n * f ∈ P.ideal → f ∈ P.ideal :=
  let M : Submonoid (MvPolynomial P.Var Qbar) := ⟨⟨{y | ∀ f, y * f ∈ P.ideal → f ∈ P.ideal}, fun a b _ h => b _ (a _ (by rwa [← mul_assoc]))⟩, by simp⟩
  M.pow_mem (M.prod_mem fun _ _ => M.pow_mem (fun _ => P.X_mul_mem) _) n _

theorem Mark.ideal_empty {u} (pos : 0 < u) : Mark.ideal [(∅, 1)] u = P.ideal := le_antisymm
  (fun _ h => let ⟨k, h⟩ := h 0; monomial_mul_mem (E := Pi.single 0 1) (n := k) (by simpa [product, pos.ne', Pi.single_apply, Ideal.bot_pow] using h))
  fun _ h _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_sup_right h)⟩

theorem Mark.mul_mem_cons {m : P.Mark} {E : P.Var → ℕ} {u f} : (∏ j, X j ^ E j) ^ u * f ∈ Mark.ideal (({∏ j, X j ^ E j}, 1) :: m) u ↔ f ∈ m.ideal u := by
  have : Mark.product (({∏ j, X j ^ E j}, 1) :: m) u = .span {(∏ j, X j ^ E j) ^ u} * m.product u := by
    rw [Mark.product, List.map_cons, List.prod_cons, Set.sep_eq_self_iff_mem_true.2 (by rintro _ rfl; exact ⟨_, IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X_pow j (E j)⟩)]
    simp [Ideal.span_singleton_pow, Mark.product]
  rw [Mark.mem_ideal, Mark.mem_ideal, this]
  refine forall_congr' fun j => exists_congr fun k => ?_
  simp only [Submodule.mem_sup, Ideal.mem_span_singleton_mul]
  exact ⟨fun ⟨_, ⟨p, m, a⟩, q, h, b⟩ => ⟨p, m, _, monomial_mul_mem (E := E) (n := u) (by convert h; linear_combination -a - b), add_sub_cancel ..⟩,
    fun ⟨p, m, q, h, b⟩ => ⟨_, ⟨p, m, rfl⟩, _, Ideal.mul_mem_left _ ((∏ j, X j ^ E j) ^ u) h, by rw [← mul_add, b]; ring⟩⟩

end Factor

namespace Blocks
variable {S : Blocks} {u : S.ι → ℕ}

theorem ideal_eq_iSup : S.ideal Qbar = ⨆ i, (S.factor i).ideal.map (rename (R := Qbar) (⟨i, ·⟩)) := by
  simp only [ideal, Ideal.span_iUnion, Ideal.map_span, Set.image_image]
  congr! with i f m; clear m; induction f using MvPolynomial.induction_on <;> simp_all

namespace Mark
variable {m m' : S.Mark}

theorem le_ideal : S.ideal Qbar ≤ m.ideal u :=
  ideal_eq_iSup.trans_le (iSup_mono fun _ => Ideal.map_mono fun _ h _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_sup_right h)⟩)

theorem reduce_mem {f} : S.reduce f ∈ (m.ideal u).map S.reduce ↔ f ∈ m.ideal u := Ideal.mem_quotient_iff_mem le_ideal

theorem map_zero (pos : ∀ i, 0 < u i) : ((zero : S.Mark).ideal u).map S.reduce = ⊥ :=
  Ideal.map_mk_eq_bot_of_le (le_of_le_of_eq (iSup_mono fun i => Ideal.map_mono (Factor.Mark.ideal_empty (pos i)).le) ideal_eq_iSup.symm)

theorem mem_of_mul {κ : S.ι → Type} [∀ i, Fintype (κ i)] (y : ∀ i, κ i → MvPolynomial (S.factor i).Var Qbar)
    (h : ∀ i g, (∀ k, y i k * g ∈ (m' i).ideal (u i)) → g ∈ (m i).ideal (u i)) {f}
    (mem : ∀ k : ∀ i, κ i, f * S.reduce (∏ i, rename (⟨i, ·⟩) (y i (k i))) ∈ (m'.ideal u).map S.reduce) : f ∈ (m.ideal u).map S.reduce := by
  classical
  obtain ⟨f, rfl⟩ : ∃ g, S.reduce g = f := Ideal.Quotient.mk_surjective f
  simp only [← map_mul, reduce_mem] at mem ⊢
  let π := Ideal.Quotient.mkₐ Qbar (m.ideal u)
  have (i : _) : ∃ L : κ i → MvPolynomial (S.factor i).Var Qbar →ₗ[Qbar] S.Poly Qbar ⧸ m.ideal u, (∀ k, ∀ g ∈ (m' i).ideal (u i), L k g = 0) ∧ ∀ g, ∑ k, L k (y i k * g) = π (rename (⟨i, ·⟩) g) := by
    let q := (Ideal.Quotient.mkₐ Qbar ((m' i).ideal (u i))).toLinearMap
    let a := LinearMap.pi fun k => q ∘ₗ .mulLeft Qbar (y i k)
    obtain ⟨r, e⟩ := (a.ker.liftQ a le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    let b := a.ker.liftQ (π.comp (rename (⟨i, ·⟩))).toLinearMap fun g z => Ideal.Quotient.eq_zero_iff_mem.2 <|
      Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ (h i g fun k => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun z k)))
    refine ⟨fun k => b ∘ₗ r ∘ₗ .single _ _ k ∘ₗ q, fun k g m => by simp [show q g = 0 from Ideal.Quotient.eq_zero_iff_mem.2 m], fun g => ?_⟩
    simp only [LinearMap.comp_apply, ← map_sum, LinearMap.single_apply, Finset.univ_sum_single]
    exact congr(b ($e (a.ker.mkQ g)))
  choose L zero one using this
  let P (g : ∀ i, MvPolynomial (S.factor i).Var Qbar) : S.Poly Qbar := ∏ i, rename (⟨i, ·⟩) (g i)
  have mul (g h) : P g * P h = P fun i => g i * h i := by simp [P, Finset.prod_mul_distrib]
  have single (i g) : rename (⟨i, ·⟩) g = P (Pi.mulSingle i g) := .symm ((Finset.prod_eq_single i (by simp +contextual) (by simp)).trans (by simp))
  have ext {A B : S.Poly Qbar →ₗ[Qbar] S.Poly Qbar ⧸ m.ideal u} (e : ∀ g, A (P g) = B (P g)) : A = B := (basisMonomials _ _).ext fun d => by
    simpa [P, monomial_eq, Fintype.prod_sigma] using e fun i => ∏ j, X j ^ d ⟨i, j⟩
  have (k : ∀ i, κ i) : ∃ T : S.Poly Qbar →ₗ[Qbar] _, ∀ g, T (P g) = ∏ i, L i (k i) (g i) := by
    let T := (basisMonomials S.Var Qbar).constr Qbar fun d => ∏ i, L i (k i) (∏ j, X j ^ d ⟨i, j⟩)
    refine ⟨T, DFunLike.congr_fun (show T.compMultilinearMap ((MultilinearMap.mkPiAlgebra Qbar S.ι _).compLinearMap fun i => (rename (⟨i, ·⟩)).toLinearMap) =
      (MultilinearMap.mkPiAlgebra Qbar S.ι _).compLinearMap fun i => L i (k i) from Module.Basis.ext_multilinear (fun _ => basisMonomials _ _) fun d => ?_)⟩
    have : T _ = _ := (basisMonomials S.Var Qbar).constr_basis Qbar _ (Finsupp.equivFunOnFinite.symm fun v => d v.1 v.2)
    simpa [monomial_eq, Fintype.prod_sigma] using this
  choose T hT using this
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine (LinearMap.congr_fun (ext (A := π.toLinearMap) (B := ∑ k, T k ∘ₗ .mulRight Qbar (P fun i => y i (k i))) fun g => ?_) f).trans
    ((LinearMap.sum_apply ..).trans (Finset.sum_eq_zero fun k _ => ?_))
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, mul, hT, mul_comm (g _)]
    simp only [AlgHom.toLinearMap_apply, P, map_prod, ← one, Finset.prod_univ_sum, Fintype.piFinset_univ]
  · let K : Ideal (S.Poly Qbar) := ⟨⟨⟨{f | ∀ g, T k (g * f) = 0}, by simp +contextual [mul_add]⟩, by simp⟩, fun c f h g => by simpa [mul_assoc] using h (g * c)⟩
    suffices l : m'.ideal u ≤ K by have := l (mem k) 1; rwa [one_mul] at this
    refine iSup_le fun i => Ideal.map_le_iff_le_comap.2 fun f h => ?_
    rw [Ideal.mem_comap, single]
    refine fun g => LinearMap.congr_fun (ext (A := T k ∘ₗ .mulRight Qbar (P (Pi.mulSingle i f))) (B := 0) fun g => ?_) g
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul, hT]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero _ _ _ (Ideal.mul_mem_left _ _ (by simpa)))

theorem mem_of_axes {v : S.ι → ℕ} {f} (h : ∀ j, f * S.reduce (S.axes Qbar v j) ∈ (m.ideal u).map S.reduce) : f ∈ (m.ideal u).map S.reduce :=
  mem_of_mul (m' := m) (fun i j => X j ^ v i) (fun i g h j => let ⟨k, h⟩ := h j j; ⟨k + v i, by rwa [pow_add, mul_assoc]⟩)
    (S.axis_surjective.forall.2 fun j => by simpa [axes] using h j)

def shift (E : S.Var → ℕ) (m : S.Mark) : S.Mark := fun i => ({∏ j, X j ^ E ⟨i, j⟩}, 1) :: m i

def divisor (E : S.Var → ℕ) (i : S.ι) : S.Mark := Function.update zero i [({∏ j, X j ^ E ⟨i, j⟩}, 1)]

end Mark

variable (S) in
def monomial (u : S.ι → ℕ) (E : S.Var → ℕ) : S.Ring := ∏ v, S.reduce (X v) ^ (E v * u v.1)

theorem monomial_add (E E' : S.Var → ℕ) : S.monomial u (E + E') = S.monomial u E * S.monomial u E' := by simp [monomial, add_mul, pow_add, Finset.prod_mul_distrib]

theorem Mark.mul_mem_shift {m : S.Mark} {E f} : f * S.monomial u E ∈ ((m.shift E).ideal u).map S.reduce ↔ f ∈ (m.ideal u).map S.reduce := by
  rw [show S.monomial u E = S.reduce (∏ i, rename (⟨i, ·⟩) ((∏ j, X j ^ E ⟨i, j⟩) ^ u i)) by simp [monomial, Fintype.prod_sigma, pow_mul, Finset.prod_pow]]
  refine ⟨fun h => Mark.mem_of_mul (m' := m.shift E) (fun i (_ : Unit) => _) (fun _ _ h => Factor.Mark.mul_mem_cons.1 (h ())) fun _ => h, fun h => ?_⟩
  refine (Ideal.map_le_iff_le_comap.2 (iSup_le fun i => Ideal.map_le_iff_le_comap.2 fun g h => ?_) :
    (m.ideal u).map S.reduce ≤ Submodule.comap (.mulRight S.Ring _) (((m.shift E).ideal u).map S.reduce)) h
  show S.reduce _ * _ ∈ Ideal.map _ _
  rw [← map_mul, Mark.reduce_mem, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← map_mul, mul_comm g]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ (Factor.Mark.mul_mem_cons.2 h)))

theorem eq_zero_of_monomial {E f} (h : f * S.monomial u E = 0) : f = 0 := by
  have z := Mark.map_zero (S := S) (u := 1) fun _ => one_pos
  refine z.le (Mark.mem_of_mul (m' := .zero) (fun i (_ : Unit) => (∏ j, X j ^ E ⟨i, j⟩) ^ u i) (fun i g h j => (h () j).imp fun k h => ?_) fun _ => z.ge (.trans ?_ h))
  · exact Ideal.mem_sup_right (Factor.monomial_mul_mem (E := (E ⟨i, ·⟩)) (n := u i) (by simpa [Mark.zero, Factor.Mark.product, mul_left_comm] using h))
  · simp [monomial, Fintype.prod_sigma, pow_mul, Finset.prod_pow]

end Blocks
end GaussianVarieties
