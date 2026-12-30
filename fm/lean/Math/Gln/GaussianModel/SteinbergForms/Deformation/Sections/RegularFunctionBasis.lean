import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Flatness
import Gln.GaussianModel.SteinbergForms.Deformation.Sections.Descent

noncomputable section
namespace SteinbergForms.Deform.Sections
open Abelian Submodule MvPowerSeries IsLocalRing Function

variable {ι κ α T O : Type} [Fintype ι] [Fintype κ] [CommRing O] {ϖ : O}

open Classical in
structure Separates (s : α → T) (B : Subalgebra O (α → MvPowerSeries ι O)) : Prop where
  factors : ∀ x ∈ B, x.FactorsThrough s
  sites (a b : α) : s a ≠ s b → ∃ x ∈ B, constantCoeff (x a) = 1 ∧ constantCoeff (x b) = 0
  coords (a : α) (i : ι) : ∃ x ∈ B, constantCoeff (x a) = 0 ∧ ∀ j, coeff (.single j 1) (x a) = if i = j then 1 else 0

theorem Separates.exists_jets [Finite α] {s : α → T} {B} (h : Separates s B) {g : α → MvPowerSeries ι O} (f : g.FactorsThrough s) (ν : ℕ) :
    ∃ x ∈ B, ∀ a, x a - g a ∈ deep ι O ν := by
  classical
  have := Fintype.ofFinite α
  have one (a) : ∃ x ∈ B, x a - g a ∈ deep ι O ν := by
    choose z m c j using h.coords a
    let Z : Germ ι ι O := ⟨(z · a), c⟩
    have u : IsUnit (jacobian Z) := by rw [show jacobian Z = 1 from Matrix.ext j]; exact isUnit_one
    let P := truncFinset O (Finsupp.finite_of_degree_le (σ := ι) ν).toFinset (Z.inv.pull (g a))
    refine ⟨P.aeval z, MvPolynomial.eval₂_mem (fun _ _ => B.algebraMap_mem _) m, ?_⟩
    convert Z.pull_deep (m := ν) (f := P.toMvPowerSeries - Z.inv.pull (g a)) (mem_deep.2 fun d l => by simp [P, coeff_truncFinset, l.le]) using 1
    rw [map_sub, ← Germ.comp_pull, Germ.inv_comp u, Germ.id_pull]; congr 1
    induction P using MvPolynomial.induction_on <;> simp [*, Z, MvPowerSeries.algebraMap_apply]
  have cut (a) : ∃ e ∈ B, ∀ b, e b - (if s a = s b then 1 else 0) ∈ deep ι O ν := by
    have (b : α) : ∃ x ∈ B, constantCoeff (x a) = 1 ∧ (s a ≠ s b → constantCoeff (x b) = 0) :=
      if e : s a = s b then ⟨1, B.one_mem, by simp [e]⟩ else (h.sites a b e).imp (by tauto)
    choose x m u v using this
    refine ⟨1 - (1 - (∏ b, x b) ^ ν) ^ ν, sub_mem B.one_mem (pow_mem (sub_mem B.one_mem (pow_mem (prod_mem fun b _ => m b) _)) _), fun b => ?_⟩
    have k {f : MvPowerSeries ι O} (h : constantCoeff f = 0) : f ^ ν ∈ deep ι O ν := by simpa using pow_mem_deep (mem_deep_one.2 h) ν
    split_ifs with e
    · simpa using k (f := 1 - (∏ c, x c b) ^ ν) (by simp [← h.factors _ (m _) e, u])
    · simpa using Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow 1 (1 - (∏ c, x c b) ^ ν) ν)
        ((sub_sub_cancel (1 : MvPowerSeries ι O) _).symm ▸ k (f := ∏ c, x c b) (by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ b) (v b e)))
  suffices ∀ t : Finset α, ∃ x ∈ B, ∀ a ∈ t, x a - g a ∈ deep ι O ν by simpa using this .univ
  intro t
  induction t using Finset.induction with
  | empty => exact ⟨0, B.zero_mem, by simp⟩
  | insert a t _ i =>
    obtain ⟨x, m, i⟩ := i
    obtain ⟨y, n, j⟩ := one a
    obtain ⟨e, o, k⟩ := cut a
    refine ⟨x + e * (y - x), add_mem m (mul_mem o (sub_mem n m)), fun b l => ?_⟩
    specialize k b
    split_ifs at k with q
    · rw [h.factors _ n q, f q] at j; convert add_mem j (Ideal.mul_mem_right (y b - x b) _ k) using 1; simp; ring
    · convert add_mem (i b (by grind)) (Ideal.mul_mem_right (y b - x b) _ k) using 1; simp; ring

def pullAt (ψ : α → Germ ι ι O) : (α → MvPowerSeries ι O) →ₐ[O] α → MvPowerSeries ι O := AlgHom.pi fun a => (ψ a).pull.comp (Pi.evalAlgHom O _ a)

@[simp] theorem pullAt_apply (ψ : α → Germ ι ι O) (f a) : pullAt ψ f a = (ψ a).pull (f a) := rfl

omit [Fintype ι] in
theorem map_mk_eq_iff {f g : MvPowerSeries ι O} : f.map (Ideal.Quotient.mk (.span {ϖ})) = g.map (Ideal.Quotient.mk _) ↔ ∃ h, ϖ • h = f - g := by
  simp only [MvPowerSeries.ext_iff, coeff_map, Ideal.Quotient.eq, Ideal.mem_span_singleton', mul_comm _ ϖ]; exact Classical.skolem

@[simps] def combine (ψ : Germ ι ι O) (e : κ → MvPowerSeries ι O) : (κ → MvPowerSeries ι O) →ₗ[O] MvPowerSeries ι O where
  toFun c := ∑ i, e i * ψ.pull (c i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

theorem Free.copies {U : Submodule O (α → MvPowerSeries ι O)} {n} (h : Free ϖ U n) {ψ : α → Germ ι ι O} {e : κ → α → MvPowerSeries ι O}
    (b : ∀ a, Bijective (combine (ψ a) (e · a))) : Free ϖ (span O (.range e) * U.map (pullAt ψ).toLinearMap) (Fintype.card κ * n) := by
  obtain ⟨μ, _, v, rfl, rfl, h⟩ := h
  refine ⟨κ × μ, inferInstance, fun i => e i.1 * pullAt ψ (v i.2), by simp, ?_, fun c m i => ?_⟩
  · rw [map_span, span_mul_span]; congr 1; ext; simp [Set.mem_mul]
  obtain ⟨y, m⟩ := mem_multiples.1 m
  choose z f using fun a => (b a).2 (y a)
  refine h (fun j => c (i.1, j)) (mem_multiples.2 ⟨(z · i.1), funext fun a => ?_⟩) i.2
  refine congrFun ((b a).1 (a₁ := ϖ • z a) (a₂ := fun i => (∑ j, c (i, j) • v j) a) ?_) i.1
  rw [map_smul, f, ← Pi.smul_apply, m]; simp [Fintype.sum_prod_type, Finset.mul_sum]

variable [IsLocalRing O]

structure Uniformiser (ϖ : O) : Prop where
  ne_zero : ϖ ≠ 0
  span : maximalIdeal O = .span {ϖ}
  complete (x : ℕ → O) : ∃ y : ℕ → O, ∀ n, y n = x n + ϖ * y (n + 1)

variable [IsDomain O] [IsNoetherianRing O]

theorem Uniformiser.bijective (h : Uniformiser ϖ) {ψ : Germ ι ι O} {e : κ → MvPowerSeries ι O}
    (b : (ψ.map (residue O)).IsBasis fun i => (e i).map (residue O)) : Bijective (combine ψ e) := by
  have red {f g : MvPowerSeries ι O} (e : f.map (residue O) = g.map (residue O)) : ∃ h, ϖ • h = f - g := map_mk_eq_iff.1 (by rw [← h.span]; exact e)
  have k (c) : (combine ψ e c).map (residue O) = ∑ i, (e i).map (residue O) * (ψ.map (residue O)).pull ((c i).map (residue O)) := by simp [Germ.map_pull]
  have sep (Z : Set (MvPowerSeries ι O)) (l : ∀ f ∈ Z, ∃ g ∈ Z, ϖ • g = f) (f) (m : f ∈ Z) : f = 0 := by
    ext d
    refine (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top).le (Ideal.mem_iInf.2 fun n => ?_)
    rw [h.span, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    induction n generalizing f with
    | zero => simp
    | succ n i => obtain ⟨g, t, rfl⟩ := l f m; rw [_root_.pow_succ']; exact mul_dvd_mul_left _ (i g t)
  refine ⟨(injective_iff_map_eq_zero _).2 fun c z => funext fun i => sep {f | ∃ c, combine ψ e c = 0 ∧ c i = f} ?_ _ ⟨c, z, rfl⟩, fun f => ?_⟩
  · rintro _ ⟨c, z, rfl⟩
    have := b.1 (a₂ := 0) ((k c).symm.trans (by rw [z]; simp))
    choose g e using fun i => red (f := c i) (g := 0) (by simpa using congrFun this i)
    obtain rfl : ϖ • g = c := funext (by simpa using e)
    rw [map_smul] at z
    exact ⟨g i, ⟨g, MvPowerSeries.ext fun d => (mul_eq_zero.1 congr(coeff d $z)).resolve_left h.ne_zero, rfl⟩, rfl⟩
  have (f : MvPowerSeries ι O) : ∃ c g, ϖ • g = f - combine ψ e c := by
    obtain ⟨c, e⟩ := b.2 (f.map (residue O))
    obtain ⟨d, rfl⟩ := ((residue_surjective (R := O)).comp_left (α := ι →₀ ℕ)).comp_left c
    exact ⟨d, red (e.symm.trans (k d).symm)⟩
  choose c g q using this
  obtain ⟨y, r⟩ : ∃ y : ℕ → κ → MvPowerSeries ι O, ∀ n, y n = c (g^[n] f) + ϖ • y (n + 1) := by
    choose y r using fun i d => h.complete fun n => coeff d (c (g^[n] f) i)
    exact ⟨fun n i d => y i d n, fun n => by ext i d; exact r i d n⟩
  refine ⟨y 0, (sub_eq_zero.1 (sep (.range fun n => g^[n] f - combine ψ e (y n)) ?_ _ ⟨0, rfl⟩)).symm⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨_, ⟨n + 1, rfl⟩, by dsimp only; rw [r n, map_add, map_smul, iterate_succ_apply', smul_sub, q, sub_sub]⟩

theorem Separates.exists_basis [Finite α] {s : α → T} {B : Subalgebra O (α → MvPowerSeries ι O)} (h : Separates s B) (u : Uniformiser ϖ)
    {χ : Germ ι ι (ResidueField O)} (f : χ.IsFinite) :
    ∃ e : Fin χ.length → α → MvPowerSeries ι O, (∀ i, e i ∈ B) ∧ ∀ a (ψ : Germ ι ι O), ψ.map (residue O) = χ → Bijective (combine ψ (e · a)) := by
  have := f.finite
  let b : Module.Basis (Fin χ.length) _ _ := Module.finBasis (ResidueField O) (MvPowerSeries ι (ResidueField O) ⧸ χ.ideal)
  have (i : Fin χ.length) : ∃ x ∈ B, ∀ a, Ideal.Quotient.mk χ.ideal ((x a).map (residue O)) = b i := by
    obtain ⟨ν, l⟩ := f
    obtain ⟨g : MvPowerSeries ι O, e⟩ := (Ideal.Quotient.mk_surjective (I := χ.ideal)).comp
      (f := MvPowerSeries.map (residue O)) ((residue_surjective (R := O)).comp_left (α := ι →₀ ℕ)) (b i)
    exact (h.exists_jets (g := fun _ => g) (fun _ _ _ => rfl) ν).imp fun x h =>
      ⟨h.1, fun a => .trans (Ideal.Quotient.eq.2 (l (by simpa using map_mem_deep (residue O) (h.2 a)))) e⟩
  choose e m k using this
  refine ⟨e, m, fun a ψ q => u.bijective ?_⟩
  rw [q]; exact f.isBasis rfl (by simpa only [k, ← b.equivFun_symm_apply] using b.equivFun.symm.bijective)

end SteinbergForms.Deform.Sections
