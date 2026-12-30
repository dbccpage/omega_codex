import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.ArtinPullback
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.InducedRepresentations
import Gln.GaussianModel.Foundations.Hecke.LaplaceTransforms

noncomputable section
namespace SteinbergRankThree.Decomposition
open GaussianFoundations Filter Topology GaussianFoundations.HeckeCharacters₂
open GaussianFoundations.Ideles (pos)
open Automorphic.Curve (real_mem finite_cosets)

variable {F : Type} [Field F] [NumberField F] {Z : Flow} (A : Artin Z F) {χ η : Ideles.Class F →ₜ* Circle} {z : Z} {c : Ideles.Class F}
  {P Q : Ideles.Class F → ℂ}

theorem isClosed_rel {C : Set (Ideles.Class F)} (h : IsClosed C) : IsClosed {z | ∃ c ∈ C, (z, c) ∈ A.rel} := IsSeqClosed.isClosed fun x z m t => by
  choose c mc m using m
  obtain ⟨d, -, φ, mono, lim⟩ := (Ideles.Facts.isCompact_preimage_pos (K := F) (t.isCompact_insert_range.image Z.continuous_pos)).tendsto_subseq
    (x := c) fun n => ⟨x n, by simp, A.pos_eq (m n)⟩
  exact ⟨d, h.mem_of_tendsto lim (.of_forall fun _ => mc _), A.closed.mem_of_tendsto ((t.comp mono.tendsto_atTop).prodMk_nhds lim) (.of_forall fun _ => m _)⟩

theorem exists_hom : ∃ f : A.group →ₜ* Ideles.Class F, ∀ z, (z.1, f z) ∈ A.rel := by
  choose f r using fun z : A.group => A.mem_group.1 z.2
  refine ⟨⟨.mk' f fun z w => A.unique (r (z * w)) (mul_mem (r z) (r w)), continuous_iff_isClosed.2 fun C h => ?_⟩, r⟩
  convert (isClosed_rel A h).preimage continuous_subtype_val
  exact Set.ext fun z => ⟨fun m => ⟨_, m, r z⟩, fun ⟨c, m, k⟩ => show f z ∈ C from A.unique k (r z) ▸ m⟩

def hom : A.group →ₜ* Ideles.Class F := (exists_hom A).choose

theorem hom_mem (z) : (z.1, hom A z) ∈ A.rel := (exists_hom A).choose_spec z

theorem hom_eq (r : (z, c) ∈ A.rel) (m) : hom A ⟨z, m⟩ = c := A.unique (hom_mem A ⟨z, m⟩) r

theorem rel_conj {g} (m : g ∈ A.group) (h : (z, c) ∈ A.rel) : (g * z * g⁻¹, c) ∈ A.rel := by
  obtain ⟨d, k⟩ := A.mem_group.1 m
  simpa using mul_mem (mul_mem k h) (inv_mem k)

def Adapted (χ : Ideles.Class F →ₜ* Circle) : Prop := ∀ t, χ (hom A ⟨_, real_mem A.isOpen_group t⟩) = 1

theorem pos_hom_real (t) : pos (hom A ⟨_, real_mem A.isOpen_group t⟩) = t := (A.pos_eq (hom_mem A _)).symm.trans (Z.pos_real t)

theorem exists_adapted (χ : Ideles.Class F →ₜ* Circle) : ∃ η, Adapted A η ∧ ∀ c, pos c = 0 → η c = χ c := by
  let r t : A.group := ⟨_, real_mem A.isOpen_group t⟩
  obtain ⟨l, e⟩ := exists_linear ⟨fun t : ℝ => χ (hom A (r t)), by rw [show r 0 = 1 from Subtype.ext Z.real_zero]; simp,
    fun s t => by rw [show r (s + t) = r s * r t from Subtype.ext (Z.real_add s t), map_mul, map_mul]⟩
    ((map_continuous (χ.comp (hom A))).comp (Z.continuous_real.subtype_mk _))
  have apply d : (χ * normChar F (-l 1)) d = χ d * Circle.exp (-l 1 * pos d) := rfl
  refine ⟨χ * normChar F (-l 1), fun t => ?_, fun d z => by rw [apply, z]; simp⟩
  rw [apply, pos_hom_real, show χ (hom A ⟨_, _⟩) = _ from e t, show l t = t * l 1 by simpa using l.map_smul t 1, ← Circle.exp_add]
  simp [mul_comm]

def ind (P : Ideles.Class F → ℂ) : Z → ℂ := Automorphic.ind fun g => P (hom A g)

open Classical in
def value (P : Ideles.Class F → ℂ) (z : Z) : ℂ := if h : z ∈ A.group then P (hom A ⟨z, h⟩) else 0

theorem value_congr {Z' : Flow} {A' : Artin Z' F} {z'} (h : ∀ c, (z, c) ∈ A.rel ↔ (z', c) ∈ A'.rel) : value A P z = value A' P z' := by
  have : z ∈ A.group ↔ z' ∈ A'.group := by simp only [Artin.mem_group, h]
  by_cases m : z ∈ A.group
  · rw [value, value, dite_eq_left m, dite_eq_left (this.1 m), hom_eq A' ((h _).1 (hom_mem A ⟨z, m⟩))]
  · rw [value, value, dite_eq_right m, dite_eq_right (mt this.2 m)]

theorem ind_eq {ι : Type} (r : ι → Z) (b : Function.Bijective fun i => (r i : Z ⧸ A.group)) : ind A P z = ∑ᶠ i, value A P ((r i)⁻¹ * z * r i) := by
  refine (finsum_eq_of_bijective (g := fun c : Z ⧸ A.group => value A P (c.out⁻¹ * z * c.out)) _ b fun i => value_congr A fun c => ?_).symm
  obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul A.group (r i)
  rw [e]
  exact ⟨fun h => by simpa [mul_assoc] using rel_conj A (inv_mem g.2) h, fun h => by simpa [mul_assoc] using rel_conj A g.2 h⟩

theorem ind_conj (g : Z) : ind A P (g * z * g⁻¹) = ind A P z := by
  rw [ind_eq A (fun c : Z ⧸ A.group => g * c.out) (by simpa only [← smul_eq_mul, MulAction.Quotient.mk_smul_out] using MulAction.bijective g)]
  exact finsum_congr fun c => congrArg (value A P) (by group)

theorem ind_comap {Z' : Flow} (f : Z' →ₜ* Z) (onto pos z) : ind (A.comap f onto pos) P z = ind A P (f z) := by
  have eq (a b : Z') : (f a : Z ⧸ A.group) = f b ↔ (a : Z' ⧸ (A.comap f onto pos).group) = b := by simp [QuotientGroup.eq, Artin.mem_group]
  rw [ind_eq A (fun c : Z' ⧸ (A.comap f onto pos).group => f c.out) ⟨fun a b => by simp [eq],
    QuotientGroup.mk_surjective.forall.2 (onto.forall.2 fun a => ⟨a, by simp [eq]⟩)⟩]
  exact finsum_congr fun c => value_congr (A.comap f onto pos) (by simp)

theorem continuous_ind (h : Continuous P) : Continuous (ind A P) := by
  classical
  have := finite_cosets A.isOpen_group
  have k : Continuous fun z => if h : z ∈ A.group then P (hom A ⟨z, h⟩) else 0 := continuous_iff_continuousAt.2 fun z => by
    by_cases m : z ∈ A.group
    · refine (A.isOpen_group.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, m⟩)).1 (Continuous.continuousAt ?_)
      exact (h.comp (map_continuous (hom A))).congr fun z => by simp
    · exact EventuallyEq.continuousAt (y := 0) (eventually_of_mem ((A.group.isClosed_of_isOpen A.isOpen_group).compl_mem_nhds m) fun _ n => dite_eq_right n)
  exact continuous_finsum (fun c => k.comp (f := fun z => c.out⁻¹ * z * c.out) (by fun_prop)) (locallyFinite_of_finite _)

theorem ind_add (a : ℂ) : ind A (fun c => P c + a * Q c) z = ind A P z + a * ind A Q z := by
  have := finite_cosets A.isOpen_group; have := Fintype.ofFinite (Z ⧸ A.group)
  simp only [ind, Automorphic.ind, finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem le_ind (n : ∀ c, 0 ≤ (P c).re) (z) : 0 ≤ (ind A P z).re ∧ ∀ c, (z, c) ∈ A.rel → (P c).re ≤ (ind A P z).re := by
  have := finite_cosets A.isOpen_group; have := Fintype.ofFinite (Z ⧸ A.group)
  simp only [ind, Automorphic.ind, finsum_eq_sum_of_fintype, Complex.re_sum]
  refine ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [n], fun c r =>
    le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> simp [n]) (Finset.mem_univ ((1 : Z) : Z ⧸ A.group)))⟩
  obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul A.group 1
  have k : ((QuotientGroup.mk 1 : Z ⧸ A.group).out⁻¹ * z * (QuotientGroup.mk 1 : Z ⧸ A.group).out, c) ∈ A.rel := by
    simpa [e] using rel_conj A (inv_mem g.2) r
  rw [dite_eq_left (A.mem_group.2 ⟨_, k⟩), hom_eq A k]

theorem ind_of_top (top : A.group = ⊤) (r : (z, c) ∈ A.rel) : ind A P z = P c := by
  have : Subsingleton (Z ⧸ A.group) := top ▸ QuotientGroup.subsingleton_quotient_top
  have k (g : Z) : (g⁻¹ * z * g, c) ∈ A.rel := by simpa using rel_conj A (g := g⁻¹) (by simp [top]) r
  rw [ind, Automorphic.ind, finsum_eq_single _ (QuotientGroup.mk 1) fun _ n => (n (Subsingleton.elim ..)).elim,
    dite_eq_left (A.mem_group.2 ⟨_, k _⟩), hom_eq A (k _)]

namespace Adapted
variable {A} (h : Adapted A χ)
include h

theorem mul (k : Adapted A η) : Adapted A (χ * η) := fun t => by simp [h t, k t]
theorem inv : Adapted A χ⁻¹ := fun t => inv_eq_one.2 (h t)

theorem eq_zero (τ : ℝ) (e : ∀ c, χ c = normChar F τ c) : τ = 0 := by_contra fun n => by
  have : Circle.exp (τ * pos _) = 1 := (e _).symm.trans (h (Real.pi / τ))
  rw [pos_hom_real, mul_div_cancel₀ _ n] at this
  exact Circle.exp_pi_ne_one this

theorem exists_rep : ∃ σ : Zeros.URep Z, σ.char = ind A (χ ·) := by
  obtain ⟨σ, -, e, -⟩ := Automorphic.Curve.exists_induced A.isOpen_group
    ((algebraMap ℂ (Matrix Unit Unit ℂ)).toMonoidHom.comp (Circle.coeHom.comp (χ.comp (hom A)).1))
    ((continuous_algebraMap ..).comp (continuous_subtype_val.comp (χ.comp (hom A)).2))
    (fun g => by
      change algebraMap ℂ _ (χ (hom A g⁻¹)) = star (algebraMap ℂ (Matrix Unit Unit ℂ) (χ (hom A g)))
      rw [map_inv, map_inv, Circle.coe_inv_eq_conj, ← algebraMap_star_comm]; rfl)
    fun t => show algebraMap ℂ _ (χ (hom A _)) = 1 by simp [h t]
  refine ⟨σ, e.trans (congrArg _ (funext fun g => ?_))⟩
  change (algebraMap ℂ (Matrix Unit Unit ℂ) (χ (hom A g))).trace = _
  simp [Matrix.trace, Matrix.algebraMap_matrix_apply]

end Adapted
end SteinbergRankThree.Decomposition
