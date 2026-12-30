import Gln.GaussianModel.SteinbergForms.Cycles.Ultrapowers
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Polynomial

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory SteinbergForms.Cycle
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P I ι κ n : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Finite n] {S : Variety Ω G P}
  {E : I → Lin} [∀ i, Tensor (E i)] [∀ i, Complete (E i)] {Z : I → Type} [∀ i, MulAction G (Z i)] {𝒰 : Ultrafilter I} {V : ∀ i, Variety (E i) G (Z i)}
  {V' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, Z i)} {K : ∀ i, (V i).Ground} {K' : V'.Ground} {π : ι → κ} {C : ℝ}
set_option linter.unusedSectionVars false

theorem Frame.IsLim.translate_of_tendsto {T : ∀ i, Frame (E i) G (Z i)} {U : Frame (FieldUltraproduct 𝒰 E) G _} (h : IsLim 1 T U) {g : I → G} {g'} (t : Tendsto g 𝒰 (𝓝 g')) :
    IsLim 1 (fun i => (T i).translate (g i)) (U.translate g') := ⟨h.width, h.sites, h.space, fun x ψ => by
  have a := h.hasLim_K x fun _ => g' • ψ; have b := h.hasLim_K x (g · • ψ)
  simp only [translate_K, h.K, Pi.one_apply, Cell.one_scale]
  refine (eq_of_dist_eq_zero (tendsto_nhds_unique (Lim.dist ⟨b, rfl⟩ ⟨a, rfl⟩) (squeeze_zero (fun _ => dist_nonneg) (fun i => dist_K_le ..) ?_))).symm
  simpa using h.tendsto_unit.mul ((ψ.tendsto_areaDist_translate g').comp t)⟩

theorem Variety.continuous_D [IsRich Ω] (S : Variety Ω G P) {T T' ψ} (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites) :
    Continuous fun g => (T.translate g).D T' ψ := continuous_iff_seqContinuous.2 fun g g' t => (tendsto_iff_ultrafilter ..).2 fun 𝒰 l => by
  obtain ⟨W⟩ : Nonempty (S.ground.Power 𝒰) := inferInstance
  have h := (W.frame f.mem).translate_of_tendsto (t.mono_left l)
  have := h.hasLim_D (W.frame f'.mem) fun _ => ψ
  refine (ultralimit_eq_diagonal_iff (X := fun i => (T.translate (g i)).D T' ψ)).1 ?_
  rw [← W.emb_eq, ← W.ext.D_eq (S.translate_mem f.mem g') f'.mem d, W.ext.frame_translate f.mem]
  exact (W.isLim.D_eq (fun _ => S.translate_mem f.mem _) (fun _ => f'.mem) h (W.frame f'.mem) (by simpa [W.ext.sites_eq, f.mem, f'.mem])
    ((W.ext.fits f).translate _) (W.ext.fits f')).symm

namespace Cycle

theorem Term.IsLim.number_of_tendsto {Y : ∀ i, Term (E i) G (Z i) ι n} {Y'} (h : IsLim K Y Y') (k : Variety.Ground.IsLim K K') {M M'} (m : Tuple.IsLim K M M')
    (j : Y'.Joins V' M' π) {g : I → ι → G} {g'} (t : Tendsto g 𝒰 (𝓝 g')) : Tendsto (fun i => (Y i).number (M i) π (g i)) 𝒰 (𝓝 (Y'.number M' π g')) := by
  have s := h.stop.tuple
  have l : Lim (fun i => (Y i).edgeDiagonal (M i) π (g i)) (Y'.edgeDiagonal M' π g') := .finsetSup (fun a =>
    have f := (m.frame (π a)).translate_of_tendsto (tendsto_pi_nhds.1 t a).inv
    (s.space.inf m.space).inf ⟨f.hasLim_D (s.frame a) _, by
      simp only [h.stop.cell]
      exact (k.D_eq (fun i => (K i).translate_mem (m.mem i _) _) (s.mem · a) f (s.frame a)
        (j.disjoint.symm.mono (M'.subset_sites _) (Y'.subset_sites a)) ((j.fits' a).translate _) (j.fits a)).symm⟩) _
  exact ((h.top.inf m.space.pow).exc ((h.rel.inf m.space.pow).sup (h.top.inf l.pow))).div m.unit M'.unit_pos.ne'

theorem Term.continuous_number [IsRich Ω] {Y : Term Ω G P ι n} {M} (j : Y.Joins S M π) : Continuous (Y.number M π) := by
  have t : Continuous (Y.edgeDiagonal M π) := by
    unfold Stop.edgeDiagonal
    refine .finset_sup_apply fun a _ => continuous_const.inf ?_
    exact (S.continuous_D (j.fits' a) (j.fits a) (j.disjoint.symm.mono (M.subset_sites _) (Y.subset_sites a))).comp (continuous_apply a).inv
  unfold number null; fun_prop

theorem Term.abs_number_le (Y : Term Ω G P ι n) (M π g) : |Y.number (κ := κ) M π g| ≤ Nat.card n / M.unit := by
  rw [number, abs_of_nonneg (div_nonneg (exc_nonneg ..) M.unit_pos.le)]
  exact div_le_div_of_nonneg_right ((excess_le_rk₂ ..).trans (rk_le_card _)) M.unit_pos.le

theorem exists_weights (σ : Type) [Fintype σ] (m : ℕ) (w : ℝ) : ∃ (N : ℕ) (c : Fin N → ℝ), ∀ p : MvPolynomial σ ℝ, (∀ k, p.degreeOf k ≤ m) →
    ∀ x, ∑ j, c j * p.eval (fun s => x s + (w + j.1)) = p.eval x := by
  let N := Fintype.card σ * m
  refine ⟨N + 1, fun j => (Lagrange.basis .univ (fun j : Fin (N + 1) => w + j.1) j).eval 0, fun p h x => ?_⟩
  let q := MvPolynomial.aeval (fun s => Polynomial.C (x s) + .X) p
  have e (t) : q.eval t = p.eval fun s => x s + t := by simp only [q]; clear h q; induction p using MvPolynomial.induction_on <;> simp [*]
  have d : q.natDegree ≤ N * 1 := MvPolynomial.aeval_natDegree_le p (Finset.sup_le fun s k => by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact Finset.sum_le_card_nsmul _ _ m fun i _ => MvPolynomial.degreeOf_le_iff.1 (h i) s k) _ (by simp)
  have := congr(Polynomial.eval 0 $(Lagrange.eq_interpolate (f := q) (s := .univ) (v := fun j : Fin (N + 1) => w + j.1) (fun _ _ _ _ => by simp [Fin.ext_iff])
    (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by simp; omega)))))
  simpa [Polynomial.eval_finsetSum, e, mul_comm] using this.symm

theorem tendsto_integral {e f' : (κ → G) → ℝ} {f : I → (κ → G) → ℝ} (i : Integrable e) (c : Continuous f') (b : ∀ g, |f' g| ≤ C)
    (h : ∀ᶠ i in 𝒰, Continuous (f i) ∧ ∀ g, |f i g| ≤ C) (t : ∀ g g', Tendsto g 𝒰 (𝓝 g') → Tendsto (fun i => f i (g i)) 𝒰 (𝓝 (f' g'))) :
    Tendsto (fun i => ∫ g, e g * f i g) 𝒰 (𝓝 (∫ g, e g * f' g)) := by
  have u (k : ℕ) : ∀ᶠ i in 𝒰, ∀ g ∈ insert 1 (compactCovering (κ → G) k), dist (f i g) (f' g) < 1 / (k + 1) := by
    have (i : I) : ∃ x ∈ insert 1 (compactCovering (κ → G) k), dist (f i x) (f' x) < 1 / (k + 1) →
        ∀ g ∈ insert 1 (compactCovering (κ → G) k), dist (f i g) (f' g) < 1 / (k + 1) := by
      by_contra! z; obtain ⟨g, m, l⟩ := (z 1 (.inl rfl)).2; exact l.not_gt (z g m).1
    choose g m l using this
    obtain ⟨g', -, z⟩ := ((isCompact_compactCovering (κ → G) k).insert 1).ultrafilter_le_nhds (𝒰.map g) (tendsto_principal.2 (.of_forall m))
    exact (((t g g' z).dist ((c.tendsto _).comp z)).eventually_lt_const (by rw [dist_self]; positivity)).mono l
  refine tendsto_def.2 fun s m => by_contra fun z => ?_
  choose j a k l using fun k => ((𝒰.eventually_not.2 z).and (h.and (u k))).exists
  refine ((tendsto_integral_of_dominated_convergence (F := fun k g => e g * f (j k) g) _ (fun n => i.1.mul (k n).1.aestronglyMeasurable) (i.norm.mul_const C)
    (fun n => .of_forall fun g => by rw [norm_mul]; gcongr; exact (k n).2 g) (.of_forall fun g => .const_mul _ ?_)).eventually_mem m).exists.elim a
  obtain ⟨r, x⟩ := exists_mem_compactCovering g
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((eventually_ge_atTop r).mono fun n y => (l n g (.inr (compactCovering_subset _ y x))).le) tendsto_one_div_add_atTop_nhds_zero_nat)

theorem Stop.IsLim.joins {T : ∀ i, Stop (E i) G (Z i) ι} {T'} (h : IsLim K T T') (k : Variety.Ground.IsLim K K') {M M'} (m : Tuple.IsLim K M M')
    (j : T'.Joins V' M' π) (i) : (T i).Joins (V i) (M i) π := by
  refine ⟨j.disjoint.mono (h.tuple.sites i) (m.sites i), fun a => ⟨(K i).subset (h.tuple.mem i a), ?_, ?_⟩, fun a => ⟨(K i).subset (m.mem i _), ?_, ?_⟩⟩ <;>
    simp only [h.cell, k.nhd_eq, k.bound_eq, h.tuple.width, m.width]
  exacts [(j.fits a).small, (j.fits a).wide, (j.fits a).small, (j.fits' a).wide]

theorem Term.IsLim.integral [∀ i, IsRich (E i)] {Y : ∀ i, Term (E i) G (Z i) ι n} {Y'} (h : IsLim K Y Y') (k : Variety.Ground.IsLim K K') {M M'}
    (m : Tuple.IsLim K M M') (j : Y'.Joins V' M' π) {e : (κ → G) → ℝ} (i : Integrable e) {s : (κ → G) → ι → G} (c : Continuous s) :
    Tendsto (fun i => ∫ g, e g * (Y i).number (M i) π (s g)) 𝒰 (𝓝 (∫ g, e g * Y'.number M' π (s g))) :=
  tendsto_integral i ((continuous_number j).comp c) (fun _ => (abs_number_le ..).trans (lt_add_one _).le)
    ((((tendsto_const_nhds (x := (Nat.card n : ℝ))).div m.unit M'.unit_pos.ne').eventually_le_const (lt_add_one _)).mono fun i l =>
      ⟨(continuous_number (h.stop.joins k m j i)).comp c, fun _ => (abs_number_le ..).trans l⟩) fun _ _ t => h.number_of_tendsto k m j ((c.tendsto _).comp t)

def roots (σ : κ ⊕ κ ≃ ι) (i : ι) : κ := (σ.symm i).elim id id
def shifts (σ : κ ⊕ κ ≃ ι) (g : κ → G) (i : ι) : G := (σ.symm i).elim 1 g

theorem continuous_shifts (σ : κ ⊕ κ ≃ ι) : Continuous (shifts (G := G) σ) := continuous_pi fun i => by
  unfold shifts; cases σ.symm i; exacts [continuous_const, continuous_apply _]

structure IsNice (f : (ι → κ) → (ι → G) → ℝ) (C : ℝ) : Prop where
  continuous : ∀ π, Continuous (f π)
  le : ∀ π g, |f π g| ≤ C

variable (e : G → ℝ) (c : (κ ⊕ κ ≃ ι) → ℝ) {f f' : (ι → κ) → (ι → G) → ℝ}

open Classical in
def matched (f : (ι → κ) → (ι → G) → ℝ) : ℝ := ∑ σ, c σ * ∫ g : κ → G, (∏ k, e (g k)) * f (roots σ) (shifts σ g)
open Classical in
def mass : ℝ := ∑ σ, |c σ| * ∫ g : κ → G, |∏ k, e (g k)|

variable {e c}

theorem Term.isNice [IsRich Ω] {Y : Term Ω G P ι n} {M : Tuple Ω G P κ} (j : ∀ π, Y.Joins S M π) : IsNice (Y.number M) (Nat.card n / M.unit) :=
  ⟨fun π => continuous_number (j π), Y.abs_number_le M⟩

theorem matched_mul (a : ℝ) : matched e c (a * f · ·) = a * matched e c f := by
  simp only [matched, Finset.mul_sum, mul_left_comm _ a, integral_const_mul]

variable (i : Integrable e)
include i

theorem integrable_prod : Integrable fun g : κ → G => ∏ k, e (g k) := Integrable.fintype_prod fun _ => i

theorem IsNice.integrable (h : IsNice f C) (σ) : Integrable fun g : κ → G => (∏ k, e (g k)) * f (roots σ) (shifts σ g) :=
  (integrable_prod i).mul_bdd ((h.continuous _).comp (continuous_shifts σ)).aestronglyMeasurable (.of_forall fun _ => h.le ..)

theorem matched_sum {J : Type} {s : Finset J} (a : J → ℝ) {f : J → (ι → κ) → (ι → G) → ℝ} {C : J → ℝ} (h : ∀ j, IsNice (f j) (C j)) :
    matched e c (fun π g => ∑ j ∈ s, a j * f j π g) = ∑ j ∈ s, a j * matched e c (f j) := by
  simp only [matched, Finset.mul_sum, mul_left_comm _ (a _), integral_finsetSum _ fun j _ => ((h j).integrable i _).const_mul (a j), integral_const_mul]
  exact Finset.sum_comm

theorem abs_matched_sub (h : IsNice f C) {C' δ} (h' : IsNice f' C') (l : ∀ π g, |f π g - f' π g| ≤ δ) : |matched e c f - matched e c f'| ≤ mass e c * δ := by
  rw [matched, matched, mass, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc, ← integral_sub (h.integrable i σ) (h'.integrable i σ), ← integral_mul_const]; gcongr
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((integrable_prod i).abs.mul_const δ) (.of_forall fun g => by rw [← mul_sub, Real.norm_eq_abs, abs_mul]; gcongr; apply l)

theorem Term.IsLim.matched [∀ i, IsRich (E i)] {Y : ∀ i, Term (E i) G (Z i) ι n} {Y'} (h : IsLim K Y Y') (k : Variety.Ground.IsLim K K') {M M'}
    (m : Tuple.IsLim K M M') (j : ∀ π : ι → κ, Y'.Joins V' M' π) : Tendsto (fun i => matched e c ((Y i).number (M i))) 𝒰 (𝓝 (matched e c (Y'.number M'))) :=
  tendsto_finsetSum _ fun σ _ => (h.integral k m (j _) (integrable_prod i) (continuous_shifts σ)).const_mul _

end Cycle
end SteinbergForms
