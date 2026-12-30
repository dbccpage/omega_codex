import Gln.GaussianModel.QuaternionForms.Disc.Comparison.Parameter
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.ChartRules
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.GreenMeasure
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.BorelProfiles

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter MulOpposite MeasureTheory
open PowerSeries (X C coeff)
open scoped PowerSeries ENNReal

variable {F D : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {U : Space F} {T : SeriesSpace F}

namespace Space.Basis

variable (B : U.Basis T) {f : (𝒪 F)⟦X⟧} (J : Jets U)

def vec : (𝒪 F)⟦X⟧ ≃+ (ℕ → 𝒪 F) where
  toFun f := Row.map (𝒪.ofConst F).toRingHom B.α (ser.symm f)
  invFun φ := ser (Row.map (𝒪.ofConst F).toRingHom B.α⁻¹.1 φ)
  left_inv _ := by simp [-Row.mul_apply, ← Row.mul_apply, ← map_mul]
  right_inv _ := by simp [-Row.mul_apply, ← Row.mul_apply, ← map_mul]
  map_add' := by simp

theorem vec_apply : B.vec f = Row.map (𝒪.ofConst F).toRingHom B.α (ser.symm f) := rfl
theorem vec_mul (a) : B.vec (f * C a) = op a • B.vec f := by rw [vec_apply, vec_apply, ← map_smul]; exact congrArg _ (ser.injective (by simp))

theorem on_vec {a g} (h : U.row a * B.α.1 = B.α.1 * toeplitzHom g) : U.on a (B.vec f) = B.vec ((𝒪.ofConst F).series g * f) := by
  rw [on_eq, vec_apply, ← Row.mul_apply, ← map_mul, h, map_mul, Row.mul_apply, vec_apply]
  exact congrArg _ (ser.injective (by simp [NHom.series_apply₁]))

def chart : Chart T U (.id F) where
  m := 1
  S := ⟨1, fun _ => B.α, fun _ => B.α⁻¹.1, by simp, by simp⟩
  apart := one_apart
  lies := (B.lies.mono (T.frames_zero_fst ▸ range_comp_subset_range (2 * ·) (T.frames 0))).of fun g e => Split.ext (smul_one g) (funext fun _ => e)
    (funext fun _ => by simp only [Split.smul_β, ← Ring.inverse_unit, smul_inverse, e])
  sites := B.sites.mono (T.frames_zero_fst ▸ range_comp_subset_range (2 * ·) (T.frames 0))
  const := U.on_const
  act h _ φ := by
    have := congrArg B.vec.symm (B.on_vec (f := B.vec.symm φ) (B.act (apart_of_frames h)))
    rwa [B.vec.apply_symm_apply, B.vec.symm_apply_apply] at this

def ker : RIdeal (𝒪 F)⟦X⟧ := .mk' {f | J.j (B.vec f) = 0} (by simp) (by simp +contextual) fun f h g => J.eq_zero fun N => by
  have x n : J.j (B.vec (X ^ n * f)) = 0 := by
    induction n with
    | zero => simpa
    | succ n i => simpa [B.on_vec B.var, pow_succ', mul_assoc] using J.ker_act B.apart _ i
  obtain ⟨n, t⟩ := ((Row.map (𝒪.ofConst F).toRingHom B.α * toeplitzHom f).eventually N).exists
  have e φ : (Row.map (𝒪.ofConst F).toRingHom B.α * toeplitzHom f) φ = B.vec (f * ser φ) := rfl
  refine ⟨_, t _ (sub_mem_tail (ser.symm g) n), ?_⟩
  simp only [map_sub, map_sum, map_smul]
  simp [-Row.mul_apply, e, (PowerSeries.commute_X_pow f _).eq, x]

theorem mem_ker : f ∈ B.ker J ↔ B.vec f ∈ J.ker := .rfl

theorem ker_eq : J.ker = B.chart.ker (B.ker J) := Set.ext fun φ => by
  rw [SetLike.mem_coe, Chart.ker, Split.mem_pull, show RIdeal.push (Point.id F).hom.series (B.ker J) = B.ker J from push_id _]
  exact Iff.trans (by simp [mem_ker]) (forall_const (Fin 1) (b := B.vec.symm φ ∈ B.ker J)).symm

theorem isKernel : T.IsKernel (B.ker J) := by
  have k {g : 𝔖} (e : g • (U.sites, B.α.1) = (U.sites, B.α.1)) {f} (m : f ∈ B.ker J) : g • f ∈ B.ker J := by
    have := J.ker_copy congr($e.1) _ m
    rwa [vec_apply, ← Row.smul_apply_smul, Row.smul_map, show g • B.α.1 = _ from congr($e.2)] at this
  obtain ⟨s, e⟩ := J.exists_section
  have : IsLat (𝒪 F) J.j.range := .of_split J.j.range.subtype (J.j.rangeRestrict ∘ₗ s) fun ⟨_, φ, r⟩ => Subtype.ext (by simp [← r, e])
  refine T.isKernel_of_surjective ((lies_pair B.sites B.lies).of fun g e => ?_) (fun a h f m => ?_)
    (J.j.rangeRestrict.toAddMonoidHom.comp B.vec) (by simp [vec_mul]) (J.j.surjective_rangeRestrict.comp B.vec.surjective) fun _ => Submodule.coe_eq_zero (x := J.j.rangeRestrict _)
  · exact le_antisymm (RIdeal.copy_le.2 fun _ => k e) fun _ => k (inv_smul_eq_iff.2 e.symm)
  · rw [mem_ker, T.actOver_apply, ← B.on_vec (B.act h)]; exact J.ker_act (B.sites.of_frame h) _ m

end Space.Basis

variable [VComplete F] {S : Scaling F D}

theorem Disc.exists_matches (Δ : Disc S) : ∃ Δ' : QuaternionForms.Disc S, Δ.Matches Δ' (.id F) 1 := by
  obtain ⟨T, ⟨B⟩⟩ := Δ.T.exists_basis
  have d : (Point.id F).depth = 1 := NHom.depth_id
  have d' := d.trans_ne one_ne_zero
  have w : B.chart.weight = 1 := by simp [Chart.weight, Space.Basis.chart]
  have : NeZero B.chart.m := ⟨one_ne_zero⟩
  have u i : (B.chart.copy i).e = 1 := (congrArg _ (smul_one _)).trans (map_one (𝒪.ofConst F))
  have n : (0 : Fin 2) ≠ 1 := by simp
  have k (P : Profile D) := B.isKernel (Δ.jets P)
  refine ⟨⟨⟨T, fun P => B.ker (Δ.jets P), k, fun P b h => ?_, fun P Q l f m => ?_, fun τ P => (RIdeal.push_le _).2 fun f m => ?_, fun P => ?_,
    fun {C C' P} A h => ?_⟩, Δ.residue⟩, surjective_id, d', fun _ _ => rfl, B.chart, by simp [w], fun P => by simpa using B.ker_eq _⟩
  · obtain ⟨a, m⟩ := B.chart.exists_expr b
    obtain ⟨g, e⟩ := exists_fresh_eq (T.frames 0) 0 b
    rw [e] at m
    have := Δ.measure (isProfile P) a
    rw [B.ker_eq, B.chart.len_eq bijective_id d' (k P) m, w, d, one_mul, one_mul, len_pair_copy (k P) (h.symm.apply 0).symm m.apart] at this
    rw [this, P.lintegral_measure]
    refine lintegral_congr fun σ => ?_
    rw [m.value (p := S.move σ (.id F)) (q := .id F) (.id _) (fun _ => rfl) fun _ => rfl]; simp
  · have := Δ.ker_max (isProfile P) (isProfile Q)
    rw [sup_eq_right.2 (show ⇑P ≤ Q from l)] at this
    exact (this.le m).1
  · refine (Δ.ker_shift (isProfile P) τ).le ⟨_, m, (Row.map_apply _ (S.int τ).toRingHom).symm.trans ?_⟩
    rw [Row.map_map, show (S.int τ).toRingHom.comp _ = (𝒪.ofConst F).toRingHom from RingHom.ext (S.int_const τ)]; rfl
  · refine (k _).levelClosed_ideal (by simp) _ ((included_vecs₂ n).1 ?_)
    rw [← flip_vecs₂ 1 0 (T.ideal _ 1 _)]
    refine (B.chart.corr_copy_subst_ker n (k P)).included' (B.chart.corr_copy_subst_ker n.symm (k _)).flip (u _) (u _) ?_
    rw [← B.ker_eq, ← B.ker_eq, show ⇑P.adj = adjointProfile P from funext fun _ => P.adj_apply]
    exact (Δ.symmetry (perm_apart n B.chart.sites B.chart.sites) (isProfile P)).1
  · refine (k _).levelClosed_sup (k _) n (by simp) (w := .pt (.id F)) d' (by simp) _ ((included_vecs₂ n).1 ?_)
    have t := B.chart.corr_copy_tensor_ker d' n isKernel_top (k (A + C'))
    rw [T.ideal_top, top_inf_eq, Chart.ker_top] at t
    rw [vecs₂_sup n]
    refine (B.chart.corr_copy_tensor_ker d' n (k P) (k A)).included' ((B.chart.corr_copy_subst_ker n (k C)).union t) (u _) (u _) ?_
    simp only [← B.ker_eq]
    exact Δ.binomial (perm_apart n B.chart.sites B.chart.sites) (isProfile A) (isProfile C) (isProfile C') (isProfile P) (inside_of_fits h)

end QuaternionForms.DiscComparison
