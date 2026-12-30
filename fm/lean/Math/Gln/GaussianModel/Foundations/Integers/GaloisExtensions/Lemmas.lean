import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Galois.Quotient
import Gln.GaussianModel.Foundations.Galois.Label.DirectIntegral

noncomputable section
namespace GaussianFoundations.Integers.Twist
open Lin.Sub Filter Topology Galois MeasureTheory
variable {M Ω Ω' : Lin} [Tensor M] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {K F N : SubField Ω} {ε : ℝ}

def closureField (P : Class Ω) (h : ∀ {ι : Type} [Finite ι] (g) {X : Ω.Sub ι}, P X → P (perm g X)) : SubField Ω :=
  ⟨P.closure, P.closed_closure, fun g _ x => map_mem_closure (perm g).continuous x fun _ => h g⟩

variable [Complete Ω]

def inverse (σ : PartialFieldEmb F Ω') : PartialFieldEmb σ.range Ω := ⟨σ.symm, by
  rintro _ _ g _ ⟨X, x, rfl⟩
  change σ.symm (perm g (σ X)) = perm g (σ.symm (σ X))
  rw [← σ.map_perm g x, σ.symm_apply_apply x, σ.symm_apply_apply (F.perm_mem g x)]⟩

theorem inverse_apply (σ : PartialFieldEmb F Ω') {X : Ω.Sub ι} (x : F X) : inverse σ (σ X) = X := σ.symm_apply_apply x

theorem rich_of_rich_range (σ : PartialFieldEmb F Ω') (h : σ.range.Rich) : F.Rich := by
  have e : SubField.image σ.toSitedFieldEmbedding ⊤ = σ.range := SubField.ext fun _ _ Y =>
    ⟨fun ⟨X, _, e⟩ => ⟨_, F.incl_mem X, e⟩, fun ⟨X, x, e⟩ => by obtain ⟨X, rfl⟩ := F.exists_incl x; exact ⟨X, trivial, e⟩⟩
  exact F.range_incl ▸ (SubField.Rich.of_image σ.toSitedFieldEmbedding (e ▸ h)).image F.incl

section
variable [Theory] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

theorem exists_lie_near (E : GalExt K N G) (r : K.Rich) {B : Ω.Sub ι} (b : N B) (hε : 0 < ε) :
    ∃ (H : Type) (_ : Group H) (_ : MetricSpace H) (_ : IsTopologicalGroup H) (_ : CompactSpace H) (π : G →* H) (F : SubField Ω)
      (E' : GalExt K F H), NoSmallSubgroups H ∧ Function.Surjective π ∧
        (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F X ↔ N X ∧ ∀ g, π g = 1 → E g X = X) ∧
        (∀ {ι : Type} [Finite ι] (g) {X : Ω.Sub ι}, F X → E' (π g) X = E g X) ∧ ∃ A, F A ∧ dist B A < ε := by
  have f := (Theory.out Ω).facts E r
  have near : ∀ᶠ g in 𝓝 1, dist B (E g B) < ε / 3 :=
    ((continuous_const.dist (E.continuous b)).tendsto 1).eventually_lt_const (by simpa [E.one_apply b])
  obtain ⟨H, _, _, _, -, -, π, lie, c, s, small⟩ := Theory.exists_lie G near
  obtain ⟨F, E', m, e⟩ := f.quotient π c s
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c).isCompact
  let E₁ : GalExt F N π.ker := ⟨fun g => E g, fun _ => E.mem _, E.one_apply, fun _ _ => E.mul_apply _ _,
    fun h => (E.continuous h).comp continuous_subtype_val, fun g h => Subtype.ext (E.faithful g h), by simp [m]⟩
  obtain ⟨A, a, d⟩ := ((Theory.out Ω).facts E₁ ⟨r.packings.mono E'.le, (f.swaps le_rfl r.swaps).mono E'.le E₁.le⟩).near_fixed b
    fun g => (small g g.2).le
  exact ⟨H, _, _, inferInstance, s.compactSpace c, π, F, E', lie, s, m, e, A, a, by linarith⟩

end

variable {T : Type} [MeasurableSpace T] {u : Label M T} {A : T → M.Sub ι}

def mix (u : Label M T) (A : T → M.Sub ι) (σ τ : SitedFieldEmbedding M Ω) : Ω.Sub ι := (u.image τ.toEmb).integral fun t => σ (A t)

omit [Complete Ω] in
theorem hasIntegral_mix (h : u.Integrand A) (σ τ : SitedFieldEmbedding M Ω) : (u.image τ.toEmb).HasIntegral (fun t => σ (A t)) (mix u A σ τ) :=
  ⟨⟨σ.continuous.comp_stronglyMeasurable h.measurable, fun t V => (h.apart t V).imp fun _ o => ⟨σ.on o.1, τ.on o.2⟩⟩, rfl⟩

theorem exists_riemann (h : u.Integrand A) (hε : 0 < ε) : ∃ (s : Finset (M.Sub ι)) (U : M.Sub ι → M.Sub ι),
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (σ τ : SitedFieldEmbedding M Ω), dist (mix u A σ τ) (s.sup fun B => σ B ⊓ τ (U B)) < ε := by
  obtain ⟨C, r, l⟩ := h.exists_approx
  obtain ⟨n, d⟩ := ((tendsto_integral_dist u.law (fun _ => h.measurable) (fun n => (C n).stronglyMeasurable)
    (fun _ => tendsto_const_nhds) l).eventually_lt_const (u := ε) (by simpa)).exists
  refine ⟨(C n).range, fun B => (u (C n ⁻¹' {B})).pow ι, fun σ τ => ?_⟩
  have i t V : Indep (σ (C n t)) (u.image τ.toEmb V) := (h.of_range (r n) t V).imp fun _ o => ⟨σ.on o.1, τ.on o.2⟩
  have := (hasIntegral_mix h σ τ).dist_sum (C := (C n).map (σ ·)) i
  rw [Label.sum_map _ _ _ fun t => Label.inv_of_indep (i t)] at this
  exact lt_of_eq_of_lt (by simpa [mix] using this) d

theorem mix_mem (h : u.Integrand A) {σ τ : SitedFieldEmbedding M Ω} (s : ∀ X : M.Sub ι, F (σ X)) (t : ∀ X : M.Sub ι, F (τ X)) : F (mix u A σ τ) :=
  F.closed.of_dist fun _ hε => let ⟨_, _, d⟩ := exists_riemann h hε; ⟨_, F.finsetSup fun _ _ => F.inf (s _) (t _), d σ τ⟩

theorem map_mix [Complete Ω'] (h : u.Integrand A) (j : PartialFieldEmb F Ω') {σ τ : SitedFieldEmbedding M Ω} {σ' τ' : SitedFieldEmbedding M Ω'}
    (s : ∀ X : M.Sub ι, F (σ X) ∧ j (σ X) = σ' X) (t : ∀ X : M.Sub ι, F (τ X) ∧ j (τ X) = τ' X) : j (mix u A σ τ) = mix u A σ' τ' := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨r, U, d⟩ := exists_riemann h (half_pos hε)
  have m B (_ : B ∈ r) := F.inf (s B).1 (t (U B)).1
  have e := j.dist_eq (mix_mem h (s · |>.1) (t · |>.1)) (F.finsetSup m)
  rw [j.map_finsetSup m] at e
  simp only [j.map_inf (s _).1 (t _).1, (s _).2, (t _).2] at e
  linarith [d σ τ, d σ' τ', dist_triangle_right (j (mix u A σ τ)) (mix u A σ' τ') (r.sup fun B => σ' B ⊓ τ' (U B))]

end GaussianFoundations.Integers.Twist
