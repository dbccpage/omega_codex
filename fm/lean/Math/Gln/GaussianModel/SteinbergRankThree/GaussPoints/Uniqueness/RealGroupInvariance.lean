import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.DominantType
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Kuranishi
import Gln.GaussianModel.SteinbergRankThree.Frames.HaarMeasure

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal
open Fibre

variable [Datum] {N : ℕ} {W O : Set ArchimedeanGroup₂}

abbrev levelSet (N : ℕ) : Set Gt := G.toGt '' G.level N

def nearLevel (W : Set ArchimedeanGroup₂) (N : ℕ) : Set Gt := Set.image2 (fun r u => G.toGt (G.real r * u)) W (G.level N)

theorem isCompact_levelSet : IsCompact (levelSet N) := G.isCompact_level.image G.isOpenEmbedding_toGt.continuous

theorem isCompact_nearLevel (c : IsCompact W) : IsCompact (nearLevel W N) := by
  rw [nearLevel, ← Set.image_prod]; exact (c.prod G.isCompact_level).image (G.isOpenEmbedding_toGt.continuous.comp (by fun_prop))

theorem commute_real {u : G} (m : u ∈ G.level N) (r) : Commute u (G.real r) :=
  mul_inv_eq_iff_eq_mul.1 (by simp [G.conj_real, G.realPart_of_level m])

theorem exists_generators (o : O ∈ 𝓝 1) : ∃ s : Finset ArchimedeanGroup₂, ↑s ⊆ O ∧ ∃ W ∈ 𝓝 (1 : ArchimedeanGroup₂), IsCompact W ∧ ∀ (N) (S : Subgroup G), IsClosed (S : Set G) →
    (∀ h ∈ s, ∃ w ∈ W, ∃ w' ∈ W, ∃ u ∈ G.level N, G.real (w⁻¹ * w' * h) * u ∈ S) → ∀ r, G.real r ∈ S := by
  obtain ⟨s, sub, W₀, m, top⟩ := ArchimedeanGroup₂.exists_generators o
  have : ∀ᶠ p : ArchimedeanGroup₂ × ArchimedeanGroup₂ in 𝓝 1 ×ˢ 𝓝 1, ∀ h ∈ s, h⁻¹ * (p.1⁻¹ * p.2 * h) ∈ W₀ := s.eventually_all.2 fun h _ => by
    rw [← nhds_prod_eq]; exact Continuous.tendsto' (f := fun p : ArchimedeanGroup₂ × ArchimedeanGroup₂ => h⁻¹ * (p.1⁻¹ * p.2 * h)) (by fun_prop) _ _ (by simp) m
  have _ : LocallyCompactSpace ArchimedeanGroup₂ := (IsClosedEmbedding.locallyCompactSpace
    (Function.LeftInverse.isClosedEmbedding G.realPart_real G.continuous_realPart G.continuous_real))
  obtain ⟨W, ⟨m, c⟩, small⟩ := (compact_basis_nhds (1 : ArchimedeanGroup₂)).prod_self.eventually_iff.1 this
  refine ⟨s, sub, W, m, c, fun N S closed near r => ?_⟩
  let T (N) : Subgroup ArchimedeanGroup₂ :=
    { carrier := {r | ∃ u ∈ G.level N, G.real r * u ∈ S}
      one_mem' := ⟨1, one_mem _, by simp⟩
      mul_mem' := fun {a b} ⟨u, m, x⟩ ⟨v, n, y⟩ => ⟨u * v, mul_mem m n, by rw [map_mul, ← (commute_real m b).mul_mul_mul_comm]; exact mul_mem x y⟩
      inv_mem' := fun {a} ⟨u, m, x⟩ => ⟨u⁻¹, inv_mem m, by rw [map_inv, ← mul_inv_rev, commute_real m]; exact inv_mem x⟩ }
  have cl (N) : IsClosed (T N : Set ArchimedeanGroup₂) := by
    convert (closed.mul_right_of_isCompact (G.isCompact_level (N := N))).preimage G.continuous_real using 1
    exact Set.ext fun r => ⟨fun ⟨u, m, x⟩ => ⟨_, x, u⁻¹, inv_mem m, by simp⟩, fun ⟨g, x, u, m, e⟩ => ⟨u⁻¹, inv_mem m, by simpa [← e]⟩⟩
  have all := top (T N) (cl N) fun h m => let ⟨w, a, w', b, x⟩ := near h m; ⟨_, x, @small (w, w') ⟨a, b⟩ h m⟩
  choose u mem fix using (Subgroup.eq_top_iff' _).1 all
  have deep {M} (z : M ≠ 0) : T M = ⊤ := by
    suffices (T M : Set ArchimedeanGroup₂) ∈ 𝓝 1 by
      obtain ⟨s, sub, W, m, top⟩ := ArchimedeanGroup₂.exists_generators this
      exact top _ (cl M) fun g h => ⟨g, sub h, by simpa using mem_of_mem_nhds m⟩
    refine mem_iff_ultrafilter.2 fun 𝒰 le => ?_
    obtain ⟨v, m, lim⟩ := (G.isCompact_level (N := N)).ultrafilter_le_nhds' (𝒰.map u) (Ultrafilter.mem_map.2 (univ_mem' mem))
    replace lim : Tendsto u 𝒰 (𝓝 v) := lim
    have : v ∈ S := by simpa using closed.mem_of_tendsto (((G.continuous_real.tendsto 1).mono_left le).mul lim) (.of_forall fix)
    filter_upwards [(show Tendsto (u · * v⁻¹) 𝒰 (𝓝 1) by simpa using lim.mul_const v⁻¹).eventually (G.eventually_level z)] with r h
    rw [G.realPart_of_level (mul_mem (mem r) (inv_mem m))] at h
    exact ⟨u r * v⁻¹, by simpa using h, mul_assoc (G.real r) .. ▸ mul_mem (fix r) (inv_mem this)⟩
  refine closed.closure_subset (mem_closure_iff_nhds.2 fun V m => ?_)
  obtain ⟨M, z, sub⟩ := G.exists_level_subset (Continuous.tendsto' (f := (G.real r * ·)) (by fun_prop) 1 _ (mul_one _) m)
  obtain ⟨u, m, x⟩ := (deep z).ge (Subgroup.mem_top r)
  exact ⟨_, sub m, x⟩

section
variable {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {B : Fibre V.const} (ρ : Translations V.const Gt) (A : F.Sub Unit) (δ : ℝ) (N) (ζ : B.Pt)

structure IsUnique : Prop where
  gauss : IsGauss ρ A δ (levelSet N) ζ
  real (r) : ρ.onType (G.toGt (G.real r)) ζ.type = ζ.type
  dominant : Dominant A δ {ζ.type}
  maximal {z : B.Pt} : ζ.type ≤ z.type → z.type = ζ.type

variable {ρ A δ N ζ} in
theorem IsUnique.exists_tendsto (h : IsUnique N ρ A δ ζ) {𝒰 : Ultrafilter B.Rat} (s : Steady (𝒰 : Filter B.Rat) A δ) :
    ∃ u ∈ G.level N, Tendsto Rat.type 𝒰 (𝓝 (ρ.onType (G.toGt u) ζ.type)) := by
  obtain ⟨z, t⟩ := exists_tendsto_type 𝒰 Rat.toPt
  obtain ⟨_, ⟨u, m, rfl⟩, e⟩ := h.dominant.mem_orbit h.gauss isCompact_levelSet s t
  exact ⟨u, m, by simp only at e; rwa [e]⟩

end

theorem exists_isUnique (o : O ∈ 𝓝 1) : ∃ W ∈ 𝓝 (1 : ArchimedeanGroup₂), ∀ {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {M : Multiplicity V} {B : Fibre V.const}
    {ρ : Translations V.const Gt} {𝒰 : Ultrafilter B.Rat} {A δ δ₀ N O'}, M.HasCells → B.HasPackings → 0 < δ₀ → δ₀ < δ → δ < exc ⊤ A →
    IsCompact O' → O' ⊆ nearLevel .univ N → (∀ u ∈ levelSet N, ρ.toAction u A = A) → (∀ h ∈ O, exc A (ρ.toAction (G.toGt (G.real h)) A) ≤ δ) →
    (∀ h ∈ O, ∀ y : B.Rat, ∀ u ∈ O', exc (y.x A) (y.x (ρ.toAction (u * (G.toGt (G.real h))⁻¹) A)) ≤ 2 * δ₀ → u * (G.toGt (G.real h))⁻¹ ∈ nearLevel W N) →
    Steady (𝒰 : Filter B.Rat) A (2 * δ) → Single ρ (𝒰 : Filter B.Rat) A (2 * δ) O' → M.Sharp (𝒰 : Filter B.Rat) A δ₀ → ∃ ζ : B.Pt, IsUnique N ρ A δ ζ := by
  obtain ⟨s, sub, W, m, c, top⟩ := exists_generators o
  refine ⟨W, m, @fun F _ _ V M B ρ 𝒰 A δ δ₀ N O' cells pk p lt rank compact inside fix small free steady single sharp => ?_⟩
  obtain ⟨ζ, lim⟩ := exists_tendsto_type 𝒰 Rat.toPt
  have tends {h} (m : h ∈ O) : Tends ((𝒰 : Filter B.Rat).map (·.move ρ (G.toGt (G.real h)))) A δ₀ (ρ.orbit (nearLevel W N) (ζ.move ρ (G.toGt (G.real h)))) :=
    have d : δ₀ + exc A (ρ.toAction (G.toGt (G.real h)) A) ≤ 2 * δ := by linarith [small h m]
    (single.move p d (free h m)).tends (steady.move d) (isCompact_nearLevel c) (tendsto_map'_iff.2 (tendsto_onType ρ lim tendsto_const_nhds))
  have one : Tends (𝒰 : Filter B.Rat) A δ₀ (ρ.orbit (nearLevel W N) ζ) := by
    simpa [Tends, Translations.orbit, Pt.type_move_eq, Pt.gap, Action.one_apply] using tends (mem_of_mem_nhds o)
  have dom := Multiplicity.Sharp.dominant sharp cells one (isCompact_orbit (isCompact_nearLevel c)) orbit_subset
  let S : Subgroup G :=
    { carrier := {g | ρ.onType (G.toGt g) ζ.type = ζ.type}
      one_mem' := by simp
      mul_mem' := by simp +contextual [onType_mul]
      inv_mem' {g} (h : _ = _) := by change _ = _; nth_rw 1 [← h]; simp [← onType_mul] }
  have real : ∀ r, ρ.onType (G.toGt (G.real r)) ζ.type = ζ.type :=
    top N S (isClosed_eq ((ζ.continuous_onType ρ).comp G.isOpenEmbedding_toGt.continuous) continuous_const) fun h m => by
      obtain ⟨_, ⟨_, ⟨w, a, u, x, rfl⟩, rfl⟩, _, ⟨w', b, u', y, rfl⟩, e⟩ := Set.not_disjoint_iff.1
        (dom.not_disjoint (isCompact_orbit (isCompact_nearLevel c)).isClosed orbit_subset (tends (sub m)))
      refine ⟨w, a, w', b, u⁻¹ * u', mul_mem (inv_mem x) y, ?_⟩
      have : G.real (w⁻¹ * w' * h) * (u⁻¹ * u') = (G.real w * u)⁻¹ * (G.real w' * u' * G.real h) := by
        rw [← (commute_real (inv_mem x) _).left_comm, mul_assoc _ u', commute_real y]; simp [mul_assoc]
      change _ = _
      simp only [Pt.type_move_eq] at e
      rw [this, map_mul, onType_mul, map_mul _ _ (G.real h), onType_mul, e, ← onType_mul, ← map_mul, inv_mul_cancel]; simp
  have sub (W) : ρ.orbit (nearLevel W N) ζ ⊆ ρ.orbit (levelSet N) ζ := by
    rintro _ ⟨_, ⟨w, -, u, x, rfl⟩, rfl⟩; exact ⟨_, ⟨u, x, rfl⟩, by simp only [← (commute_real x w).eq, map_mul, onType_mul, real]⟩
  replace dom := Dominant.of_orbit (fun y => let ⟨z, g, τ, m, l⟩ := dom y; ⟨z, g, τ, sub W m, l⟩) fix
  have thin := steady.mono le_rfl (δ' := δ₀) (by linarith)
  exact ⟨ζ, dom.isGauss cells pk thin ((single.tends steady compact lim).mono le_rfl ((Set.image_mono inside).trans (sub _))) isCompact_levelSet (by linarith) rank,
    real, fun y => (dom y).imp fun _ h => ⟨h.1.trans lt.le, h.2⟩, dom.maximal thin⟩

end SteinbergRankThree.Gauss
