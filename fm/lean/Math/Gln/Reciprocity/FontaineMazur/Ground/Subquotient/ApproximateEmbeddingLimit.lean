import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.EmbeddingCriterion
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Basic

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

structure NearEmbedding {Λ : DepthSpace} (A P : Bundle Λ) (ε : ℝ) where
  sub : A.Sub → P.Sub
  Rel : Λ → A.Lat → P.Lat → Prop
  sub_sup : ∀ X X', sub (X ⊔ X') = sub X ⊔ sub X'
  val_sub : ∀ X, |val (sub X) - val X| ≤ ε
  degGE : ∀ {X : A.Sub}, X.FinDeg → (sub X).DegGE X.deg
  exists_rel : ∀ {Δ} {Y : A.Lat}, Y.BoundedBy Δ → ∃ Z, Rel Δ Y Z
  bounded : ∀ {Δ Y Z}, Rel Δ Y Z → Y.BoundedBy Δ ∧ Z.BoundedBy Δ
  sup : ∀ {Δ Y Z Δ' Y' Z'}, Rel Δ Y Z → Rel Δ' Y' Z' → Rel (Δ ⊔ Δ') (Y ⊔ Y') (Z ⊔ Z')
  vadd : ∀ {Δ Y Z}, Rel Δ Y Z → ∀ δ : Λ, Rel (|δ| + Δ) (δ +ᵥ Y) (δ +ᵥ Z)
  val_lat : ∀ {Δ Y Z}, Rel Δ Y Z → |val Z - val Y| ≤ ε * size Δ
  red : ∀ {δ}, 0 ≤ δ → ∀ X : A.Sub, ∃ Z, Rel δ (X.red δ) Z ∧ Z ≤ (sub X).red δ
  deg_le : ∀ {Δ Y Z}, Rel Δ Y Z → ∀ {X : P.Sub}, X.FinDeg →
    ∃ X₀ : A.Sub, X₀.FinDeg ∧ Z.deg X - Z.deg ⊤ ≤ Y.deg X₀ - Y.deg ⊤ + ε * size Δ

namespace NearEmbedding

theorem dist_le {Λ : DepthSpace} {A P : Bundle Λ} {ε : ℝ} (n : NearEmbedding A P ε) (X T : A.Sub) :
    dist (n.sub X) (n.sub T) ≤ dist X T + 4 * ε := by
  simp only [dist_eq_relVal_add_relVal, relVal_eq_val_sup_sub, ← n.sub_sup, sup_comm T]
  linarith [(abs_le.1 (n.val_sub X)).1, (abs_le.1 (n.val_sub T)).1, (abs_le.1 (n.val_sub (X ⊔ T))).2]

variable {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace} {D : c.DepthLimit Λ Λ'}
  {A P : ∀ i, Bundle (Λ i)} {A' P' : Bundle Λ'} {ε : ι → ℝ} (n : ∀ i, NearEmbedding (A i) (P i) (ε i))
  (M : c.BundleLimit D A A') (L : c.BundleLimit D P P') (small : Tendsto ε c.filter (𝓝 0))

include small

theorem exists_sub : ∃ f : LatticeHom A'.Sub P'.Sub, (∀ X', val (f X') = val X') ∧
    ∀ {X X'}, M.SubLim X X' → L.SubLim (fun i => (n i).sub (X i)) (f X') := by
  have has {X X'} (h : M.SubLim X X') : L.HasLim fun i => (n i).sub (X i) := by
    refine .of_approx_degGE fun η pos => ?_
    obtain ⟨T', fin, near⟩ := A'.dense_finDeg.exists_dist_lt X' pos
    obtain ⟨T, hT, fins, deg⟩ := M.exists_best fin
    refine ⟨T'.deg - 1, ?_⟩
    filter_upwards [Scales.eventually_ge_of_tendsto_div deg (sub_one_lt _),
      ((h.tendsto_dist hT).add (small.const_mul 4)).eventually_le_const (u := η) (by simpa)] with i h₁ h₂
    exact ⟨_, ⟨((n i).degGE (fins i)).1, h₁.trans ((n i).degGE (fins i)).2⟩, ((n i).dist_le _ _).trans h₂⟩
  have hval {X X' Z'} (h : M.SubLim X X') (k : L.SubLim (fun i => (n i).sub (X i)) Z') : val Z' = val X' :=
    eq_of_abs_sub_nonpos <|
      le_of_tendsto_of_tendsto' (k.tendsto_val.sub h.tendsto_val).abs small fun i => (n i).val_sub _
  obtain ⟨f, hf, unique⟩ := exists_latticeHom_of_rel
    (R := fun X' Z' => ∃ X, M.SubLim X X' ∧ L.SubLim (fun i => (n i).sub (X i)) Z')
    (fun X' => (M.exists_family X').elim fun X h => ⟨_, X, h, (has h).subLim⟩)
    (fun ⟨X, h, k⟩ ⟨T, h', k'⟩ => ⟨_, h.sup h', by simpa only [sub_sup] using k.sup k'⟩) fun ⟨X, h, k⟩ => hval h k
  refine ⟨f, fun X' => (hf X').elim fun X h => hval h.1 h.2, fun {X X'} h => ?_⟩
  rw [unique ⟨X, h, (has h).subLim⟩]
  exact (has h).subLim

omit small in
theorem exists_family (Y' : A'.Lat) : ∃ Δ Δ' Y, ∃ Z : ∀ i, (P i).Lat,
    D.Lim Δ Δ' ∧ M.LatLim Y Y' ∧ ∀ i, (n i).Rel (Δ i) (Y i) (Z i) := by
  obtain ⟨Δ', h⟩ := Y'.exists_boundedBy
  obtain ⟨Δ, hΔ, pos⟩ := D.exists_family_nonneg h.nonneg
  obtain ⟨Y, hY, bd⟩ := M.exists_latLim_boundedBy h hΔ pos
  choose Z hZ using fun i => (n i).exists_rel (bd i)
  exact ⟨Δ, Δ', Y, Z, hΔ, hY, hZ⟩

theorem exists_lat : ∃ f : LatticeHom A'.Lat P'.Lat, (∀ Y', val (f Y') = val Y') ∧
    ∀ {Δ Δ' Y Y' Z}, D.Lim Δ Δ' → M.LatLim Y Y' → (∀ i, (n i).Rel (Δ i) (Y i) (Z i)) → L.LatLim Z (f Y') := by
  let R (Y' Z') := ∃ Δ Δ' Y Z, D.Lim Δ Δ' ∧ M.LatLim Y Y' ∧ L.LatLim Z Z' ∧ ∀ i, (n i).Rel (Δ i) (Y i) (Z i)
  have has {Δ Δ'} {Y : ∀ i, (A i).Lat} {Z : ∀ i, (P i).Lat} (hΔ : D.Lim Δ Δ')
      (h : ∀ i, (n i).Rel (Δ i) (Y i) (Z i)) : L.LatLim Z (L.limLat Z) :=
    .of_boundedBy hΔ (.of_forall fun i => ((n i).bounded (h i)).2)
  have hval {Y' Z'} : R Y' Z' → val Z' = val Y' := by
    rintro ⟨Δ, Δ', Y, Z, hΔ, hY, hZ, h⟩
    refine eq_of_abs_sub_nonpos ((le_of_tendsto_of_tendsto' (hZ.tendsto_val.sub hY.tendsto_val).abs
      (small.mul hΔ.tendsto_size) fun i => ?_).trans (zero_mul _).le)
    rw [← sub_div, abs_div, abs_of_pos (c.factor_pos i), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((n i).val_lat (h i)) (c.factor_pos i).le
  obtain ⟨f, hf, unique⟩ := exists_latticeHom_of_rel (R := R)
    (fun Y' => by
      obtain ⟨Δ, Δ', Y, Z, hΔ, hY, h⟩ := exists_family n M Y'
      exact ⟨_, Δ, Δ', Y, Z, hΔ, hY, has hΔ h, h⟩)
    (fun ⟨_, _, _, _, hΔ, hY, hZ, h⟩ ⟨_, _, _, _, kΔ, kY, kZ, k⟩ =>
      ⟨_, _, _, _, hΔ.sup kΔ, hY.sup kY, hZ.sup kZ, fun i => (n i).sup (h i) (k i)⟩) hval
  refine ⟨f, fun Y' => hval (hf Y'), fun hΔ hY h => ?_⟩
  rw [unique ⟨_, _, _, _, hΔ, hY, has hΔ h, h⟩]
  exact has hΔ h

theorem exists_embedding (dimA : ∀ i, (A i).dim = 1) (dimP : ∀ i, (P i).dim = 1)
    (top : Tendsto (fun i => ((⊤ : (A i).Sub).deg - (⊤ : (P i).Sub).deg) / c.factor i) c.filter (𝓝 0)) :
    ∃ e : Embedding A' P', ∀ {X X'}, M.SubLim X X' → L.SubLim (fun i => (n i).sub (X i)) (e.sub X') := by
  obtain ⟨f, vf, hf⟩ := exists_sub n M L small
  obtain ⟨g, vg, hg⟩ := exists_lat n M L small
  suffices ∃ e : Embedding A' P', e.sub.toLatticeHom = f ∧ e.lat = g by
    obtain ⟨e, rfl, -⟩ := this
    exact ⟨e, hf⟩
  refine exists_embedding_of_deg_le f g ((L.dim_eq (.of_forall dimP)).trans (M.dim_eq (.of_forall dimA)).symm) vf vg
    (fun δ' Y' => ?_) (fun {δ'} pos X' => ?_) (fun {X'} fin => ?_) fun Y' X' fin => ?_
  · obtain ⟨Δ, Δ', Y, Z, hΔ, hY, h⟩ := exists_family n M Y'
    obtain ⟨δ, hδ⟩ := D.exists_family δ'
    exact (hg (hδ.abs.add hΔ) (hY.vadd hδ) fun i => (n i).vadd (h i) _).unique ((hg hΔ hY h).vadd hδ)
  · obtain ⟨δ, hδ, pos⟩ := D.exists_family_nonneg pos
    obtain ⟨X, hX⟩ := M.exists_family X'
    choose Z h le using fun i => (n i).red (pos i) (X i)
    exact (hg hδ (hX.red hδ) h).le ((hf hX).red hδ) (.of_forall le)
  · obtain ⟨X, hX, fins, deg⟩ := M.exists_best fin
    exact (hf hX).degGE_of_tendsto (.of_forall fun i => (n i).degGE (fins i)) deg
  obtain ⟨Δ, Δ', Y, Z, hΔ, hY, h⟩ := exists_family n M Y'
  obtain ⟨X, hX, fins, deg⟩ := L.exists_best fin
  choose T finT le using fun i => (n i).deg_le (h i) (fins i)
  have hZ := hg hΔ hY h
  obtain ⟨b, hb, lim⟩ : ∃ b : ι → ℝ, (∀ i, b i - (Y i).vol (T i) ≤ (T i).deg) ∧
      Tendsto (fun i => b i / c.factor i) c.filter (𝓝 ((g Y').deg X')) := by
    refine ⟨fun i => (Z i).deg (X i) - (Z i).deg ⊤ + (Y i).deg ⊤ - ε i * size (Δ i), fun i => ?_, ?_⟩
    · have := le i
      simp only [Lat.deg] at this ⊢; linarith
    convert (((deg.add (hX.tendsto_vol hZ)).add top).add (hY.tendsto_val.sub hZ.tendsto_val)).sub
      (small.mul hΔ.tendsto_size) using 2 <;> simp only [Lat.deg, Lat.vol_top, vg] <;> ring
  obtain ⟨T', hT⟩ : M.HasLim T := by
    refine .of_degGE ((Scales.eventually_ge_of_tendsto_div (f := fun i => b i - size (Δ i))
      ((lim.sub hΔ.tendsto_size).congr fun _ => (sub_div ..).symm) (sub_one_lt _)).mono fun i hi => ⟨finT i, hi.trans ?_⟩)
    have bd := ((n i).bounded (h i)).1
    linarith [hb i, (abs_le.1 (bd.abs_vol_le (T i))).2,
      mul_le_of_le_one_right (size_nonneg bd.nonneg) ((val_mono (le_top (a := T i))).trans (dimA i).le)]
  have := hT.degGE_of_tendsto (.of_forall fun i => ⟨finT i, hb i⟩)
    ((lim.sub (hT.tendsto_vol hY)).congr fun _ => (sub_div ..).symm)
  exact ⟨T', this.1, sub_le_iff_le_add.1 this.2⟩

end NearEmbedding

end FontaineMazurTheory
