import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.NearlyNeutralEmbedding
import Gln.Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

open Filter Topology MetricLattice

namespace FontaineMazurTheory.BaseCurve

variable {Λ Λ' : DepthSpace} {E : Bundle Λ} {F : Bundle Λ'} {ι : Type}

structure Zoom (c : Scales ι) (t : ι → ℝ) (R : ι → E.Sub) (F : Bundle Λ') (φ : DepthHom Λ Λ') where
  Lim : (ι → E.Sub) → F.Sub → Prop
  sup : ∀ {S S' T T'}, Lim S S' → Lim T T' → Lim (fun i => S i ⊔ T i) (S' ⊔ T')
  inf : ∀ {S S' T T'}, Lim S S' → Lim T T' → Lim (fun i => S i ⊓ T i) (S' ⊓ T')
  tendsto_val : ∀ {S S'}, Lim S S' → Tendsto (fun i => val (S i) / t i) c.filter (𝓝 (val S'))
  tendsto_lengthMod : ∀ {δ S S' T T'}, 0 ≤ δ → Lim S S' → Lim T T' →
    Tendsto (fun i => lengthMod (c.factor i • δ) (S i) (T i) / (c.factor i * t i)) c.filter
      (𝓝 (lengthMod (φ δ) S' T'))
  exists_of_approx : ∀ {S : ι → E.Sub}, (∀ᶠ i in c.filter, S i ≤ R i) →
    (∀ ε > (0 : ℝ), ∃ T T', Lim T T' ∧ ∀ᶠ i in c.filter, dist (S i) (T i) / t i ≤ ε) → ∃ S', Lim S S'
  exists_of_degGE : ∀ {S : ι → E.Sub} {a}, (∀ᶠ i in c.filter, S i ≤ R i) →
    (∀ᶠ i in c.filter, (S i).DegGE (a * (c.factor i * t i))) → ∃ S', Lim S S' ∧ S'.DegGE a

theorem exists_zoom (G : Ground Λ) (c : Scales ι) (one_le : ∀ i, 1 ≤ c.factor i) {t : ι → ℝ} {R : ι → G.Sub}
    (pos : ∀ i, 0 < t i) (good : ∀ᶠ i in c.filter, (R i).FinDeg ∧ val (R i) = t i)
    (small : Tendsto (fun i => (R i).deg / (c.factor i * t i)) c.filter (𝓝 0)) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧
      Nonempty (Zoom c t R G'.toBundle φ) := by
  have piece (i : ι) : ∃ (A : Bundle Λ) (e : Subquotient A G.toBundle), e.sub ⊥ = ⊥ ∧ e.shift = 0 ∧ A.dim = 1 ∧
      ((R i).FinDeg ∧ val (R i) = t i → e.sub ⊤ = R i ∧ e.ratio = t i) := by
    by_cases h : (R i).FinDeg ∧ val (R i) = t i
    · obtain ⟨A, e, bot, top, ratio, shift⟩ := exists_subquotient bot_le .bot h.1 (pos i) 0
      exact ⟨A, e, bot, shift, by simp [e.dim_eq, bot, top, ratio, h.2, (pos i).ne'], fun _ => ⟨top, ratio⟩⟩
    · exact ⟨_, .refl _, rfl, rfl, G.dim_eq, fun k => (h k).elim⟩
  choose A e bot shift dim spec using piece
  have top := good.mono fun i h => (spec i h).1
  have ratio := good.mono fun i h => (spec i h).2
  have ne (i : ι) := (pos i).ne'
  have near : c.NearlyNeutral (G := fun _ => G) e := ⟨.inl bot, shift, dim, small.congr' <| by
    filter_upwards [top, ratio] with i top ratio
    rw [← top, (e i).deg_sub .top, bot, shift, ratio, Bundle.Sub.deg_bot]
    field_simp [ne i]; ring⟩
  have := near.isTame
  obtain ⟨Λ', D, G', ⟨L⟩⟩ := c.exists_limit fun _ => G
  obtain ⟨A', ⟨M⟩⟩ := c.exists_bundleLimit D A
  obtain ⟨f⟩ := near.nonempty_embedding M L
  have res {S : ι → G.Sub} (le : ∀ᶠ i in c.filter, S i ≤ R i) :
      ∀ᶠ i in c.filter, S i = (e i).sub ((e i).res (S i)) := by
    filter_upwards [le, top] with i le top
    exact ((e i).sub_res_of_mem (by simp [bot]) (top ▸ le)).symm
  refine ⟨Λ', G', D.hom, L.isIteratedLimit_of_one_le_factor one_le, ⟨fun S S' => ∃ X X', M.SubLim X X' ∧
    (∀ᶠ i in c.filter, S i = (e i).sub (X i)) ∧ S' = f.sub X', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro S _ T _ ⟨X, X', hX, eX, rfl⟩ ⟨Y, Y', hY, eY, rfl⟩
    exact ⟨_, _, hX.sup hY, by filter_upwards [eX, eY] with i a b using by simp [a, b], by simp⟩
  · rintro S _ T _ ⟨X, X', hX, eX, rfl⟩ ⟨Y, Y', hY, eY, rfl⟩
    exact ⟨_, _, hX.inf hY, by filter_upwards [eX, eY] with i a b using by simp [a, b], by simp⟩
  · rintro S _ ⟨X, X', hX, eX, rfl⟩
    rw [f.val_sub]
    refine hX.tendsto_val.congr' ?_
    filter_upwards [eX, ratio] with i a ratio
    rw [a, (e i).val_sub, bot, ratio]; simp [ne i]
  · rintro δ S _ T _ hδ ⟨X, X', hX, eX, rfl⟩ ⟨Y, Y', hY, eY, rfl⟩
    rw [f.lengthMod_sub]
    refine (hX.tendsto_lengthMod hY (D.lim_hom δ)).congr' ?_
    filter_upwards [eX, eY, ratio] with i a b ratio
    rw [a, b, (e i).lengthMod_sub (smul_nonneg (c.factor_pos i).le hδ), ratio]
    field_simp [ne i]
  · intro S le approx
    obtain ⟨X', hX⟩ := M.exists_of_approx (S := fun i => (e i).res (S i)) fun ε pos => by
      obtain ⟨T, _, ⟨Y, Y', hY, eY, rfl⟩, close⟩ := approx ε pos
      refine ⟨Y, Y', hY, ?_⟩
      filter_upwards [res le, eY, ratio, close] with i a b ratio close
      rwa [a, b, (e i).dist_sub, ratio, mul_div_cancel_left₀ _ (ne i)] at close
    exact ⟨_, _, X', hX, res le, rfl⟩
  · intro S a le ge
    obtain ⟨X', hX, ge'⟩ := M.exists_of_degGE (S := fun i => (e i).res (S i)) (a := a) <| by
      filter_upwards [res le, ratio, ge] with i eq ratio ge
      rw [(e i).degGE_iff, ← eq, bot, shift, ratio, Bundle.Sub.deg_bot]
      convert ge using 1; ring
    exact ⟨_, ⟨_, X', hX, res le, rfl⟩, f.degGE_sub ge'⟩

namespace Zoom

variable {c : Scales ι} {t : ι → ℝ} {R S T : ι → E.Sub} {φ : DepthHom Λ Λ'} (Z : Zoom c t R F φ) {S' T' : F.Sub}
  {δ : Λ}

theorem tendsto_dist (hS : Z.Lim S S') (hT : Z.Lim T T') :
    Tendsto (fun i => dist (S i) (T i) / t i) c.filter (𝓝 (dist S' T')) := by
  simpa only [MetricLattice.dist_eq, sub_div] using (Z.tendsto_val (Z.sup hS hT)).sub (Z.tendsto_val (Z.inf hS hT))

theorem tendsto_contact (hδ : 0 ≤ δ) (hS : Z.Lim S S') (hT : Z.Lim T T') :
    Tendsto (fun i => contact (c.factor i • δ) (S i) (T i) / (c.factor i * t i)) c.filter
      (𝓝 (contact (φ δ) S' T')) := by
  refine ((((Z.tendsto_val hS).sub (Z.tendsto_val (Z.inf hS hT))).const_mul (size (φ δ))).sub
    (Z.tendsto_lengthMod hδ hS hT)).congr fun i => ?_
  rw [contact, relVal, size_smul, φ.size_map]
  field_simp [c.factor_ne i]

theorem eq_of_tendsto (hS : Z.Lim S S') (hT : Z.Lim T T')
    (h : Tendsto (fun i => dist (S i) (T i) / t i) c.filter (𝓝 0)) : S' = T' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (Z.tendsto_dist hS hT) h)

theorem eq (hS : Z.Lim S S') (hT : Z.Lim T T') (h : ∀ᶠ i in c.filter, S i = T i) : S' = T' :=
  Z.eq_of_tendsto hS hT (tendsto_const_nhds.congr' (h.mono fun i h => by simp [h]))

theorem exists_of_tendsto (le : ∀ i, S i ≤ R i) (hT : Z.Lim T T')
    (h : Tendsto (fun i => dist (S i) (T i) / t i) c.filter (𝓝 0)) : ∃ S', Z.Lim S S' :=
  Z.exists_of_approx (.of_forall le) fun _ pos => ⟨T, T', hT, h.eventually_le_const pos⟩

end Zoom

theorem degGE_of_near {S : E.Sub} {a : ℝ} (h : ∀ ε > (0 : ℝ), ∃ T : E.Sub, T.DegGE (a - ε) ∧ dist S T ≤ ε) :
    S.DegGE a := by
  have key (ε : ℝ) (pos : 0 < ε) : S.DegGE (a - ε) :=
    (E.isClosed_degGE _).closure_subset <| Metric.mem_closure_iff.2 fun η hη => by
      obtain ⟨T, hT, near⟩ := h (min ε (η / 2)) (by positivity)
      exact ⟨T, ⟨hT.1, by linarith [hT.2, min_le_left ε (η / 2)]⟩, by linarith [min_le_right ε (η / 2)]⟩
  exact ⟨(key 1 one_pos).1, le_of_forall_sub_le fun ε pos => (key ε pos).2⟩

end FontaineMazurTheory.BaseCurve
