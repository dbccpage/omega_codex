import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Slopes.WildSubsheafShadow
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Retraction
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.TiltedHeight
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.StacksAndSums

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.Shadow Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid MeasureTheory Filter Slopes

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {α : F.S.SystemClass₂} {R : Set Site}

theorem Slopes.exists_stack {k k' : Lin} [Tensor k] [Tensor k'] [Complete k] [Complete k'] [IsRich k'] (e : SitedFieldEmbedding k' k) (c : R.Countable) (big : R.Infinite) :
    ∃ (δ : Deg e (.id k') R) (u : Label k' ℝ), u.IsUniform ∧ u.In (On R) ∧ ∀ Y : k.Sub Unit, On Rᶜ Y → u.HasIntegral (shadowOver e (.ind Y)) (δ Y) := by
  obtain ⟨u, v, i⟩ : ∃ u : Label k' ℝ, u.IsUniform ∧ u.In (On R) := by
    obtain ⟨u, T, v, -, t, -, i⟩ := (rich_top (Ω := k')).packings.exists_isUniform Set.countable_empty
    obtain ⟨g, -, l⟩ := exists_perm_into Set.countable_empty t big (by simp)
    exact ⟨_, v.image (perm g), fun V => On.mono (On.image (i V) g) (by simpa using l)⟩
  have int {ι : Type} [Finite ι] {Y : k.Sub ι} (o : On Rᶜ Y) :=
    u.hasIntegral_flag fun t => i.off (shadowOver_on e (lawSupportedIn_ind Y) ((Flag.isLat_class _).ind o) t)
  let s : RankTwoForms.Retraction e R := by
    refine ⟨⟨fun Y => u.integral (shadowOver e (.ind Y)), fun o => ?_, fun o o' l => (int o).le ((int o').comap _) (shadowOver_le_comap e l)⟩, c,
      fun {_ _ X g} o f => ?_, fun {_ _ X} o => v.eq (int (e.on o)) (u.hasIntegral_on i o) fun t m => ?_⟩
    · rw [v.rk_eq_mean (int o) (lawSupportedIn_shadowOver e (lawSupportedIn_ind _)), mean_shadowOver e (lawSupportedIn_ind _), Flag.mean_ind]
    · have := (int o).copy g
      rw [show u.image (perm g) = u from Label.ext fun V _ => On.fixed (i V) f] at this
      refine v.eq (int (RankTwoForms.Retraction.off_perm o f)) this fun t _ => ?_
      simpa using DFunLike.congr_fun (shadowOver_perm e (lawSupportedIn_ind X) g) t
    · rw [IsShadow.shadowOver_eq e (E := .ind X) (by simpa [-SitedFieldEmbedding.range_apply] using ⟨(Flag.isLat_class _).ind (e.range_self X), by simp, by simp, by simp⟩)]
      simp [Flag.ind_apply, m.1, m.2.le]
  exact ⟨⟨s.toPSpec, ⟨s.on, s.fixes⟩, c⟩, u, v, i, fun _ => int⟩

theorem Slopes.subsheaf_deg {C : RankTwoForms.Ground} {f : K.Hom C} (δ : Deg e.emb f.emb R) {Y} (o : On Rᶜ Y) (y : F.S.V.Subsheaf Y) :
    C.S.V.Subsheaf (δ.upow _ Y) ∧ dot (1, 0) (C.S.chern (δ.upow _ Y)) ≤ dot (1, 0) (F.S.chern Y) := by
  have h i := Change.ht_le_iff.2 fun Λ => (tiltHt_mono Λ.cast_nonneg (lt_add_one _).le _).trans
    ((δ.surf_tiltHt_le_of_subsheaf o y Λ.cast_add_one_pos i).1.trans (tiltHt_le_ht (by positivity) (y.2 i)))
  have s : C.S.V.Subsheaf (δ.upow _ Y) := ⟨(δ.surf_tiltHt_le_of_subsheaf o y one_pos 0).2, fun i => (h i).1⟩
  exact ⟨s, by rw [dot_one_chern s, dot_one_chern y]; exact Finset.sum_le_sum fun i _ => (h i).2⟩

theorem safe_one (e : K.Hom F) : Safe e (1, 0) := fun A B μ a _ _ h Y y lo hi => by
  obtain ⟨T, c, oA, oB, oY⟩ := Site.exists_large ((eventually_on A).and ((eventually_on B).and (eventually_on Y)))
  obtain ⟨R, l, c, big⟩ := (show Tᶜ.Infinite from fun f => not_countable (α := Site) (by simpa [Set.countable_univ_iff] using c.union f.countable)).exists_subset_countable_infinite
  rw [Set.subset_compl_comm] at l
  replace oA := On.mono oA l; replace oB := On.mono oB l; replace oY := On.mono oY l
  obtain ⟨δ, -⟩ := exists_stack e.emb c big
  obtain ⟨s, le⟩ := subsheaf_deg (f := K.id) δ oY y
  have fix {X : (Fun K.k).Sub Unit} (o : On Rᶜ X) : δ.upow _ (Fun.map e.emb X) = X := ((δ.upow _).base o).trans (by simp)
  have := h s ((fix oA).ge.trans ((δ.upow _).mono (SitedFieldEmbedding.on _ oA) oY lo)) (((δ.upow _).mono oY (SitedFieldEmbedding.on _ oB) hi).trans (fix oB).le)
  have same : dot (1, 0) (F.S.chern (Fun.map e.emb A)) = dot (1, 0) (K.S.chern A) := by simp [chern_map e a]
  rw [same, Emb.rk_eq, ← (δ.upow _).rk_eq oY]
  exact (sub_le_sub_left le _).trans this

theorem Safe.lowering (h : Safe e α) (nef : Nef α) : Lowering e α := fun R c big => by
  obtain ⟨δ, u, v, i, int⟩ := exists_stack e.emb c big
  refine ⟨δ, fun _ _ Y Z y z => ?_, fun Y s r => ?_⟩
  · rw [← e.emb.map_inf, Emb.rk_eq]
    simpa [δ.base z] using δ.le_rk_inf y (e.emb.on z)
  have field : K.S.V.field (δ.upow _ Y) := (subsheaf_deg (f := K.id) δ r s).1.1
  obtain ⟨y, _, o, rfl⟩ := exists_ultralimit_on r
  obtain ⟨T, cT, oy⟩ := HasLim.exists_on y
  rw [δ.degenerationUltrapower_ultralimit _ o] at field ⊢
  let A n := shadowOver e.emb (.ind (y n))
  have «on» {T} (o : ∀ n, On T (y n)) (t n) : On T (A n t) := shadowOver_on _ (lawSupportedIn_ind _) ((Flag.isLat_class _).ind (o n)) t
  have lim t : HasLim (A · t) := .of_on cT («on» oy t)
  have g := Algebraicity₂.Gauss.hasIntegral_ultralimit v (fun n => int _ (o n)) (fun n => (A n).antitone) fun t =>
    Label.In.off (S := R) (fun V => (Fun.const _).on (i V)) (on_ultralimit (.of_forall («on» o t)))
  have const : (u.image (Fun.const _).toEmb).In K.S.V.const.toClass := fun V => K.S.const_eq ▸ SitedFieldEmbedding.range_self ..
  have law : (u.image (Fun.const _).toEmb).law = volume.restrict (Set.Ioo 0 1) := (v.image _).trans (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
  have ae := (g.mem_iff fun V => K.S.V.le (const V)).1 field
  have stack := height_stack g const
  rw [law] at ae stack
  obtain ⟨m, j, l⟩ := h.integral_le_of_ae nef s (A := fun t => ulim _ (A · t)) <| ae.mono fun t f => ⟨f, fun Z _ => by
    obtain ⟨z, _, -, rfl⟩ := exists_ultralimit_on (on_univ Z)
    simp only [SitedFieldEmbedding.upow, SitedFieldEmbedding.uprod_ultralimit, ← ultralimit_inf]
    refine le_of_tendsto_of_tendsto' ((tendsto_rk_ultralimit ..).sub ((tendsto_rk_ultralimit ..).const_mul t)) ((tendsto_rk_ultralimit ..).sub ((tendsto_rk_ultralimit ..).const_mul t)) fun n => ?_
    simpa using (isShadow_shadowOver e.emb (lawSupportedIn_ind (y n))).max t (e.emb.range_self (z n))⟩
  exact (stack m j).imp_right (·.trans_le l)

end SteinbergRankThree.Descent
