import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.GaloisReduction
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.PointExtension
import Gln.GaussianModel.Foundations.Galois.Main
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Topology ValuedField GaussianFoundations.Nullstellensatz

variable {Ω Ω' K : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Tensor K] [ValuedField K] {F N : SubField Ω} {ι κ : Type} [Finite ι] [Finite κ]

theorem point_map (h : IsGaloisExt F N) (rich : F.Rich) (x : Maass.PPoint N Ω')
    (e : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, F X → rk (X.map f) ≤ rk ((x X).map f)) (f : Mat ι κ) {X} (m : N X) :
    rk ((x X).map f) = rk (X.map f) := by
  have ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h
  obtain ⟨Ω₂, _, _, j, τ, k⟩ := h.extend rich ((x.restrict E.le).toPartialFieldEmb fun ι _ X Y p q => by
    simpa [Lin.Sub.sup_eq_map, x.map_prod (E.le p) (E.le q)] using e (.fst + .snd) (F.toClass.prod p q))
  obtain ⟨g, c⟩ := ((Theory.out Ω).facts E rich).conjugate N.toLin N.toLin τ.toSitedFieldEmbedding.toPoint (j.toPoint.comp (x.after N.incl fun _ _ => N.incl_mem))
    fun ι _ X p => show j (x (N.incl _)) = τ (N.incl _) by rw [N.incl_toLin (E.le p), k p]; rfl
  replace c : j (x (N.incl _)) = τ (N.incl _) := c m
  rw [N.incl_toLin m, N.incl_toLin (E.mem g m)] at c
  rw [← j.rk_eq, Hom.map_map, c, ← τ.map_map f (E.mem g m), ← (E g).map_map f m, τ.rk_eq (E.mem g (N.map m)), (E g).rk_eq (N.map m)]

theorem exists_valued_galois {j : SitedFieldEmbedding K Ω} (h : IsGaloisExt j.range N) :
    ∃ (V : ValuedExt K) (τ : PartialFieldEmb N V.Ω), ∀ {ι : Type} [Finite ι] (X : K.Sub ι), τ (j X) = V.emb X := by
  have ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h
  obtain ⟨i, e⟩ := N.incl.exists_lift j fun _ _ X => by simpa using E.le (j.range_self X)
  have fix : E.action.fixed = i.range := by rw [E.fixed_action]; ext; simp [← e]
  obtain ⟨R, z, k⟩ := exists_point_over fix
  obtain ⟨V, x, ex, -⟩ := Over.exists_valued_extension_test_eq_integral (j := i) (z := z) (fun X Y => by rw [k, k, ← Hom.map_sup, Emb.rk_eq]) fun X =>
    (HasNoNewConstants.galois IsRich.out (j := i) ⟨G, _, _, ‹_›, ‹_›, ‹_›, E.action, E.faithful_action, fix⟩).range_le_of_hasNoNewConstants (.id _) ((SitedFieldEmbedding.id _).range_self X)
  let y : Maass.PPoint N V.Ω := (x.toPPoint ⊤).comp N.toLin.toPPoint fun _ _ _ _ => trivial
  have ey {ι : Type} [Finite ι] (X : K.Sub ι) : y (j X) = V.emb X := show x (N.toLin _) = _ by rw [← e, N.toLin_incl, ex]
  refine ⟨V, y.toPartialFieldEmb fun ι _ X Y p q => ?_, ey⟩
  rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← y.map_prod p q]
  refine (point_map h (IsRich.out.image j) y ?_ _ (N.toClass.prod p q)).ge
  rintro _ _ _ _ f _ ⟨X, -, rfl⟩
  rw [ey, ← Hom.map_map, ← Hom.map_map, Emb.rk_eq, Emb.rk_eq]

theorem ofMat_prod {L : Lin} {μ ν : Type} [Finite μ] [Finite ν] (f : Mat ι κ) (g : Mat μ ν) (X : L.Sub ι) (Y : L.Sub μ) :
    (X.prod Y).map (f.prod g) = (X.map f).prod (Y.map g) := by
  simp only [← Lin.Map.image_ofMat, ← Lin.Map.image_prod]; congr 1; ext; simp

structure TestIn (F : SubField Ω) where
  {ι κ : Type}
  [finite : Finite ι]
  [finite' : Finite κ]
  f : Mat ι κ
  X : Ω.Sub ι
  mem : F X

attribute [instance] TestIn.finite TestIn.finite'

theorem exists_small_loss (h : IsGaloisExt F N) (rich : F.Rich) (f : Mat ι κ) {X} (m : N X) {ε : ℝ} (p : 0 < ε) :
    ∃ (t : TestIn F) (δ : ℝ), 0 < δ ∧ ∀ (K : Lin) (_ : Tensor K) (_ : ValuedField K) (τ : PartialFieldEmb N K), ∀ θ > 0,
      rk (t.X.map t.f) - test θ t.f (τ t.X) ≤ δ → rk (X.map f) - test θ f (τ X) ≤ ε := by
  classical
  have le : F ≤ N := let ⟨_, _, _, _, _, _, ⟨E⟩⟩ := h; E.le
  let J := Σ m n, Mat (Fin m) (Fin n) × {X : Ω.Sub (Fin m) // F X}
  have sum (s : Finset J) : ∃ t : TestIn F, ∀ j ∈ s, ∀ {M : Lin} [Ranked M] (x : PSpec N.toClass M),
      rk (j.2.2.2.1.map j.2.2.1) - rk ((x j.2.2.2.1).map j.2.2.1) ≤ rk (t.X.map t.f) - rk ((x t.X).map t.f) := by
    induction s using Finset.induction with
    | empty => exact ⟨⟨(1 : Mat Unit Unit), ⊤, F.top⟩, by simp⟩
    | insert j s _ ih =>
      obtain ⟨t, l⟩ := ih
      refine ⟨⟨j.2.2.1.prod t.f, _, F.toClass.prod j.2.2.2.2 t.mem⟩, fun k m M _ x => ?_⟩
      have pos (t : TestIn F) := (rk_mono (x.map_le t.f (le t.mem))).trans (x.rk_eq (N.map (le t.mem))).le
      have := pos t; have := pos ⟨j.2.2.1, _, j.2.2.2.2⟩
      simp only [x.map_prod (le j.2.2.2.2) (le t.mem), ofMat_prod, rk_prod] at this ⊢
      obtain rfl | m := Finset.mem_insert.1 m
      exacts [by linarith, by linarith [l k m x]]
  choose t sum using sum
  by_contra! no
  choose K _ _ τ θ pos small large using fun i : Finset J × ℕ => no (t i.1) (1 / (i.2 + 1)) (by positivity)
  let 𝒰 : Ultrafilter (Finset J × ℕ) := .of (Filter.atTop ×ˢ Filter.atTop)
  have t₁ : Filter.Tendsto Prod.fst 𝒰.toFilter .atTop := Filter.tendsto_fst.mono_left (Ultrafilter.of_le _)
  have t₂ : Filter.Tendsto Prod.snd 𝒰.toFilter .atTop := Filter.tendsto_snd.mono_left (Ultrafilter.of_le _)
  have : Unbounded 𝒰.toFilter := ⟨_, t₂⟩
  obtain ⟨V, -⟩ := exists_valuedProd 𝒰 K (.of_forall pos)
  let y := Maass.PPoint.ulim 𝒰 fun i => (τ i).toPPoint
  let x : Maass.PPoint N V.K.Res := ((red.comp V.point).toPPoint ⊤).comp y fun _ _ _ _ => trivial
  have lim {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} (m : N X) :
      Filter.Tendsto (fun i => rk (X.map f) - test (θ i) f (τ i X)) 𝒰 (𝓝 (rk (X.map f) - test 1 f (V.point (y X)))) := by
    have := Maass.PPoint.hasLim (fun i => (τ i).toPPoint) m
    exact ((V.tendsto_test f (fun i => (τ i).toPPoint X) one_pos).congr fun i => by simp only [one_mul]; rfl).const_sub _
  have fin (j : J) : rk (j.2.2.2.1.map j.2.2.1) ≤ rk ((x j.2.2.2.1).map j.2.2.1) := by
    have k := le_of_tendsto_of_tendsto (lim j.2.2.1 (le j.2.2.2.2)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp t₂) ((t₁.eventually_ge_atTop {j}).mono fun i m => by
      refine le_trans ?_ (small i)
      simp only [test_eq_rk _ _ (pos i)]
      exact sum i.1 j (Finset.singleton_subset_iff.1 m) (((redMod (θ i)).toPPoint ⊤).comp (τ i).toPPoint fun _ _ _ _ => trivial).toPSpec)
    obtain ⟨_, _, f, X, m⟩ := j
    have r := rk_mono ((V.point.map_le (y X) f).trans (V.point.mono (y.map_le f (le m))))
    rw [V.point.rk_eq, y.rk_eq (N.map (le m))] at r
    show _ ≤ rk ((red (V.point (y X))).map f)
    rw [← red_map_of_test (r.trans (sub_nonpos.1 k)), red.rk_eq]; exact (sub_nonpos.1 k).trans (test_le_rk_map ..)
  have := point_map h rich x (fun ι κ _ _ f X m => by
    let e := Finite.equivFin ι; let k := Finite.equivFin κ
    have r {M : Lin} [Ranked M] (X : M.Sub ι) : rk ((X.reindex e).map ((Mat.pull k.symm).comp (f.comp (.pull e)))) = rk (X.map f) := by
      rw [← rk_reindex k, reindex_eq_map, reindex_eq_map]; congr 1; ext; simp
    simpa only [x.map_reindex e (le m), r] using fin ⟨_, _, (Mat.pull k.symm).comp (f.comp (.pull e)), X.reindex e, F.toClass.reindex m⟩) f m
  linarith [ge_of_tendsto' (lim f m) fun i => (large i).le, this.ge.trans (rk_map_red_le_test f (V.point (y X)) one_pos)]

instance : GaloisValuations where
  extend {Ω K _ _ _ _ F N} σ h rich := by
    obtain ⟨Ω', _, _, j, τ, e⟩ := h.extend rich σ
    obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h
    obtain ⟨H, E', c, -⟩ := (Theory.out Ω).compositum (I := Unit) (fun _ => E) (fun _ => τ) j.range (fun _ => rich) fun _ _ _ _ m => e m ▸ j.range_self _
    obtain ⟨V, π, k⟩ := exists_valued_galois ⟨H, _, _, inferInstance, isCompact_iff_compactSpace.1 c.isCompact, inferInstance, ⟨E'⟩⟩
    exact ⟨V, π.comp τ fun _ _ X m => SubField.sup_right (SubField.mem_iSup () ⟨X, m, rfl⟩), fun m => by rw [PartialFieldEmb.comp_apply, e m, k]⟩
  loss {Ω _ _ F N ι κ _ _ X} f ε h rich m p := by
    obtain ⟨t, δ, q, small⟩ := exists_small_loss h rich f m p
    have le : F ≤ N := let ⟨_, _, _, _, _, _, ⟨E⟩⟩ := h; E.le
    have c := div_nonneg (rk_nonneg (X.map f)) q.le
    refine ⟨_, _, t.finite, t.finite', t.X, t.f, rk (X.map f) / δ, t.mem, c, fun {K _ _} τ θ pos => ?_⟩
    have z := test_le_rk_map t.f (τ t.X) pos
    rw [← τ.map_map _ (le t.mem), τ.rk_eq (N.map (le t.mem))] at z
    obtain l | l := le_total (rk (t.X.map t.f) - test θ t.f (τ t.X)) δ
    · linarith [small K _ _ τ θ pos l, mul_nonneg c (sub_nonneg.2 z)]
    · linarith [mul_le_mul_of_nonneg_left l c, div_mul_cancel₀ (rk (X.map f)) q.ne', test_nonneg f (τ X) pos.le]

end RankTwoForms.Eigen
