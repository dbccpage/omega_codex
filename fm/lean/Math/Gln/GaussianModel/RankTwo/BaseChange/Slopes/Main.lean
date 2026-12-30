import Gln.GaussianModel.RankTwo.BaseChange.Slopes.HeightCompatibility
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Absorption
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.EvenSystems
import Gln.GaussianModel.RankTwo.BaseChange.Values.FunctionField

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {E k : Lin} [Tensor E] [Tensor k] [Complete E] [Complete k] (S : Surf E) (f : SitedFieldEmbedding E k) {ι : Type} [Finite ι] {X : Sys (Fun E)}
  {Y : (Fun E).Sub ι} {a : Fin 2 → ℝ} {u v D ε Λ : ℝ}

theorem const_map (h : S.V.const Y) : (Fun.const k).range (Fun.map f Y) := by
  rw [S.const_eq] at h; obtain ⟨Y, -, rfl⟩ := h; simp

theorem field_map (h : S.V.field Y) : S.fieldOver f (Fun.map f Y) := SubField.sup_right ⟨Y, h, rfl⟩

theorem rawHull_map (h : S.V.const Y) (A) (l : 0 ≤ Λ) : rawHull (Fun.const k).range Λ (Fun.map f Y) (Fun.map f A) = rawHull S.V.const Λ Y A := by
  rw [S.const_eq] at h ⊢; obtain ⟨Y, -, rfl⟩ := h; rw [Fun.map_const, Fun.rawHull_map _ _ _ l]

def ext : Ext S.V.const S.V.field ((Fun.const k).range.preimage (S.fieldOver f).incl) :=
  Ext.toLin ⟨(Fun.map f).toPartialFieldEmb _, S.V.le, const_map S f, fun n _ => rawHull_map S f n _⟩ le_sup_left fun _ _ _ => field_map S f

abbrev lift (X : Sys (Fun E)) : Sys (Fun k) := X.map ((Fun.map f).toPartialFieldEmb S.V.field).toPPoint

theorem over_lift (x : X.Over S.V.const S.V.field) : (lift S f X).Over (Fun.const k).range (S.fieldOver f) :=
  x.map _ S.V.le (fun _ => const_map S f) fun _ => field_map S f

variable [IsRich k] (i : Fin 2)

instance : Plenty ((Fun.const k).range.preimage (S.fieldOver f).incl) := plenty le_sup_left (Fun.const k).rich_range.packings (S.swaps_fieldOver f)

theorem dense (X : (S.fieldOver f).lin.Sub ι) : ((ext S f).frames (fibre S.V i)).finiteHeightClass.closure X := by
  let N : SubField (S.fieldOver f).lin := ⟨((ext S f).frames (fibre S.V i)).finiteHeightClass.closure, Class.closed_closure _, fun g _ h =>
    map_mem_closure (perm g).continuous h fun X ⟨c, h⟩ => ⟨c, fun _ _ p q => ((Frames.gauge _ p q).perm g X).trans_le (h p q)⟩⟩
  suffices h : S.fieldOver f ≤ N.image (S.fieldOver f).incl from (SubField.preimage_image _).le (h ((S.fieldOver f).incl_mem X))
  refine sup_le (fun _ _ Y c => ?_) fun _ _ _ ⟨Y, y, e⟩ => ⟨_, (ext S f).mem_closure i y, (SubField.incl_toLin (field_map S f y)).trans e⟩
  obtain ⟨Y, rfl⟩ := (S.fieldOver f).exists_incl (SubField.sup_left c)
  exact ⟨Y, Class.le_closure _ ⟨0, Frames.le_const _ c⟩, rfl⟩

def height : Height (Fun.const k).range (S.fieldOver f) :=
  letI := ((ext S f).frames (fibre S.V i)).world fun _ _ => dense S f i
  { L := (S.fieldOver f).lin, emb := (S.fieldOver f).toLin, le := le_sup_left
    neutral c := Frames.Computes.neutral (𝓐 := (ext S f).frames (fibre S.V i)) (Frames.height_le_iff _) <| by
      rwa [SubField.preimage_apply, (S.fieldOver f).incl_toLin (SubField.sup_left c)] }

theorem skewHt_map {Y : (Fun E).Sub Unit} (y : S.V.field Y) (u0 : 0 < u) (v0 : 0 < v) :
    skewHt u v ((height S f i).emb (Fun.map f Y)) = skewHt u v ((S.V.height i).emb Y) :=
  letI := ((ext S f).frames (fibre S.V i)).world fun _ _ => dense S f i
  have := good_neBot S.V i v0
  (Frames.Computes.skewHt (𝓐 := (ext S f).frames (fibre S.V i)) (Frames.height_le_iff _) u0.le v0 _).trans
    (add_left_cancel (tendsto_nhds_unique (count S.V i y u0.le v0).1 ((ext S f).cost_tendsto_tilt_frameExtension (fibre S.V i) y u0.le v0))).symm

attribute [irreducible] height

theorem eventually_even (d : 0 ≤ D) (e : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, ∀ {X}, X.Over S.V.const S.V.field → (S.V.height i).Even X D η η → (height S f i).Even (lift S f X) D ε ε := by
  obtain ⟨δ, δ0, δ1, δ₂, δ₃⟩ := exists_small ((small (ε := 1) id).and <| (small (ε := ε) (66 * · * (D + 1))).and (small (ε := ε) (10 * ·)))
  filter_upwards [small (ε := δ ^ 2 * (D + 1)) id, small (ε := δ ^ 2) id] with η e₁ e₂ X x h
  have n := S.V.le x.source; have a := x.kernel
  have n' := field_map S f n; have a' := field_map S f a
  refine Height.Even.mono ((Height.even_sys _ (const_map S f x.source) a').2 (isEven_of_skew (h.mono e₁ e₂) (Height.neutral _ x.source)
    (Height.neutral _ (const_map S f x.source)) d (lt_add_one D) δ0 δ1 (x.pos.trans_eq ?_) ?_ fun u p v q => ?_)) δ₂ δ₃
  · rw [PartialRankEmbedding.exc_apply_apply _ n' a', Emb.excess_hom_eq, Sys.rank]
  · rw [PartialRankEmbedding.exc_apply_apply _ n' a', PartialRankEmbedding.exc_apply_apply _ n a, Emb.excess_hom_eq]
  · rw [← PHom.map_inf _ n' a', ← PHom.map_inf _ n a, ← Hom.map_inf, skewHt_map S f i (Class.inf _ n a) p q]

theorem eventually_box (p : ∀ i, 0 < a i) (e : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, ∀ {W}, Height.IsBox S.V.height W a η η → Height.IsBox (height S f) (fun i => lift S f (W i)) a ε ε := by
  filter_upwards [eventually_all.2 fun i => eventually_even S f i (p i).le e, eventually_all.2 fun i => eventually_even S f i le_rfl e] with η h z W b
  exact ⟨fun i => over_lift S f (b.over i), fun i => h i (b.over i) (b.same i), fun n => z _ (b.over _) (b.other n)⟩

theorem exists_hull (p : ∀ i, 0 < a i) : ∃ (H : Sys (Fun k) → ℝ → ℝ) (l : Filter ((Fin 2 → Sys (Fun k)) × ℝ)), l.NeBot ∧
    (∀ ε > 0, ∀ᶠ q in l, Height.IsBox (height S f) q.1 a ε ε ∧ 0 < q.2) ∧
    (∀ {X Λ}, X.Over (Fun.const k).range (S.fieldOver f) → 0 ≤ Λ → Tendsto (fun q => ((∏ i, q.1 i) * X).hull (Fun.const k).range (Λ * q.2) / q.2) l (𝓝 (H X Λ))) ∧
    ∀ {X Λ}, X.Over S.V.const S.V.field → 0 ≤ Λ → H (lift S f X) Λ = S.V.hull X a Λ := by
  choose! W κ h using fun (q : Finset (Sys (Fun E) × ℝ) × ℝ) (e : 0 < q.2) => S.V.exists_pad q.1 p e
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le ((atTop : Filter (Finset (Sys (Fun E) × ℝ))) ×ˢ 𝓝[>] (0 : ℝ))
  have snd := tendsto_snd.mono_left le
  replace h := (snd.eventually self_mem_nhdsWithin).mono h
  let 𝒱 := 𝒰.map fun q => (fun i => lift S f (W q i), κ q)
  have box (ε) (e : 0 < ε) : ∀ᶠ q in 𝒱.toFilter, Height.IsBox (height S f) q.1 a ε ε ∧ 0 < q.2 :=
    (h.and (snd.eventually (eventually_box S f p e))).mono fun _ ⟨h, b⟩ => ⟨b h.1, h.2.1⟩
  have lim (X : Sys (Fun k)) (Λ) (x : X.Over (Fun.const k).range (S.fieldOver f)) (l : 0 ≤ Λ) :
      ∃ c, Tendsto (fun q : (Fin 2 → Sys (Fun k)) × ℝ => ((∏ i, q.1 i) * X).hull (Fun.const k).range (Λ * q.2) / q.2) 𝒱 (𝓝 c) :=
    ((isCompact_Icc (a := 0) (b := Λ)).ultrafilter_le_nhds (𝒱.map _) <| le_principal_iff.2 <| (box 1 one_pos).mono fun q ⟨b, κ0⟩ =>
      ⟨div_nonneg (Sys.hull_nonneg (mul_nonneg l κ0.le)) κ0.le,
        (div_le_iff₀ κ0).2 (((Sys.Over.prod fun i _ => b.over i).mul x).hull_le (mul_nonneg l κ0.le))⟩).imp fun _ => And.right
  choose! H lim using lim
  refine ⟨H, 𝒱, inferInstance, box, lim _ _, fun {X Λ} x l => tendsto_nhds_unique (lim _ _ (over_lift S f x) l) (tendsto_map' (Metric.tendsto_nhds.2 fun ε e => ?_))⟩
  filter_upwards [h, snd.eventually (small (ε := ε / 2) id), (tendsto_fst.mono_left le).eventually (eventually_finset_mem_atTop (X, Λ))] with q ⟨b, κ0, h⟩ s m
  have o := Sys.Over.prod (s := .univ) fun i _ => b.over i
  have eq : (lift S f ((∏ i, W q i) * X)).hull (Fun.const k).range (Λ * κ q) = ((∏ i, W q i) * X).hull S.V.const (Λ * κ q) :=
    (Sys.hull_sys ..).trans (congrArg₂ _ (rawHull_map S f (o.mul x).source _ (by positivity)) ((Fun.map f).excess_hom_eq ..))
  simp only [Function.comp, lift, ← Sys.map_prod _ S.V.le fun i _ => b.over i, ← Sys.map_mul _ S.V.le o x]
  exact eq ▸ ((h _ m x l).trans s).trans_lt (half_lt_self e)

theorem exists_variety : ∃ V : Variety (Fun k) (Fin 2), V.const = (Fun.const k).range ∧ V.field = S.fieldOver f ∧ ∀ {Y : (Fun E).Sub Unit} {u v} (i),
    S.V.field Y → 0 < u → 0 < v → skewHt u v ((V.height i).emb (Fun.map f Y)) = skewHt u v ((S.V.height i).emb Y) := by
  choose! H l ne box lim old using fun a => exists_hull (a := a) S f
  have r := (Fun.const k).rich_range
  refine ⟨⟨_, _, le_sup_left, r.packings, S.swaps_fieldOver f, height S f, fun X a => H a X, fun {a Λ} p L => ?_, fun {a ε} s p e => ?_, fun {X a Λ ε} x p L e => ?_⟩,
    rfl, rfl, fun i => skewHt_map S f i⟩
  · rw [← S.V.hull_one p L, ← old a p .one L, lift, Sys.map_one]
  · have := ne a p
    obtain ⟨q, b, h⟩ := ((box a p ε e).and ((eventually_all_finset s).2 fun q _ => eventually_imp_distrib_left.2 fun x => eventually_imp_distrib_left.2 fun L =>
      (lim a p (X := q.1) (Λ := q.2) x L).eventually (Metric.closedBall_mem_nhds _ e))).exists
    exact ⟨_, _, b.1, b.2, h⟩
  have := ne a p
  obtain ⟨N, Y, rfl⟩ := X.exists_rep
  obtain ⟨n, y, pos⟩ := Sys.over_sys.1 x
  obtain ⟨δ, d, d1, d₂⟩ := exists_small ((small (ε := 1 / 2) id).and (small (ε := exc N Y * ε) (· * (exc N Y + 3 + 6 * (Λ + 2))) (by simpa using mul_pos pos e)))
  dsimp at d1
  obtain ⟨R, cR, oY⟩ := exists_on Y
  obtain ⟨A, P, fA, flat, -, dis, oA, h⟩ := S.exists_presents (fun _ : Unit => y) cR d
  obtain ⟨C, ⟨c₁, c₂⟩, -⟩ := h ()
  have oA := (Fun.map f).on (On.compl oA dis)
  have r0 := sub_pos.2 flat.pos
  obtain ⟨A', sub, near⟩ := Metric.mem_closure_iff.1 (S.dense fA) _ (mul_pos d r0)
  have rA := abs_le.1 ((abs_rk_sub_le ..).trans (near.le.trans (mul_le_mul_of_nonneg_right d1 r0.le)))
  have r1 : 0 < 1 - rk A' := by linarith
  have close : dist (Fun.map f A' ⊔ Fun.const k C) (Y ⊔ Fun.map f A) ≤ 6 * δ * (1 - rk A) := by
    have a₁ := (flat.map f).le C
    have a₂ := dist_eq_two_mul_excess (Fun.const k C ⊔ Fun.map f A) (Y ⊔ Fun.map f A)
    have a₃ := dist_sup_sup (Fun.const k C) (Fun.map f A') (Fun.const k C) (Fun.map f A)
    rw [pow_unit, sup_comm, Emb.rk_eq] at c₁
    rw [exc, Emb.rk_eq] at a₁
    rw [rankModulo_sup_sup_right, (On.indep_compl oY oA).rk_sup, Emb.rk_eq] at a₂
    rw [dist_self, Emb.dist_eq, dist_comm A'] at a₃
    rw [sup_comm (Fun.map f A')]
    linear_combination dist_triangle (Fun.const k C ⊔ Fun.map f A') (Fun.const k C ⊔ Fun.map f A) (Y ⊔ Fun.map f A) + a₁ + a₂ + a₃ + 2 * c₁ + near.le +
      (1 - rk A) * (c₂ + d.le)
  have oZ : (sys ⊤ A').Over S.V.const S.V.field := Sys.over_sys.2 ⟨Class.top _, sub.1, by rwa [excess_top_unit]⟩
  obtain ⟨t, t0, h⟩ := exists_box (Λ := Λ + 2) S.V (Change.rational_of_subsheaf (Class.top _) sub.1 (by rwa [excess_top_unit]) (by rwa [top_inf_eq])).1 p (by linarith) d
  obtain ⟨η, η0, b'⟩ := exists_small (eventually_box S f (fun _ => t0) e)
  obtain ⟨W, b, hi, lo⟩ := h η η0
  refine ⟨_, _, fun _ => t0, b' b, ?_⟩
  have oW := Sys.Over.prod (s := .univ) fun i _ => b.over i
  have L0 : 0 ≤ (Λ + 2) * t ^ 2 := by positivity
  rw [← old a p (oZ.mul oW) L0, lift, Sys.map_mul _ S.V.le oZ oW] at hi
  rw [← old a p oW L0] at lo
  simp only [lift, ← Sys.map_prod _ S.V.le fun i _ => b.over i, Finset.prod_const, Finset.card_fin]
  replace oW := over_lift S f oW; replace oZ := over_lift S f oZ
  simp only [lift, Sys.map_sys ((Fun.map f).toPartialFieldEmb S.V.field).toPPoint (Class.top _) sub.1] at oW oZ hi lo
  generalize (∏ i, W i).map ((Fun.map f).toPartialFieldEmb S.V.field).toPPoint = B at oW hi lo ⊢
  change (sys (Fun.map f ⊤) (Fun.map f A')).Over _ _ at oZ
  change H a (sys (Fun.map f ⊤) (Fun.map f A') * B) _ < _ at hi
  rw [Lax.map_top] at oZ hi
  have ev := (box a p 1 one_pos).mono fun q h => And.intro (Sys.Over.prod (s := .univ) fun i _ => h.1.over i) h.2
  have m₁ := le_of_tendsto_of_tendsto (lim a p (Λ := Λ * t ^ 2) (x.mul oW) (by positivity)) (lim a p (x.mul oW) L0) (ev.mono fun q ⟨_, κ0⟩ => by dsimp; gcongr; linarith)
  have m₂ := le_of_tendsto_of_tendsto (lim a p oW L0) (lim a p (oZ.mul oW) L0) (ev.mono fun q ⟨o, κ0⟩ => div_le_div_of_nonneg_right
    ((Sys.hull_le_mul r (o.mul oW).source oZ (by positivity)).trans_eq (by rw [mul_assoc, mul_comm B])) κ0.le)
  have m₃ := le_of_tendsto_of_tendsto ((((lim a p (x.mul oW) L0).sub (lim a p oW L0)).const_mul (exc N Y)).const_mul (1 - rk A))
    ((((lim a p (oZ.mul oW) L0).sub (lim a p oW L0)).const_mul (1 - rk A')).add_const ((Λ + 2) * t ^ 2 * (6 * δ * (1 - rk A)))) <| ev.mono fun q ⟨o, κ0⟩ => by
      have := unnormalizedHull_le_of_presents r (o.mul oW) n ((Fun.const k).range_self C) oY oA (mul_nonneg L0 κ0.le) (Fun.map f A')
      grw [close] at this
      simp only [Emb.rk_eq, mul_left_comm _ (∏ i, q.1 i)] at this
      linear_combination this / q.2 + mul_div_cancel_right₀ ((Λ + 2) * t ^ 2 * (6 * δ * (1 - rk A))) κ0.ne'
  refine le_of_mul_le_mul_left ?_ (mul_pos r0 pos)
  linear_combination m₃ + (1 - rk A) * exc N Y * (m₁ + m₂ + hi.le) + (1 - rk A') * (hi.le + lo.le) + 2 * δ * t ^ 2 * rA.2 + (1 - rk A) * t ^ 2 * d₂

theorem exists_change : ∃ T, S.IsChange T f := by
  obtain ⟨V, c, F, skew⟩ := exists_variety S f
  let e : Change S.V V := .ofSkew ((Fun.map f).toPartialFieldEmb _) (fun h => c ▸ const_map S f h) (fun h => F ▸ field_map S f h)
    (fun l h => F.le.trans (sup_le (c ▸ l) fun _ _ _ ⟨Y, y, e⟩ => e ▸ h _ Y y)) (fun n _ l => c ▸ rawHull_map S f n _ l) skew
  let N : SubField (Fun k) := ⟨V.Subsheaf.closure, Class.closed_closure _, fun g _ h =>
    map_mem_closure (perm g).continuous h fun X h => ⟨V.field.perm_mem g h.1, fun i => (V.height i).emb.map_perm g h.1 ▸ (subbundle_perm_iff g).2 (h.2 i)⟩⟩
  refine ⟨⟨V, c, fun y => e.generate (F := N) (fun _ _ _ c => ?_) (fun _ _ Y y => ?_) y⟩, e, rfl⟩
  · exact Class.le_closure _ ⟨V.le c, fun i => ((V.height i).neutral c).1⟩
  · exact map_mem_closure (Fun.map f).continuous (S.dense y) fun X h => ⟨e.field h.1, fun i => (e.bdl i h.1).2 (h.2 i)⟩

end RankTwoForms.Slopes
