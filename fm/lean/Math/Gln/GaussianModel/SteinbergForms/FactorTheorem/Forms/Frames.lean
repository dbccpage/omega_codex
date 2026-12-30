import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.AnalyticOperators
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.NearbyBuildingPoint
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.Defs
import Gln.GaussianModel.SteinbergForms.Lamination.Labels
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.ProductsOfCells
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.NonVanishing
import Gln.GaussianModel.SteinbergForms.Variety.Dense

namespace SteinbergForms.Factor.Forms

open SteinbergRankThree.Half hiding slash canon gap spread decayingWeightFunction
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology MeasureTheory MulOpposite Function
open SteinbergRankThree (AdicField Bop)
open scoped NNReal Pointwise

noncomputable section

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

variable (K) in
theorem exists_lower [HasLabels K] {Z : Set LeafGroup} (o : IsOpen Z) (b : IsCompact (closure Z)) (n : Z.Nonempty) :
    ∃ L : Label K Hs₂ Γ LeafGroup, L.window = Z ∧ Lower L.toJets := by
  let : MulAction Γ G := .compHom _ Γ.toG
  have : SMulInvariantMeasure Γ G volume := ⟨fun γ _ _ => measure_preimage_mul _ (Γ.toG γ) _⟩
  have e := G.measurePreserving_toGc.measure_preimage o.nullMeasurableSet
  obtain ⟨L⟩ := HasLabels.out (K := K) Γ (G.measurePreserving_toGc.1 o.measurableSet) (e ▸ o.measure_ne_zero _ n)
    (e ▸ measure_ne_top_of_subset subset_closure b.measure_ne_top)
  obtain ⟨L⟩ := (L.push G.measurePreserving_toGc (fun _ _ => map_mul ..) o.measurableSet).nonempty_labelling Hs₂
  exact ⟨.of L o b n, rfl, ⟨fun i u d l => ⟨⟨d, (Finsupp.degree_mono l).trans_lt u.2⟩, rfl⟩⟩⟩

structure Pair {L : Label K (Fin 2 → Hs₂) (Fin 2 → Γ) (Fin 2 → LeafGroup)} {w} (T : L.Source (canonical₂ w)) (F : Fin 2 → Frame K 𝔾 Point) : Prop where
  mem (k : Fin 2) : F k ∈ frames K
  width (k : Fin 2) : (F k).width = Lam.rate • w k
  sites (k : Fin 2) : (F k).sites ⊆ T.sites
  space : T.space = ⨅ k, (F k).space
  ker (k : Fin 2) (z : Hs₂) (ψ : Cell 𝔾) : T.sub (fibreKer L.toCuts k z ψ) = T.space ⊓ (F k).K (point z) ψ

theorem exists_pair {L : Fin 2 → Label K Hs₂ Γ LeafGroup} (d) {w : Fin 2 → Width} (pos : ∀ k, (w k).Pos) (T : ∀ k, (L k).Source (canonical (w k)))
    (a : Pairwise fun k k' => Disjoint (T k).sites (T k').sites) : ∃ (T' : (Label.pi L d).Source (canonical₂ w)) (F : _), Pair T' F ∧
      T'.sites = ⋃ k, (T k).sites ∧ ∀ k, (F k).sites = (T k).sites ∧ (F k).unit = cellUnit (L k).toCuts := by
  let X : DisjointFramings K (Fin 2) := ⟨fun k => ⟨L k, w k, pos k, T k⟩, a⟩
  refine ⟨X.source, fun k => (X k).frame, ⟨fun _ => Framing.frame_mem _, fun k => (X k).frame_width, fun k => (X k).frame_sites.trans_le
    (Set.subset_iUnion (fun k => (T k).sites) k), X.space_eq.trans (iInf_congr fun k => (X k).frame_space.symm), fun k z ψ => ?_⟩, rfl,
    fun k => ⟨(X k).frame_sites, (X k).frame_unit⟩⟩
  have := X.sub_ker_cell (1, z) k ψ
  rwa [show Lam.place 1 z = point z by simp [Lam.place]] at this

variable (K) in
theorem exists_pairs [HasLabels K] {ι : Type} [Finite ι] [Inhabited ι] {w : ι → Fin 2 → Width} (pos : ∀ i k, (w i k).Pos) {W : Set (Fin 2 → LeafGroup)} (c : IsCompact W)
    {A : Set Site} (a : A.Countable) : ∃ L : Label K (Fin 2 → Hs₂) (Fin 2 → Γ) (Fin 2 → LeafGroup), Lower L.toJets ∧ W ⊆ L.window ∧
      ∃ (T : ∀ i, L.Source (canonical₂ (w i))) (F : ι → _), (∀ i, Pair (T i) (F i) ∧ Disjoint A (T i).sites) ∧ (∀ i i' k, (F i k).unit = (F i' k).unit) ∧
        ∀ i i' k k', k ≠ k' → Disjoint (F i k).sites (F i' k').sites := by
  obtain ⟨Z, o, sub, b⟩ := exists_isOpen_superset_and_isCompact_closure ((isCompact_iUnion fun k => c.image (continuous_apply k)).insert 1)
  obtain ⟨L, rfl, low⟩ := exists_lower K o b ⟨1, sub (.inl rfl)⟩
  choose C _ small using fun x : ι × Fin 2 => L.exists_dim_shrink_le (canonical (w x.1 x.2))
  obtain ⟨r, p, one, l⟩ := ((eventually_le_nhds (one_pos (α := ℝ))).and (eventually_all.2 fun x =>
    ((continuous_const_mul (C x)).tendsto' 0 0 (by simp)).eventually_le_const one_pos)).exists_gt
  obtain ⟨e, rfl, -⟩ := L.exists_part p one Set.countable_empty
  choose T _ using fun x => (L.shrink e).exists_source _ ((small x e).trans (ENNReal.ofReal_le_one.2 (l x))) Set.countable_empty
  have all := Set.countable_iUnion (T · |>.countable)
  obtain ⟨g, d⟩ := Site.exists_disjoint all a
  obtain ⟨g', d'⟩ := Site.exists_disjoint all (a.union (all.image g))
  have le (g : Equiv.Perm Site) (x) := Set.image_mono (f := g) (Set.subset_iUnion (T · |>.sites) x)
  have apart (x y) : Pairwise fun k k' => Disjoint (![g, g'] k '' (T x).sites) (![g, g'] k' '' (T y).sites) := fun k k' n => by
    have this (x y) := d'.mono (le_sup_of_le_right (le g x)) (le g' y)
    fin_cases k <;> fin_cases k'; exacts [(n rfl).elim, this x y, (this y x).symm, (n rfl).elim]
  obtain ⟨M, low, T, far, apart⟩ : ∃ M : Fin 2 → Label K Hs₂ Γ LeafGroup, (∀ k, Lower (M k).toJets ∧ (M k).window = L.window) ∧
      ∃ T : ∀ i k, (M k).Source (canonical (w i k)), (∀ i k, Disjoint A (T i k).sites) ∧ ∀ i i', Pairwise fun k k' => Disjoint (T i k).sites (T i' k').sites :=
    ⟨fun k => (L.shrink e).copy (![g, g'] k), fun _ => ⟨⟨low.out⟩, rfl⟩, fun i k => (T (i, k)).copy (![g, g'] k),
      fun i => Fin.forall_fin_two.2 ⟨d.mono_right (le g (i, 0)), d'.mono le_sup_left (le g' (i, 1))⟩, fun i i' k k' n => apart (i, k) (i', k') n⟩
  choose T' F pair sites eq using fun i => exists_pair (L := M) (fun k k' n => (apart default default n).mono (Set.union_subset (T _ k).label_subset (T _ k).chart_subset)
    (Set.union_subset (T _ k').label_subset (T _ k').chart_subset))
    (pos i) (T i) (apart i i)
  refine ⟨_, ⟨fun i u x l => ?_⟩, by exact fun x m k _ => (low k).2.ge (sub (.inr (Set.mem_iUnion.2 ⟨k, x, m, rfl⟩))), T', F,
    fun i => ⟨pair i, sites i ▸ Set.disjoint_iUnion_right.2 (far i)⟩, fun i i' k => (eq i k).2.trans (eq i' k).2.symm,
    fun i i' k k' n => by rw [(eq i k).1, (eq i' k').1]; exact apart i i' n⟩
  choose v h using fun k => (low k).1.out i (u k) (x.split k) fun y => l ⟨k, y⟩
  exact ⟨v, Finsupp.ext fun y => DFunLike.congr_fun (h y.1) y.2⟩

theorem eq_zero_of_disc {L : Cuts K Hs₂ LeafGroup} {s} (e : L.only .univ s = s) {y r t} (p : 0 < r) (q : 0 < t)
    (h : ∀ z ∈ disc y r, L.app (fun i => taylorPoly (expo t i) z) s = 0) : s = 0 := by
  classical
  obtain ⟨R, ry⟩ := exists_region y
  obtain ⟨b, l⟩ := Cuts.exists_le e
  have w := (isMetric_stair (σ := σ) (H := LeafGroup) (P := Hs₂) b).1
  obtain ⟨A, up⟩ := w.le (R + 1) 1
  refine Jets.eq_zero_of_bdd ry fun u => ?_
  obtain ⟨M, deep⟩ := exists_lt_nsmul q (A + 1 - u)
  have tiny : (r ⊓ (ℓ : ℝ≥0)⁻¹ ^ (R + 1)) * height y < 1 := (mul_le_mul_left inf_le_right _).trans_lt (inv_pow_mul_height_lt ry R.lt_add_one)
  obtain ⟨δ, pδ, small⟩ := small_of_jets ry (lt_min p (pow_pos (inv_pos.2 ell_pos) (R + 1))) M
  obtain ⟨S, sub, cover⟩ := (isCompact_closedBall (0 : Var Hs₂ → ℚ_[ℓ]) (r ⊓ (ℓ : ℝ≥0)⁻¹ ^ (R + 1) : ℝ≥0)).elim_nhds_subcover (Metric.closedBall · δ)
    fun a _ => Metric.closedBall_mem_nhds a pδ
  choose z near eq using fun a : S => exists_mem_disc tiny (x := fun v => algebraMap _ Cl (a.1 v)) fun v =>
    (nnnorm_algebraMap' ..).trans_le ((nnnorm_le_pi_nnnorm a.1 v).trans (mem_closedBall_zero_iff.1 (sub _ a.2)))
  obtain ⟨c, low⟩ := (IsCount.expo (σ := σ) t).size_le_pow (div_pos pδ (pow_pos ell_pos (R + 1)))
  refine Cuts.Le.bdd (ρ := fun i g y => if y ∈ region Hs₂ R then size u i else stair b i g y) ?_ (.of_forall fun _ _ _ _ k => (ite_eq_left k).le)
  refine (Cuts.Models.var (L := L) ()).le (s := fun _ => s) (fun _ => w) (fun _ => l) ?_
  filter_upwards [eventually_all.2 fun a => ((Cuts.Models.var (L := L) ()).app (isOper_taylorPoly (.expo t) (z a))).null (s := fun _ => s)
    (h _ (disc_mono inf_le_left (near a))) fun _ => stair b] with 𝕜 null
  filter_upwards [eventually_all.2 null, Cuts.shadow_obeys ..] with x null ⟨_, _, bound⟩ R' ε pε
  filter_upwards [eventually_all.2 (null · R (A + c)), up, bound () R', bound () (R + 1), low, mul_size_le ℓ (lt_add_one A), eventually_exponent_nat_mul M t,
    inv_pow_exponent_le_size (s := M * t) (t := u - (A + 1)) (by rw [nsmul_eq_mul] at deep; linarith)] with i null up b' b low const mul deep v k
  refine le_mul_of_one_le_of_le (one_le_size.2 pε.le) ?_
  split_ifs with rv
  swap; exact b'.2 v k
  obtain ⟨d, -, ge, le, g, o, eg⟩ := exists_scale (ρ := 1) (size_pos A i) (Sec_mono le_rfl (by simpa only [Pi.one_apply, mul_one] using! up) b)
  grw [eg, Pi.smul_apply, nnnorm_smul, le, const, small (.range z) (fun a l => ?_) 𝕜 (expo t i) g o (Set.forall_mem_range.2 fun a α l => ?_) v rv,
    ← mul, deep, ← size_add, add_sub_cancel]
  · obtain ⟨a', i, j⟩ := Set.mem_iUnion₂.1 (cover (mem_closedBall_zero_iff.2 l))
    exact ⟨_, ⟨⟨a', i⟩, rfl⟩, fun v => by
      rw [eq, ← map_sub, nnnorm_algebraMap']; exact (nnnorm_le_pi_nnnorm (a' - a) v).trans (mem_closedBall_iff_norm'.1 j)⟩
  obtain ⟨_, fn⟩ := exists_isFn_taylorPoly (expo t i) (z a) (x.f i ())
  have := (hasse_mem ⟨fn, null a⟩ α).2 _ (disc_subset_region ry tiny (near a))
  simp only [hasse_eq fn] at this
  rw [SteinbergRankThree.Lam.coeff_taylorPoly, ite_eq_left l, eg, o.1.taylor_smul, map_smul, nnnorm_smul] at this
  refine le_of_mul_le_mul_left ((mul_le_mul_left ge _).trans (this.trans ?_)) (size_pos A i)
  grw [size_add, low, pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) l.le, mul_assoc, ← mul_pow, div_mul_cancel₀ _ (pow_pos ell_pos _).ne']

open Lists in
theorem frequently_point {S : Variety K 𝔾 Point} (e : S.frames = frames K) (y : Hs₂) {r} (p : 0 < r) : ∃ᶠ x in S.generic, x ∈ point '' disc y r := by
  classical
  refine S.ground.frequently_generic fun T i => Cell.thin_ne_zero.frequently.mono fun α ne => ?_
  obtain ⟨A, g, rfl⟩ := e.le i
  obtain ⟨u, t, i⟩ := Cell.ne_zero.1 ne
  obtain ⟨c, w, δ, k⟩ : ∃ c ∈ A.label.window, ∃ δ, onLeaf (toTranslationGroup δ) c = g * u := by
    obtain ⟨δ, c, k⟩ := exists_mul_groupInclusion_eq (g * u)⁻¹
    obtain ⟨δ, c, k⟩ : ∃ δ c, (LeafGroup.toTranslationGroup c)⁻¹ * toTranslationGroup δ = g * u := ⟨δ⁻¹, c, by simpa using congrArg (·⁻¹) k⟩
    obtain ⟨γ, w, -⟩ := (IsLamination.cocompact (P := Hs₂) (Γ := Γ) A.label.isOpen_window A.label.nonempty).choose_spec c y
    exact ⟨_, w, γ * δ, by simp [← k, onLeaf, smul_G, mul_assoc]⟩
  have o : IsOpen {c | (onLeaf (toTranslationGroup δ) c, t) ∈ g • α} := (g • α).isOpen.preimage ((continuous_onLeaf _).prodMk continuous_const)
  have := A.source.sub_iInf fun z : disc y r => full_cellKer (L := A.label.toCuts) (point z) (g • α : Cell 𝔾)
  refine le_bot_iff.1 (le_trans (le_inf (iInf₂_le_of_le _ ⟨y, by simp, rfl⟩ (A.source.sub_le _)) (le_iInf fun z : disc y r => iInf₂_le_of_le _ ⟨z.1, z.2, rfl⟩ le_rfl))
    (this.ge.trans ((A.source.sub_sections_inf _).ge.trans ((A.source.sub_mono fun s h => ?_).trans A.source.sub_bot.le))))
  obtain ⟨ρ, pρ, back⟩ : ∃ ρ > 0, ∀ z ∈ disc (unitMat δ • y) ρ, (unitMat δ)⁻¹ • z ∈ disc y r := by
    obtain ⟨R, ry⟩ := exists_region (unitMat δ • y)
    have tiny := inv_pow_mul_height_lt ry R.lt_add_one
    obtain ⟨Q, b⟩ := (eventually_all.2 fun v => exists_le_of_isFn (𝕜 := ⊥) ((isFn_coord v).comp (isFn_pair_smul isFn_id (unitMat δ)⁻¹)) R).exists
    obtain ⟨ρ, pρ, l⟩ := exists_pos_mul_lt p Q
    exact ⟨_, mul_pos (pow_pos (inv_pos.2 ell_pos) (R + 1)) (lt_min one_pos pρ), fun z i v => by
      simpa only [inv_smul_smul] using ((b v).1.nnnorm_sub_le tiny (fun x i => (b v).2 x (disc_subset_region ry tiny i)) inf_le_left i).trans
        ((mul_le_mul_right inf_le_right _).trans l.le)⟩
  obtain ⟨τ, pτ, thin⟩ := (eventually_all.2 fun j => eventually_le_nhds (Cell.pos i j)).exists_gt
  refine Label.eq_zero_of_only h.1 o ⟨c, by rw [Set.mem_ofPred, k]; exact Cell.mem_translate.2 (by simpa : (g⁻¹ * (g * u), t) ∈ α), w⟩ (eq_zero_of_disc (y := unitMat δ • y) (Cuts.only_univ_cut o.measurableSet s) pρ pτ fun z n => ?_)
  have zero := (only_mem_pointIdeal o.measurableSet).1 (mem_cellKer.1 ((Submodule.mem_iInf _).1 h.2 ⟨_, back z n⟩) (toTranslationGroup δ) z
    (by rw [← point_smul, smul_inv_smul]) t _ o.measurableSet fun _ => id)
  have a := isOper_taylorPoly (σ := σ) (.expo τ) z
  have b := Cells.isOper_stair (σ := σ) {t} z
  rw [← Jets.app_congr (a.comp b) a, Jets.app_comp a b, Module.End.mul_apply, ← Cuts.only_app _ b, ← jetsOn_apply, zero, map_zero]
  filter_upwards [eventually_all.2 fun j => scaledExponent_mono (thin j)] with i l f _
  rw [← expand_low, Cells.expand_expand, Finset.inter_eq_left.2 fun d h => mem_staircaseJets.2 ⟨_, Finset.mem_singleton_self _, fun j => ?_⟩]
  exact (Finset.single_le_sum (by simp) (Finset.mem_univ j)).trans_lt ((Cells.sum_orders d).trans_lt ((mem_lowJets.1 h).trans_le (l j)))

end

end SteinbergForms.Factor.Forms
