import Gln.GaussianModel.QuaternionForms.Tree.GenericPoints

noncomputable section
namespace QuaternionForms.Ram
open Set Function MeasureTheory Topology Filter
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F E D B R : Type} [VField F] [VComplete F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  {S : Scaling F D} (Δ : Disc S) {φ ψ : C(inertia D, ℝ)} {σ : inertia D} {μ : Measure D} {r s α β : ℝ}

def positivePartProfile (φ : C(inertia D, ℝ)) : Profile D := .of (extend Subtype.val φ 0)

theorem prof_apply (σ : D) : positivePartProfile φ σ = if h : pos σ = 0 then max (φ ⟨σ, mem_inertia.2 h⟩) 0 else 0 := by
  have k := HasCompactSupport.of_compactSpace φ
  rw [positivePartProfile, Profile.of_apply (f := extend Subtype.val φ 0) (k.continuous_extend_zero Scaled.Discrete.isOpen φ.continuous) (k.extend_zero continuous_subtype_val)]
  split_ifs with h
  · exact congrArg (max · 0) (Subtype.val_injective.extend_apply φ 0 ⟨σ, h⟩)
  · rw [extend_apply'] <;> simp [h]

theorem tsupport_prof_subset_image : tsupport (positivePartProfile φ) ⊆ Subtype.val '' tsupport φ :=
  closure_minimal (fun σ m => by
    rw [mem_support, prof_apply] at m
    split_ifs at m with h
    exacts [⟨⟨σ, h⟩, subset_tsupport _ (fun z => by simp [z] at m), rfl⟩, (m rfl).elim]) ((isClosed_tsupport φ).isCompact.image continuous_subtype_val).isClosed

def onI (μ : Measure D) : Measure (inertia D) := μ.comap Subtype.val

theorem emb : MeasurableEmbedding (Subtype.val : inertia D → D) := .subtype_coe measurableSet_inertia
theorem map_measureOnInertia (μ : Measure D) : (onI μ).map Subtype.val = μ.restrict (inertia D) := map_comap_subtype_coe measurableSet_inertia μ
@[simp] theorem measureOnInertia_univ : onI μ univ = μ (inertia D) := by simpa [emb.map_apply] using congr($(map_measureOnInertia μ) univ)
theorem isFinite_measureOnInertia : IsFiniteMeasure (onI μ) ↔ μ (inertia D) ≠ ∞ := by simp [isFiniteMeasure_iff, lt_top_iff_ne_top]

theorem lintegral_prof_eq_lintegral_onI : ∫⁻ σ, .ofReal (positivePartProfile φ σ) ∂μ = ∫⁻ σ, .ofReal (φ σ) ∂onI μ := by
  rw [← setLIntegral_eq_of_support_subset (s := inertia D) (support_subset_iff'.2 (by simp +contextual [prof_apply])), ← map_measureOnInertia, emb.lintegral_map]
  simp [prof_apply]

def du (μ : Measure D) : Dual (inertia D) := fn (onI μ)

def ev (μ : Measure D) (φ : C(inertia D, ℝ)) : ℝ := (∫⁻ σ, .ofReal (positivePartProfile φ σ) ∂μ).toReal - (∫⁻ σ, .ofReal (positivePartProfile (-φ) σ) ∂μ).toReal

theorem measureFunctional_apply : du μ φ = if μ (inertia D) = ∞ then 0 else ev μ φ := by
  split_ifs with h
  · simp [du, fn, isFinite_measureOnInertia, h]
  have := isFinite_measureOnInertia.2 h
  simpa [du, fn_apply, ev, lintegral_prof_eq_lintegral_onI] using integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_cont φ.continuous)

theorem ofReal_measureFunctional (h : μ (inertia D) ≠ ∞) (p : 0 ≤ φ) : 0 ≤ du μ φ ∧ .ofReal (du μ φ) = ∫⁻ σ, .ofReal (positivePartProfile φ σ) ∂μ := by
  have := isFinite_measureOnInertia.2 h
  rw [du, fn_apply, lintegral_prof_eq_lintegral_onI]; exact ⟨integral_nonneg p, ofReal_integral_eq_lintegral_ofReal integrable_cont (ae_of_all _ p)⟩

theorem measureFunctional_one (h : μ (inertia D) = .ofReal s) (p : 0 ≤ s) : du μ 1 = s := by
  have := isFinite_measureOnInertia.2 (h.trans_ne ENNReal.ofReal_ne_top)
  simp [du, fn_apply, Measure.real, h, p]

theorem top_measureFunctional_le (h : μ (inertia D) = .ofReal s) (p : 0 ≤ s) : top (du μ) φ ≤ s * ‖φ‖ := ciSup_le fun σ => by
  have := isFinite_measureOnInertia.2 (h.trans_ne ENNReal.ofReal_ne_top)
  simpa [du, fn_apply, Measure.real, h, p, mul_comm] using
    (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (ae_of_all (onI μ) fun τ => φ.norm_coe_le_norm (σ * τ)))

section
variable {e : Const F →ᵣ 𝒪 E} {x y : Point e}

theorem ev_green : ev (Δ.green x y) φ = (Δ.G (positivePartProfile φ) x y).toReal - (Δ.G (positivePartProfile (-φ)) x y).toReal := rfl
theorem functional_green_eq_ite : du (Δ.green x y) φ = if Δ.overlap x y = ∞ then 0 else ev (Δ.green x y) φ := measureFunctional_apply

theorem ev_move_left : ev (Δ.green (S.move σ x) y) φ = ev (Δ.green x y) (lt σ φ) := by
  simp only [ev_green, Δ.G_move_left]; congr <;> ext <;> simp [prof_apply] <;> rfl

theorem ev_move_right : ev (Δ.green x (S.move σ y)) φ = ev (Δ.green x y) (rt σ⁻¹ φ) := by
  simp only [ev_green, Δ.G_move_right]; congr <;> ext <;> simp [prof_apply] <;> rfl

theorem functional_green_move_left : du (Δ.green (S.move σ x) y) = du (Δ.green x y) ∘L lt σ := by ext; simp [functional_green_eq_ite, ev_move_left]
theorem functional_green_move_right : du (Δ.green x (S.move σ y)) = du (Δ.green x y) ∘L rt σ⁻¹ := by ext; simp [functional_green_eq_ite, ev_move_right]

theorem functional_green_comp_inv (x y : Point e) : du (Δ.green x y) ∘L iv = du (Δ.green y x) := by
  ext φ
  simp only [ContinuousLinearMap.comp_apply, functional_green_eq_ite, Δ.overlap_comm y, ev_green, ← Δ.G_adj (x := y) (y := x)]
  congr <;> ext σ <;> by_cases h : pos σ = 0 <;> simp [prof_apply, h, expo] <;> rfl
end

variable [NRing B] [NRing R] [HasConst B] {c : Const F →ᵣ B} {d : Const F →ᵣ R} {V : Vars c d Unit} {y : Pt B} {p q p' : Pt R} {a b b' : Point c}

variable (V) in
def gd (p : Pt R) (a : Point c) : Dual (inertia D) := du (Δ.greenAt (V.var ()) (V.old a) p)

theorem greenFunctionAt_unit {x z : Point d} : Δ.GAt (unit D) x z p = Δ.greenAt x z p (inertia D) := Profile.lintegral_ind isCompact_inertia Scaled.Discrete.isOpen _

theorem greenDistribution_move : gd Δ V (mv S V σ p) a = gd Δ V p a ∘L lt σ := by
  rw [gd, greenAt_mv]; simp only [gd, Δ.greenAt_eq, S.map_move, functional_green_move_left]

theorem greenAt_point : Δ.greenAt (V.var ()) (V.old b) (V.point y a) = Δ.greenAt a b y := by rw [point_eq]; exact greenAt_comap Δ y

variable {Δ} in
theorem top₂_le {P : Fin 3 → Pt R} {m m' : Fin 3 → ℝ} (n : ∀ i, P i ∈ V.space y) (pα : 0 ≤ α) (pβ : 0 ≤ β)
    (f : ∀ i, pot Δ V (unit D) a (P i) = .ofReal (m i) ∧ 0 ≤ m i) (f' : ∀ i, pot Δ V (unit D) b (P i) = .ofReal (m' i) ∧ 0 ≤ m' i)
    (e : m 0 + m' 0 = α * (m 1 + m' 1) + β * (m 2 + m' 2))
    (h : ∀ u, IsPot (V.space y) u → .ofReal α * ∫⁻ p, u p ∂orbit S V (P 1) + .ofReal β * ∫⁻ p, u p ∂orbit S V (P 2) ≤ ∫⁻ p, u p ∂orbit S V (P 0)) :
    top₂ (gd Δ V (P 0) a) (gd Δ V (P 0) b) φ ψ ≤
      α * top₂ (gd Δ V (P 1) a) (gd Δ V (P 1) b) φ ψ + β * top₂ (gd Δ V (P 2) a) (gd Δ V (P 2) b) φ ψ := by
  obtain ⟨K, k, k'⟩ : ∃ K : ℝ, 0 ≤ K • 1 - φ ∧ 0 ≤ K • 1 - ψ := ⟨max ‖φ‖ ‖ψ‖, fun σ => by simp [φ.apply_le_norm], fun σ => by simp [ψ.apply_le_norm]⟩
  let u (p) := pot Δ V (positivePartProfile (K • 1 - φ)) a p + pot Δ V (positivePartProfile (K • 1 - ψ)) b p
  let g (i σ) := K * (m i + m' i) - (gd Δ V (P i) a (lt σ φ) + gd Δ V (P i) b (lt σ ψ))
  have v (i) (σ : inertia D) : 0 ≤ g i σ ∧ u (mv S V σ (P i)) = .ofReal (g i σ) := by
    have x := (greenFunctionAt_unit Δ).symm.trans ((pot_unit_mv_of_pos_eq_zero Δ σ.2).trans (f i).1)
    have x' := (greenFunctionAt_unit Δ).symm.trans ((pot_unit_mv_of_pos_eq_zero Δ σ.2).trans (f' i).1)
    have z := ofReal_measureFunctional (x.trans_ne ENNReal.ofReal_ne_top) k
    have z' := ofReal_measureFunctional (x'.trans_ne ENNReal.ofReal_ne_top) k'
    rw [show g i σ = gd Δ V (mv S V σ (P i)) a (K • 1 - φ) + gd Δ V (mv S V σ (P i)) b (K • 1 - ψ) by
      simp only [map_sub, map_smul, show gd Δ V _ a 1 = _ from measureFunctional_one x (f i).2, show gd Δ V _ b 1 = _ from measureFunctional_one x' (f' i).2]
      simp [greenDistribution_move, g]; ring]
    exact ⟨add_nonneg z.1 z'.1, ((ENNReal.ofReal_add z.1 z'.1).trans (congrArg₂ (· + ·) z.2 z'.2)).symm⟩
  refine ciSup_le fun γ => le_of_forall_pos_le_add fun δ pδ => ?_
  obtain ⟨T, t⟩ := isCompact_univ.elim_finite_subcover (fun τ => {σ | g 0 (τ * σ) < g 0 γ + δ})
    (fun τ => isOpen_lt ((continuous_const.sub ((continuous_apply_lt ..).add (continuous_apply_lt ..))).comp (continuous_const_mul τ)) continuous_const)
    fun σ _ => mem_iUnion.2 ⟨γ * σ⁻¹, by simpa⟩
  have i : IsPot (V.space y) fun p => T.inf fun τ => u (mv S V τ p) :=
    .inf fun τ _ => ((Δ.isPotential_greenAt _ _ univ).add (Δ.isPotential_greenAt _ _ univ)).comap _ (mapsTo_univ ..)
  have l (j) : .ofReal (K * (m j + m' j) - top₂ (gd Δ V (P j) a) (gd Δ V (P j) b) φ ψ) ≤ ∫⁻ p, T.inf fun τ => u (mv S V τ p) ∂orbit S V (P j) := by
    rw [lintegral_orbit (n j) i]
    refine le_trans ((lintegral_const (μ := prob (inertia D)) _).trans (by rw [measure_univ, mul_one])).ge
      (lintegral_mono_ae ((ae_prob isCompact_inertia).mono fun σ o => Finset.le_inf fun τ _ => ?_))
    exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left (le_top₂ ..) _)).trans (by simpa using! (v j (τ * ⟨σ, o⟩)).2.ge)
  have := (h _ i).trans <| (lintegral_orbit (n 0) i).trans_le <| lintegral_le_const (c := .ofReal (g 0 γ + δ)) <| (ae_prob isCompact_inertia).mono fun σ o =>
    let ⟨τ, x, z⟩ := mem_iUnion₂.1 (t (mem_univ ⟨σ, o⟩))
    (Finset.inf_le x).trans (le_trans (by simpa using (v 0 (τ * ⟨σ, o⟩)).2.le) (ENNReal.ofReal_le_ofReal z.out.le))
  grw [← l, ← l, ← ENNReal.ofReal_mul pα, ← ENNReal.ofReal_mul pβ, ← ENNReal.ofReal_add_le, ENNReal.ofReal_le_ofReal_iff (add_nonneg (v 0 γ).1 pδ.le)] at this
  simp only [g] at this
  linear_combination this + K * e

variable {Δ} [y.IsAnchored] {P : ℝ → Pt R}

namespace Generic
variable (h : Generic Δ V y a s p)
include h

theorem overlap_self : pot Δ V (unit D) a p = .ofReal s := by simp [h.overlap h.depth, Δ.greenAt_eq_green_map (p := y), Ram.overlap_self Δ h.depth]

theorem depth_one (t : a.depthAt y = 1) (l : 1 ≤ s) : V.t p = 1 := by
  have := h.overlap (b := Δ.residue.origin c) (by simp)
  simp only [Δ.greenAt_eq_green_map, G_unit] at this
  rw [overlap_origin Δ ((depthAt_of_mem_space h.mem).trans (by simp)), Δ.overlap_comm, overlap_origin Δ (by simp)] at this
  exact this.trans ((min_eq_left (t.trans_le (by simpa))).trans t)

theorem overlap_far (e : Δ.GAt (unit D) b a y = .ofReal r) (pr : 0 < r) (l : r ≤ s) : pot Δ V (unit D) b p = .ofReal r := by
  rw [h.overlap fun z => by simp [Δ.greenAt_eq_green_map, overlap_of_depth Δ (.inl z), pr.not_ge] at e, e, min_eq_left (by gcongr)]

theorem top₂_le (e : Δ.GAt (unit D) b a y = .ofReal r) (m : r ∈ Ioc 0 s) (e' : Δ.GAt (unit D) b' a y = .ofReal α) (m' : α ∈ Ioc 0 s) (φ ψ) :
    top₂ (du (Δ.greenAt a b y)) (du (Δ.greenAt a b' y)) φ ψ ≤ top₂ (gd Δ V p b) (gd Δ V p b') φ ψ := by
  have c (b) : pot Δ V (unit D) b (V.point y a) = Δ.GAt (unit D) b a y := by rw [pot_point_eq_GAt]; simp only [Δ.greenAt_eq_green_map, G_unit]; apply Δ.overlap_comm
  have := Ram.top₂_le (Δ := Δ) (V := V) (y := y) (P := ![V.point y a, p, p]) (m := fun _ => r) (m' := fun _ => α) (a := b) (b := b') (φ := φ) (ψ := ψ)
    (by simp [Fin.forall_fin_succ, point_mem h.depth, h.mem]) zero_le_one le_rfl
    (by simp [Fin.forall_fin_succ, c, e, m.1.le, h.overlap_far e m.1 m.2]) (by simp [Fin.forall_fin_succ, c, e', m'.1.le, h.overlap_far e' m'.1 m'.2]) (by simp)
    fun u i => by
      simpa [h.eq, ← zeros_pot_unit_eq_orbit Δ h.depth] using Δ.lintegral_zeros_mono (hasMass_cap Δ h.depth h.pos) (hasMass_pot_of_depthAt_ne_zero Δ h.depth) (fun _ _ => min_le_left ..) i
  simpa [gd, greenAt_point] using this

end Generic

theorem convexOn_top₂ (pr : 0 ≤ r) (h : ∀ s > r, Generic Δ V y a s (P s)) (e : b = a ∨ 0 < r ∧ Δ.GAt (unit D) b a y = .ofReal r) (φ ψ) :
    ConvexOn ℝ (Ioi r) fun s => top₂ (gd Δ V (P s) a) (gd Δ V (P s) b) φ ψ := by
  refine ⟨convex_Ioi r, fun s m t n α β pα pβ one => ?_⟩
  let T := ![α * s + β * t, s, t]
  have k (i) : r < T i := by fin_cases i; exacts [convex_Ioi r m n pα pβ one, m, n]
  have g (i) := h _ (k i)
  have f (i) := And.intro (g i).overlap_self (g i).pos.le
  obtain ⟨m', f', e⟩ : ∃ m' : Fin 3 → ℝ, (∀ i, pot Δ V (unit D) b (P (T i)) = .ofReal (m' i) ∧ 0 ≤ m' i) ∧ m' 0 = α * m' 1 + β * m' 2 := by
    obtain rfl | e := e
    exacts [⟨T, f, rfl⟩, ⟨fun _ => r, fun i => ⟨(g i).overlap_far e.2 e.1 (k i).le, pr⟩, by linear_combination -r * one⟩]
  suffices ∀ u, IsPot (V.space y) u → .ofReal α * ∫⁻ p, u p ∂orbit S V (P (T 1)) + .ofReal β * ∫⁻ p, u p ∂orbit S V (P (T 2)) ≤ ∫⁻ p, u p ∂orbit S V (P (T 0)) from
    (by simpa [T] using top₂_le (φ := φ) (ψ := ψ) (fun i => (g i).mem) pα pβ f f' (by simp [T, e]; ring) this)
  intro u i
  have c (i) := hasMass_cap Δ (V := V) (P := unit D) (g i).depth (g i).pos
  rw [(g 0).eq, (g 1).eq, (g 2).eq, ← smul_eq_mul, ← smul_eq_mul, ← lintegral_smul_measure, ← lintegral_smul_measure, ← lintegral_add_measure, ← zeros_mul Δ (c 1),
    ← zeros_mul Δ (c 2), ← zeros_add Δ ((c 1).const_mul pα) ((c 2).const_mul pβ)]
  refine Δ.lintegral_zeros_mono (((c 1).const_mul pα).add ((c 2).const_mul pβ)) (c 0) (fun p _ => le_min ?_ ?_) i
  · grw [cap, cap, min_le_left, min_le_left, ← add_mul, ← ENNReal.ofReal_add pα pβ, one]; simp
  · grw [cap, cap, min_le_right, min_le_right, ← ENNReal.ofReal_mul pα, ← ENNReal.ofReal_mul pβ,
      ← ENNReal.ofReal_add (mul_nonneg pα (f 1).2) (mul_nonneg pβ (f 2).2)]
    simp [T]

theorem exists_tendsto (t : a.depthAt y = 1) (h : ∀ s > r, Generic Δ V y a s (P s)) :
    ∃ (U : Ultrafilter ℝ) (τ : inertia D), ↑U ≤ (atTop : Filter ℝ) ∧ Tendsto (fun s => mv S V τ (P s)) U (𝓝 (V.point y a)) := by
  have u := Ultrafilter.of_le (atTop : Filter ℝ)
  obtain ⟨q, m, l⟩ := (V.isCompact_space (y := y) one_pos).ultrafilter_le_nhds' ((Ultrafilter.of atTop).map P) <| u <| by
    filter_upwards [eventually_gt_atTop r, eventually_ge_atTop 1] with s k l
    refine ⟨(h s k).mem, fun _ => le_trans (le_min (ENNReal.ofReal_le_ofReal l) (ENNReal.ofReal_one.trans t.symm).le) ?_⟩
    simpa [← (h s k).overlap_self, ← depthAt_of_mem_space (h s k).mem, Δ.greenAt_eq_green_map, overlap_origin] using!
      Δ.min_le_overlap ((V.var ()).map (P s).hom) ((V.old a).map (P s).hom) (Δ.residue.origin _)
  have l : Tendsto P (Ultrafilter.of (atTop : Filter ℝ)) (𝓝 q) := l
  have e := tendsto_nhds_unique ((continuousAt_potential_unit Δ m.1 (t.trans_ne one_ne_zero)).tendsto.comp l)
    ((ENNReal.tendsto_ofReal_atTop.congr' ((eventually_gt_atTop r).mono fun s k => (h s k).overlap_self.symm)).mono_left u)
  rw [pot, Δ.greenAt_eq_green_map, G_unit] at e
  obtain ⟨τ, e⟩ := exists_pole Δ e
  have : V.point y (S.move τ a) = q := by
    rw [← (V.mem_space.1 m.1).1, point_eq, Pt.comap_comap, Pt.comap_eq]
    exact Eq.trans (congrArg _ (V.hom_ext (by simp) fun _ b => by simpa using congr($e b).symm)) q.pt_hom
  exact ⟨_, τ⁻¹, u, ((Pt.continuous_comap _).tendsto' _ _ (show mv S V τ.1⁻¹ q = _ by simp [← this, mv_point])).comp l⟩

theorem tendsto_greenDistribution {U : Filter ℝ} (u : U ≤ atTop) (h : ∀ s > r, Generic Δ V y a s (P s)) (l : Tendsto P U (𝓝 (V.point y a))) (t : b.depthAt y ≠ 0)
    (n : ∀ σ ∈ tsupport φ, ¬a.EqAt (S.move σ b) y) : Tendsto (fun s => gd Δ V (P s) b φ) U (𝓝 (ev (Δ.greenAt a b y) φ)) := by
  have m := point_mem (V := V) (h (r + 1) (by simp)).depth
  have k (φ : C(inertia D, ℝ)) (n : ∀ σ ∈ tsupport φ, ¬a.EqAt (S.move σ b) y) :
      Tendsto (fun s => (pot Δ V (positivePartProfile φ) b (P s)).toReal) U (𝓝 (Δ.GAt (positivePartProfile φ) a b y).toReal) := by
    have n (σ) (m : σ ∈ tsupport (positivePartProfile φ)) : ¬a.EqAt (S.move σ b) y := by obtain ⟨σ, k, rfl⟩ := tsupport_prof_subset_image m; exact n σ k
    refine (ENNReal.tendsto_toReal (by rw [Δ.greenAt_eq_green_map]; exact (Δ.G_lt_top n).ne)).comp ?_
    rw [← pot_point_eq_GAt Δ (V := V)]
    refine (Δ.continuousAt_greenAt _ _ (m.2 ()).ne' (by rwa [depthAt_of_mem_space m]) fun σ f e => n σ (closure_mono (fun _ p => p.out.ne') f.1) ?_).tendsto.comp l
    rw [point_eq, Point.eqAt_comap] at e
    exact Point.ext fun b => by simpa using congr($e b)
  refine ((k φ n).sub (k (-φ) (by simpa using n))).congr' (u ((eventually_gt_atTop r).mono fun s l => ?_))
  simp [gd, measureFunctional_apply, ← greenFunctionAt_unit, (h s l).overlap t]; rfl

end QuaternionForms.Ram
