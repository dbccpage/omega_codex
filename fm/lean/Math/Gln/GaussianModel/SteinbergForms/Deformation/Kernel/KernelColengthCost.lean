import Gln.GaussianModel.SteinbergForms.Deformation.Kernel.BoxJetAxioms
import Gln.GaussianModel.SteinbergForms.Deformation.Kernel.JetLength
import Gln.GaussianModel.SteinbergForms.Deformation.Chow.GridSections
import Gln.GaussianModel.SteinbergForms.Deformation.Chow.HermiteInterpolation

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Set MulOpposite
open SteinbergRankThree (AdicField Bop)
open SteinbergForms.Lam.Lists (staircaseJets orders)
open scoped NNReal Pointwise Classical

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {x T : Width} {y z : Hs₂} {U V Z Z' : Set LeafGroup} {θ η : ℝ} {N : ℕ}
  {L : Label K Hs₂ Γ LeafGroup} {s : L.Fun} {h : LocalGL₂}

theorem exists_chart {W : Set LeafGroup} (o : IsOpen W) (n : W.Nonempty) (b : volume W ≠ ⊤) : ∃ R, ∃ V ∈ 𝓝 (1 : LeafGroup), ∀ (g : G) (h : LocalGL₂), ∃ γ : Γ,
    G.toGc (Γ.toG γ * g) • V ⊆ W ∧ MapsTo (fun z : Hs₂ => unitMat γ.1 • h • z) (region Hs₂ 6) (region Hs₂ R) := by
  obtain ⟨k, δ, O, hO, -, V, hV, c⟩ := exists_atlas o n b one_lt_two
  choose R l using fun j => (Lam.isFn_pair_smul (𝕜 := ⊥) isFn_id (unitMat (δ j))).exists_mapsTo 12
  refine ⟨Finset.univ.sup R, V, hV, fun g h => ?_⟩
  obtain ⟨⟨z, hz⟩, ε, e⟩ := And.intro Lam.Lists.exists_vertices (Lam.Lists.exists_unit_near h⁻¹)
  obtain ⟨j, γ, a, b⟩ := c ε⁻¹ (G.toGc g)
  have v : (unitMat (γ * δ j)⁻¹ * h) • z ∈ region Hs₂ 0 := by
    simpa only [mul_inv_rev, inv_inv, map_mul, map_inv, mul_smul, inv_smul_smul] using (Lam.Lists.mem_vertexGroup (e (h • z) (by rwa [inv_smul_smul]))).1 (inv_mem a)
  refine ⟨γ⁻¹, smul_set_subset_iff.2 fun v m => (hO j).2 (by simpa [Lam.smul_G] using b v m), fun y m => region_mono (Finset.le_sup (Finset.mem_univ j)) ?_⟩
  convert @l j ((unitMat (γ * δ j)⁻¹ * h) • y) (mem_region_pi.2 fun i => mem_region_iff_height.2 ?_) using 1
  · simp [mul_smul]
  grw [Lam.height_le_spread (((unitMat (γ * δ j)⁻¹ * h) • z) i), height_eq_one (mem_region_pi.1 v i), Pi.smul_apply', Pi.smul_apply', Lam.spread_smul,
    Lam.spread_le_height, height_eq_one (mem_region_pi.1 hz i), mem_region_iff_height.1 (mem_region_pi.1 m i)]
  exact le_of_eq (by ring)

variable (L) in
def boxLen (N : ℕ) (T : Width) (Z : Set LeafGroup) (s : L.Fun) (θ : ℝ) (z : Hs₂) : ℝ := jointLen (coefs L.toJets N (staircaseJets m {T}) z (L.only Z s)) θ

variable (L) in
def boxRank (T : Width) (Z : Set LeafGroup) : ℝ := L.unit * volume.real Z * (𝔾.vol T / m.factorial ^ 2)

theorem isShape_box (p : T.Pos) : Lam.Lists.IsShape (staircaseJets (σ := σ) m {T}) (𝔾.vol T / m.factorial ^ 2) :=
  Lam.Lists.mass_singleton (G := 𝔾) (fun j => (p j).le) ▸ Lam.Lists.isShape_box 𝔾 T

theorem boxLen_le (b : L.Bdd 4 0 s) (hz : z ∈ region Hs₂ 3) (h : MeasurableSet Z) (l : Z ⊆ L.window) (p : T.Pos) (q : 0 ≤ θ) :
    boxLen L N T Z s θ z ≤ θ * boxRank L T Z := (jointLen_le_mul b hz h (isShape_box p) q).trans_eq (by rw [inter_eq_left.2 l, boxRank])

theorem layer_le (b : L.Bdd 4 0 s) (hz : z ∈ region Hs₂ 3) (h : MeasurableSet Z) (l : Z ⊆ L.window) (p : T.Pos) (q : 0 ≤ θ) (e : 0 < η) (o : η ≤ 1) :
    jointLen (coefs L.toJets N (fun i => staircaseJets m {(1 + 2 * η) • T} i \ staircaseJets m {T} i) z (L.only Z s)) θ ≤ 3 ^ (2 * m) * η * θ * boxRank L T Z := by
  have a := isShape_box (σ := σ) (p.smul (by positivity : 0 < 1 + 2 * η))
  refine (jointLen_le_mul b hz h ⟨a.short.imp fun _ h => ⟨h.1, fun i d m => h.2 i d (Finset.sdiff_subset m)⟩, (a.tendsto.sub (isShape_box p).tendsto).congr' ?_⟩ q).trans ?_
  · filter_upwards [eventually_all.2 fun j => scaledExponent_mono (le_mul_of_one_le_left (p j).le (by linarith : 1 ≤ 1 + 2 * η))] with i l
    rw [Finset.cast_card_sdiff fun d m => (mem_box (T := (1 + 2 * η) • T)).2 fun j => (mem_box.1 m j).trans_le (l j), sub_div]
  have k : (1 + 2 * η) ^ (2 * m) - 1 ≤ 3 ^ (2 * m) * η := by
    have := (convexOn_pow (2 * m)).2 (x := (1 : ℝ)) (by simp) (y := 3) (by simp) (sub_nonneg.2 o) e.le (by simp)
    simp only [smul_eq_mul, one_pow, show (1 - η) * 1 + η * 3 = 1 + 2 * η by ring] at this; linarith
  have := L.unit_pos; have := 𝔾.vol_pos p
  grw [boxRank, ← k, inter_eq_left.2 l]; simp only [DimGroup.vol, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow]; exact le_of_eq (by ring)

theorem boxLen_le_add (a : MeasurableSet Z) (b : MeasurableSet Z') (hz : z ∈ region Hs₂ 3) :
    boxLen L N T Z s θ z ≤ boxLen L N T Z' s θ z + boxLen L N T (Z \ Z') s θ z := jointLen_le_add fun c _ x y r => by
  specialize x r; specialize y r
  simp only [coefs, ← Cuts.only_app _ (isOper_jetOperator _ hz ..), Cuts.only_apply, mul_assoc] at x y ⊢
  conv_lhs => rw [← inter_union_sdiff Z Z', L.cut_union (a.inter b) (a.diff b) disjoint_inf_sdiff, L.cut_inter a b, add_mul, mul_assoc]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (by grw [norm_mul_le, L.norm_cut, x, one_mul]) y)

theorem isSuper_boxLen (b : L.Bdd 5 0 s) (h : MeasurableSet Z) (l : Z ⊆ L.window) (p : T.Pos) (sh : Short N (staircaseJets (σ := σ) m {T})) (r : 0 < boxRank L T Z) :
    Length.IsSuper (region Hs₂ 2) fun θ z => θ - if z ∈ region Hs₂ 3 then boxLen L N T Z s θ z / boxRank L T Z else 0 := by
  have four := b.mono (R' := 4) (by simp) le_rfl
  have three := @region_mono _ Hs₂ _ 2 3 (by simp)
  have := isLength_coefs (s := L.only Z s) (by simpa [Cuts.coe_only] using b.mul_left (L.off_cut Z) (u := 0) (by simpa using L.norm_cut Z)) sh (inv_pos.2 r) (fun Θ q ε e => by
    obtain ⟨η, e, o, small⟩ := ((eventually_le_nhds one_pos).and (((by fun_prop : Continuous fun η : ℝ => 3 ^ (2 * m) * η * Θ * boxRank L T Z).tendsto' 0 0
      (by simp)).eventually_le_const e)).exists_gt
    obtain ⟨ν, ν0, lt⟩ := (eventually_all.2 fun j => eventually_lt_nhds (mul_pos two_pos (mul_pos e (p j)))).exists_gt
    obtain ⟨N, sh⟩ := (eventually_short (σ := σ) ((1 + 2 * η) • T)).exists
    refine ⟨ν, ν0, N, _, sh.sdiff (staircaseJets m {T}), ?_, fun z m θ t => (layer_le four m h l p t.1 e o).trans (by grw [t.2]; exact small)⟩
    filter_upwards [eventually_all.2 fun j => scaledExponent_add (p j).le (ν0.trans (lt j)).le, eventually_all.2 fun j => eventually_mul_lt_exponent (lt j)] with i add big d m a l
    refine or_iff_not_imp_left.2 fun o => Finset.mem_sdiff.2 ⟨mem_box.2 fun j => ?_, o⟩
    have := add_lt_add (mem_box.1 m j) ((Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ j)).trans_lt (degree_eq_orders a ▸ Nat.cast_lt.1 (l.trans (big j))))
    simpa only [Pi.smul_apply, smul_eq_mul, one_add_mul, mul_assoc, add, orders_eq, ← Finset.sum_add_distrib] using! this) 1
  refine Length.IsLength.isSuper (σ := σ) (K := K) (Y := region Hs₂ 3) ?_ ⟨2, ⊥, ∅, 0, one_pos, by simp +contextual [-mem_region_pi]⟩ (fun z m θ t => ?_) fun z m => ?_
  · simp +contextual only [Length.IsLength, ↓reduceIte, boxLen, one_mul, inv_mul_eq_div] at this ⊢; exact this
  · simpa only [three m, ↓reduceIte, sub_nonneg, div_le_iff₀ r] using boxLen_le four (three m) h l p t
  · have := ((convexOn_len_modulo (ball 0) _ (within_smallLat (coefs L.toJets N (staircaseJets SteinbergForms.m {T}) z (L.only Z s)) 0)).smul (inv_pos.2 r).le).subset
      (subset_univ _) (convex_Ici 0)
    simpa only [three m, ↓reduceIte, ← smallLat_add, zero_add, smul_eq_mul, inv_mul_eq_div] using! (concaveOn_id (convex_Ici 0)).sub this

theorem boxLen_slow (b : L.Bdd 4 0 s) (hz : z ∈ region Hs₂ 3) (hy : y ∈ region Hs₂ 3) (h : MeasurableSet Z) (l : Z ⊆ L.window) (p : T.Pos)
    (sh : Short N (staircaseJets (σ := σ) m {T})) (q : 0 ≤ θ) (e : 0 < η) {C : ℝ} (C₁ : 5 ≤ C) (C₂ : 3 ^ (2 * m) ≤ C)
    (d : ∀ j k, ‖(y j).vec k - (z j).vec k‖ ≤ (ℓ : ℝ) ^ (-C - θ / (η * T j))) : boxLen L N T Z s θ y - boxLen L N T Z s θ z ≤ C * η * θ * boxRank L T Z := by
  have r : 0 ≤ boxRank L T Z := by have := L.unit_pos; have := 𝔾.vol_pos p; unfold boxRank; positivity
  obtain o | o := le_total 1 η
  · refine (sub_le_self _ (len_nonneg ..)).trans ((boxLen_le b hy h l p q).trans ?_)
    grw [← o, ← (by linarith : 1 ≤ C), one_mul, one_mul]
  obtain ⟨N', sh'⟩ := (eventually_short (σ := σ) ((1 + 2 * η) • T)).exists
  grw [← C₂, ← layer_le (N := N') b hz h l p q e o, sub_le_iff_le_add']
  refine jointLen_le_add fun c n u v => ?_
  simp only [coefs_mul] at u v ⊢
  refine (Small.union u v hz sh sh').slow sh' ?_ hz hy p e q fun v => NNReal.coe_le_coe.1 ((d v.1 (Fin.castSucc v.2)).trans ?_)
  · exact ((b.mul_left (L.off_cut Z) (u := 0) (by simpa using L.norm_cut Z)).mul_right (a := c) (u := 0) (by simpa)).mono le_rfl (by simp) |> Eq.subst (funext (by simp [Cuts.only_apply]))
  · refine (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (z := -(θ / (η * T v.1)) - (5 : ℕ)) (by push_cast; linarith)).trans_eq ?_
    rw [Real.rpow_sub_natCast ell_pos_real.ne']; simp [div_eq_mul_inv]

theorem eventually_sdiff_le (o : IsOpen U) (f : volume U ≠ ⊤) {ε : ℝ} (p : 0 < ε) : ∀ᶠ v : LeafGroup in 𝓝 1, volume.real (U \ v • U) ≤ ε := by
  obtain ⟨C, l, c, k⟩ := o.measurableSet.exists_isCompact_sdiff_lt f (ENNReal.ofReal_pos.2 p).ne'
  filter_upwards [c.eventually_forall_of_forall_eventually (x₀ := (1 : LeafGroup)) (P := fun v u => v⁻¹ * u ∈ U) fun u m =>
    (continuous_fst.inv.mul continuous_snd).tendsto' _ u (by simp) (o.mem_nhds (l m))] with v h
  exact ENNReal.toReal_le_of_le_ofReal p.le (k.le.trans' (measure_mono (sdiff_subset_sdiff_right fun u m => mem_smul_set_iff_inv_smul_mem.2 (h u m))))

variable (L) in
def IsBoxCostWeightFunction (N : ℕ) (x T : Width) (U : Set LeafGroup) (s : L.Fun) (u : G → LocalGL₂ → ℝ → Hs₂ → ℝ) : Prop := ∀ g h γ, G.toGc (Γ.toG γ * g) • U ⊆ L.window → ∀ θ, ∀ z ∈ region Hs₂ 3,
  u g h θ z = θ - boxLen L N T (G.toGc (Γ.toG γ * g) • U) (L.app (view x (unitMat γ.1 * h)) s) θ z / boxRank L T U

set_option maxHeartbeats 800000 in
theorem cost_exists_kernel_colength (o : IsOpen U) (c : IsCompact (closure U)) (ne : U.Nonempty) (room : ∀ᶠ v : LeafGroup in 𝓝 1, v • U ⊆ V) {W : ℝ} (W0 : 0 < W) (R) : ∃ C 𝒱,
    ∀ (L : Label K Hs₂ Γ LeafGroup) (T : Width) (N), T.Pos → Short N (staircaseJets (σ := σ) m {T}) → ∀ s ∈ L.sections (Lam.canonical ((Lam.peakDeg m : ℝ) • W • T)),
      (∀ (g : G) (h : LocalGL₂), ∃ γ : Γ, G.toGc (Γ.toG γ * g) • V ⊆ L.window ∧ MapsTo (fun z : Hs₂ => unitMat γ.1 • h • z) (region Hs₂ 6) (region Hs₂ R)) →
      (∀ h : LocalGL₂, MapsTo (h • ·) (region Hs₂ 6) (region Hs₂ R) → L.Bdd 5 0 (L.app (view (W • T) h) s)) →
        ∃ u, Length.IsLaminationLengthCost 2 C 𝒱 T u ∧ IsBoxCostWeightFunction L N (W • T) T U s u := by
  obtain ⟨k, stretch⟩ := exists_stretches
  have fin : volume U ≠ ⊤ := measure_ne_top_of_subset subset_closure c.measure_ne_top
  have vol : 0 < volume.real U := ENNReal.toReal_pos (o.measure_ne_zero _ ne) fin
  have meas (g : LeafGroup) := o.measurableSet.const_smul g
  have sub : U ⊆ V := by simpa using room.self_of_nhds
  refine ⟨5 ⊔ 3 ^ (2 * m) ⊔ k * (2 * W + 2), fun ε => G.toGc ⁻¹' {v | v • U ⊆ V ∧ volume.real (U \ v • U) ≤ ε * volume.real U ∧ volume.real (U \ v⁻¹ • U) ≤ ε * volume.real U},
    fun L T N p sh s sec chart bdd => ?_⟩
  set C : ℝ := 5 ⊔ 3 ^ (2 * m) ⊔ k * (2 * W + 2)
  obtain ⟨⟨C₁, C₂⟩, C₃⟩ := (sup_le_iff.1 (le_refl C)).imp_left sup_le_iff.1
  have r : 0 < boxRank L T U := by have := L.unit_pos; have := 𝔾.vol_pos p; unfold boxRank; positivity
  have rank (g : LeafGroup) : boxRank L T (g • U) = boxRank L T U := by simp [boxRank, Measure.real]
  have three := @region_mono _ Hs₂ _ 2 3 (by simp)
  let F (g : G) (h : LocalGL₂) := boxLen L N T (G.toGc g • U) (L.app (view (W • T) h) s)
  have small {N D Z h z t} {c : Bop K} : (∀ r, ‖coefs L.toJets N D z (L.only Z (L.app (view (W • T) h) s)) r * c‖ ≤ (ℓ : ℝ) ^ t) ↔
      Small L.toJets N D z t (L.app (view (W • T) h) (L.only Z (op c • s))) := by simp only [Small, coefs_mul, map_smul, Cuts.only_app _ (isOper_view ..)]
  have move (γ : Γ) {g} (l : G.toGc g • U ⊆ L.window) (h θ) {z} (m : z ∈ region Hs₂ 3) : F (Γ.toG γ * g) (unitMat γ.1 * h) θ z ≤ F g h θ z :=
    jointLen_le fun c _ a => small.2 (by rw [map_mul, mul_smul]; exact (small.1 a).move sh m (Submodule.smul_mem _ _ sec) (meas _) l γ)
  choose γ win maps using chart
  have win' (g h) := (smul_set_mono sub).trans (win g h)
  replace bdd (g h) := bdd (unitMat (γ g h).1 * h) (by simpa only [mul_smul] using maps g h)
  have four (g h) := (bdd g h).mono (R' := 4) (by simp) le_rfl
  let u (g h θ z) := θ - if z ∈ region Hs₂ 3 then F (Γ.toG (γ g h) * g) (unitMat (γ g h).1 * h) θ z / boxRank L T U else 0
  have eq : IsBoxCostWeightFunction L N (W • T) T U s u := fun g h δ l θ z m => by
    have a := move (δ * (γ g h)⁻¹) (win' g h) (unitMat (γ g h).1 * h) θ m
    have b := move (γ g h * δ⁻¹) l (unitMat δ.1 * h) θ m
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left] at a b
    simp only [u, m, ↓reduceIte, b.antisymm a]; rfl
  have super (g h) : Length.IsSuper (region Hs₂ 2) (u g h) := by simpa only [rank] using isSuper_boxLen (bdd g h) (meas _) (win' g h) p sh ((rank _).symm ▸ r)
  have out (g h θ) {z} (m : z ∉ region Hs₂ 3) : u g h θ z = θ := by simp only [u, m, ↓reduceIte, sub_zero]
  clear_value u; clear move F
  have le (g h θ) {k : LocalGL₂} {z} (c : Fin 2 → ℕ) (a : z ∈ region Hs₂ 3) (b : k • z ∈ region Hs₂ 3) (l : ∀ j, Stretches (c j) (k j) (z j)) {t}
      (e : ∑ j, c j * (2 * (W • T) j + 2 * T j) = t) : u g h (θ + t) (k • z) - t ≤ u g (h * k) θ z := by
    rw [eq g _ _ (win' g h) _ _ a, eq g _ _ (win' g h) _ _ b, sub_right_comm, add_sub_cancel_right]; gcongr
    exact jointLen_le fun c _ x => small.2 (by simpa only [e, neg_add, neg_add_cancel_right, mul_assoc] using (small.1 x).frame sh a b (p.smul W0) p l)
  have near (g h j) {θ} (q : 0 ≤ θ) (c : ℕ) (R) (H : ∀ a : GL _ _, ∀ z ∈ region (Hs m) R, a • z ∈ region _ R → Stretches c a z) {a z} (x : z ∈ region Hs₂ 2)
      (y : (Pi.mulSingle j a : LocalGL₂) • z ∈ region Hs₂ 2) (x' : z j ∈ region _ R) (y' : a • z j ∈ region _ R) :
      u g h θ ((Pi.mulSingle j a : LocalGL₂) • z) - u g (h * Pi.mulSingle j a) θ z ≤ c * (2 * W + 2) * T j := by
    have one := le g h θ (Pi.single j c) (t := c * (2 * W + 2) * T j) (three x) (three y)
      (fun i => by obtain rfl | e := eq_or_ne i j; exacts [by simpa using H a _ x' y', by simpa [e] using stretches_one _]) (by simp [Pi.single_apply, -Fin.sum_univ_two]; ring)
    have two := mul_le_of_concave (k := 0) (θ := c * (2 * W + 2) * T j) (b := u g h θ ((Pi.mulSingle j a : LocalGL₂) • z))
      (((((super g h).concave _ y).translate_right θ).subset (fun t => add_nonneg q) (convex_Ici 0)).add_const (-u g h θ ((Pi.mulSingle j a : LocalGL₂) • z))) (by simp)
      ((eventually_ge_atTop 0).mono fun t l => by simpa using (super g h).nonneg _ y _ (add_nonneg q l)).frequently (by have := p j; positivity)
    simp only [Pi.add_apply, Function.comp] at two; linarith
  have abs (g h j θ) (q : 0 ≤ θ) (c : ℕ) (R) (H : ∀ a : GL _ _, ∀ z ∈ region (Hs m) R, a • z ∈ region _ R → Stretches c a z) (a z) (x : z ∈ region Hs₂ 2)
      (y : (Pi.mulSingle j a : LocalGL₂) • z ∈ region Hs₂ 2) (x' : z j ∈ region _ R) (y' : a • z j ∈ region _ R) :
      |u g (h * Pi.mulSingle j a) θ z - u g h θ ((Pi.mulSingle j a : LocalGL₂) • z)| ≤ c * (2 * W + 2) * T j := by
    have := @near g (h * Pi.mulSingle j a) j θ q c R H a⁻¹ _ y
    rw [Pi.mulSingle_inv, inv_smul_smul, mul_inv_cancel_right, Pi.smul_apply', Pi.mulSingle_eq_same, inv_smul_smul] at this
    exact abs_sub_le_iff.2 ⟨this x y' x', near g h j q c R H x y x' y'⟩
  refine ⟨u, ⟨by linarith, p, fun ε e => G.continuous_toGc.tendsto' 1 1 (map_one _) ?_, super, fun c g h => funext₂ fun θ z => ?_, fun δ g h z m θ _ => ?_,
    fun j a g h _ z x y θ q => ?_, fun j a g h b z x θ q => ?_, fun g h z a y b θ q η e l => ?_, fun g h ε e v hv z m θ q => ?_⟩, eq⟩
  · have := eventually_sdiff_le o fin (mul_pos e vol)
    exact room.and (this.and ((continuous_inv.tendsto' 1 1 inv_one).eventually this))
  · by_cases m : z ∈ region Hs₂ 3
    swap; · simp only [out _ _ _ m]
    have one (c : Fin 2 → ℚ_[ℓ]ˣ) (h) : u g h θ z ≤ u g ((fun j => .scalar (Fin n) (c j)) * h) θ z := by
      have e : (fun j => .scalar (Fin n) (c j) : LocalGL₂) • z = z := funext fun _ => scalar_smul ..
      rw [show _ * h = h * fun j => .scalar (Fin n) (c j) from funext fun _ => Matrix.GeneralLinearGroup.scalar_commute ..]
      simpa only [e, add_zero, sub_zero] using le g h θ 0 (t := 0) m (e.symm ▸ m) (fun j => by simp [Stretches, scalar_smul]) (by simp) (k := fun j => .scalar (Fin n) (c j))
    exact ((one c⁻¹ _).trans_eq (congrArg (u g · θ z) (funext fun j => by simp))).antisymm (one c h)
  · rw [eq g h _ (win' g h) _ _ (three m), eq _ _ (γ g h * δ⁻¹) (by simpa [mul_assoc] using win' g h) _ _ (three m)]; simp [mul_assoc]
  · exact (abs g h j θ q k 3 stretch a z x y (mem_region_pi.1 (three x) j) (by simpa using mem_region_pi.1 (three y) j)).trans (mul_le_mul_of_nonneg_right C₃ (p j).le)
  · have v := IsBounded.mem b (mem_region_pi.1 x j)
    simpa [sub_eq_zero] using abs g h j θ q 0 0 (fun _ _ => stretches_vertex) a z (region_mono (by simp) x) (region_mono (Nat.zero_le _) (mem_region_pi.2 fun i => by
      obtain rfl | e := eq_or_ne i j; exacts [by simpa, by simpa [e] using mem_region_pi.1 x i])) (mem_region_pi.1 x j) v
  · rw [eq g h _ (win' g h) _ _ (three a), eq g h _ (win' g h) _ _ (three b), sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos r, div_le_iff₀ r,
      ← rank (G.toGc (Γ.toG (γ g h) * g))]
    exact abs_sub_le_iff.2 ⟨boxLen_slow (four g h) (three b) (three a) (meas _) (win' g h) p sh q e C₁ C₂ fun j k => (norm_sub_rev ..).trans_le (l j k),
      boxLen_slow (four g h) (three a) (three b) (meas _) (win' g h) p sh q e C₁ C₂ l⟩
  · have one {Z Z'} (a : MeasurableSet Z) (b : MeasurableSet Z') (l : Z ⊆ V) (k : volume.real (Z \ Z') ≤ ε * volume.real U) :=
      sub_le_iff_le_add'.2 (boxLen_le_add (N := N) (a.const_smul (G.toGc (Γ.toG (γ g h) * g))) (b.const_smul (G.toGc (Γ.toG (γ g h) * g))) (three m)) |>.trans <|
        (boxLen_le (four g h) (three m) ((a.const_smul _).diff (b.const_smul _)) (sdiff_subset.trans ((smul_set_mono l).trans (win g h))) p q).trans
          (c := ε * θ * boxRank L T U) (by
            have := L.unit_pos; have := 𝔾.vol_pos p
            grw [← smul_set_sdiff, boxRank, Measure.real, measure_smul, ← Measure.real, k, boxRank]; linarith)
    rw [eq g h _ (win' g h) _ _ (three m), eq _ h (γ g h) (by rw [← mul_assoc, map_mul, mul_smul]; exact (smul_set_mono hv.1).trans (win g h)) _ _ (three m),
      sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos r, div_le_iff₀ r, ← mul_assoc _ g, map_mul _ _ v, mul_smul]
    exact abs_sub_le_iff.2 ⟨one o.measurableSet (meas _) sub hv.2.1, one (meas _) o.measurableSet hv.1 (by
      rw [Measure.real, ← measure_smul _ (G.toGc v)⁻¹, smul_set_sdiff, inv_smul_smul]; exact hv.2.2)⟩

end SteinbergForms.Deform
