import Gln.GaussianModel.SteinbergForms.Deformation.Kernel.KernelColengthCost

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Set MulOpposite
open SteinbergRankThree (AdicField Bop)
open SteinbergForms.Lam.Lists (staircaseJets)
open scoped NNReal Pointwise Classical

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {x T : Width} {z : Hs₂} {U Z : Set LeafGroup} {N : ℕ} {h : LocalGL₂}

theorem coefs_eq_zero {L : Cuts K Hs₂ LeafGroup} {s} (hz : z ∈ region Hs₂ 3) (sh : Short N (staircaseJets (σ := σ) m {T})) :
    (∀ r, coefs L.toJets N (staircaseJets m {T}) z (L.only Z s) r = 0) ↔ Lam.jetsOn L Z z {T} s = 0 := by
  have a := Lam.Cells.isOper_stair (σ := σ) {T} z
  rw [Lam.jetsOn_apply, Cuts.only_app _ a]
  refine ⟨fun e => DFunLike.ext _ _ fun y => eq_zero_of_forall_rpow fun t => ?_, fun e r => ?_⟩
  · obtain ⟨R, hy⟩ := exists_region y
    obtain ⟨𝕜₀, lin⟩ := a.linear
    refine (among_of_le (z := z) (t := t - Fintype.card (Var Hs₂) * (R + 1) - ((4 + 3 ⊔ R) * N : ℕ)) (fun r : _ → Fin N => isOper_jetOperator _ hz (staircaseJets m {T}) (block L.toJets r))
      fun r => (norm_eq_zero.2 (e r)).trans_le (by positivity)).norm_le a ?_
    filter_upwards [sh.tiny L.toJets, sh, lin] with i tiny sh lin 𝕜 f fn k
    conv_rhs => rw [← sub_add_cancel t (Fintype.card (Var Hs₂) * (R + 1)), size_add]
    refine L.jet_le ⟨(lin _ le_sup_left).isFn (fn.mono le_sup_right), fun w hw => IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d m => ?_⟩ hy
    have L1 := one_lt_ell.le
    have H := tiny k d m
    rw [nnnorm_hasse, ← le_div_iff₀ (by positivity)] at H
    grw [nnnorm_mul, H, Dim.monomial_le (region_mono le_sup_left hz) (region_mono le_sup_right hw), Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum,
      inv_pow, inv_pow, div_inv_eq_mul, mul_assoc, ← mul_pow, ← pow_add, pow_le_pow_right' (one_le_pow₀ L1) (sh d m).le, ← pow_mul, ← mul_assoc _ N,
      ← size_natCast, ← size_add, sub_add_cancel]
  · have o := isOper_jetOperator L.toJets hz (staircaseJets m {T}) (block L.toJets r)
    rw [coefs, Jets.app_congr o (o.comp a) (.of_forall fun i f _ => congrArg (poly _ z) (funext fun u =>
      by split_ifs with m; exacts [by rw [hasse, hasse, Lam.Lists.coeff_expand m], rfl])), Jets.app_comp o a,
      Module.End.mul_apply, e]
    simp

theorem IsBoxCostWeightFunction.tendsto {A : Lam.Framing K} {c : Bop K} {u} (b : IsBoxCostWeightFunction A.label N x T U (op c • A.source.sec) u) (o : MeasurableSet U)
    (sh : Short N (staircaseJets (σ := σ) m {T})) (hz : z ∈ region Hs₂ 3) {g γ} (win : G.toGc (Γ.toG γ * g) • U ⊆ A.label.window) (h) :
    Tendsto (fun θ => u g h θ z / θ) atTop (𝓝 (1 - exc (A.source.proj * c).val.range
      (A.source.sub (Lam.cellKer A.label.toCuts (Lam.place (G.toGc g) (h • z)) ((Lam.onLeaf 1 '' U) ×ˢ Iic T))) / boxRank A.label T U)) := by
  let F := coefs A.label.toJets N (staircaseJets m {T}) z (A.label.only (G.toGc (Γ.toG γ * g) • U) (A.label.app (view x (unitMat γ.1 * h)) (op c • A.source.sec)))
  have := ((tendsto_jointLen F).div_const (boxRank A.label T U)).const_sub 1
  convert this.congr' ((eventually_gt_atTop 0).mono fun θ p => ?_) using 4
  swap; · rw [b g h γ win θ z hz, sub_div, div_self p.ne', div_right_comm]; rfl
  rw [← excess_preimage_unit]; refine congrArg _ (eq_of_ranges fun a => ?_)
  have sec := Submodule.smul_mem _ (op (c * a)) A.source.sec_mem
  have one := A.source.mem_iff (Lam.full_cellKer (Lam.place (G.toGc g) (h • z)) ((Lam.onLeaf 1 '' U) ×ˢ Iic T)) sec
  have two := Lam.mem_cellKer_prod (u := LeafGroup.toTranslationGroup (G.toGc (Γ.toG γ * g))) (x := Lam.place (G.toGc g) (h • z)) (z := (unitMat γ.1 * h) • z) (t := T) sec
    (by simp [Lam.place, Lam.point_smul, mul_smul]) (o.const_smul _) win
  rw [show ∀ g : LeafGroup, Lam.onLeaf (LeafGroup.toTranslationGroup g) '' (g • U) = Lam.onLeaf 1 '' U from fun g => by rw [← image_smul, image_image]; exact image_congr (by simp [Lam.onLeaf])] at two
  rw [map_smul, op_smul_eq_mul, ← Label.Source.proj, ← mul_assoc, Bop.range_mul, Lin.Map.image_le_iff] at one
  rw [← one, two, Lam.only_mem_pointIdeal (o.const_smul _)]
  refine .trans (b := Lam.jetsOn _ _ z {T} (A.label.app (view x (unitMat γ.1 * h)) _) = 0)
    ⟨fun e => jetsOn_subst e x fun j => .div (by simp only [Pi.one_def]; is_fn) polar.isInv, jetsOn_eq_zero_of_view (x := x)⟩ ((coefs_eq_zero hz sh).symm.trans ?_)
  simp only [smallLat, Hom.map_finsetInf, core_preact, core_ball, Finset.le_inf_iff, Finset.mem_univ, forall_const]
  refine forall_congr' fun r => .trans (b := F r * a = 0) (by simp [F, coefs, mul_smul]) ⟨fun e => ?_, mul_eq_zero_of_le⟩
  rw [← Lin.Map.image_le_iff, ← Bop.range_mul, e]; simp

theorem typical_box (L : Label K Hs₂ Γ LeafGroup) (hz : z ∈ region Hs₂ 0) : ∃ V ∈ 𝓝 (1 : Gd), ∀ O ⊆ V, IsOpen O → O.Nonempty → ∀ {I : Type} (𝒰 : Ultrafilter I)
    (A : I → Lam.Framing K) (T : I → Width) (Z : I → K.Sub Unit), ∀ W > (0 : ℝ),
    (∀ i, (T i).Pos ∧ (A i).w = W • T i ∧ (A i).label.window = L.window ∧ Z i ≤ (A i).source.space) → ∀ ε > 0, ∀ᶠ g in Length.typical, ∀ᶠ i in 𝒰, ∀ x,
      exc (Z i) ((A i).source.sub (Lam.cellKer (A i).label.toCuts x (O ×ˢ Iic (T i)))) ≤
        exc (Z i) ((A i).source.sub (Lam.cellKer (A i).label.toCuts (Lam.place (G.toGc g) z) (O ×ˢ Iic (T i)))) +
          ε * (Lam.cellUnit (A i).label.toCuts * (volume.real O * 𝔾.vol (T i))) := by
  obtain ⟨R, V, hV, chart⟩ := exists_chart L.isOpen_window L.nonempty (measure_ne_top_of_subset subset_closure L.bounded.measure_ne_top)
  obtain ⟨V', hV', half⟩ := exists_nhds_one_split hV
  obtain ⟨C, hC, sub, cpt⟩ := local_compact_nhds hV'
  have emb := Lam.isOpenEmbedding_onLeaf 1
  refine ⟨Lam.onLeaf 1 '' C, by simpa [Lam.onLeaf] using emb.image_mem_nhds.2 hC, forall_subset_image_iff.2 fun U l o ne I 𝒰 A T Z W W0 H ε e => ?_⟩
  rw [← emb.isOpen_iff_image_isOpen] at o
  have μ := polar.pos
  have W1 : 0 < W / Lam.peakDeg m := by positivity
  have room : ∀ᶠ v : LeafGroup in 𝓝 1, v • U ⊆ V := mem_of_superset hV' fun v m => smul_set_subset_iff.2 fun u k => half v m u (sub (l k))
  obtain ⟨_, _, cost⟩ := cost_exists_kernel_colength (σ := σ) (K := K) o (cpt.closure_of_subset l) ne.of_image room W1 R
  choose p w win le using H
  choose N sh using fun i => (eventually_short (σ := σ) (T i)).exists
  have ex (i) : ∃ c : Bop K, ((A i).source.proj * c).val.range = Z i ∧
      ∀ h : LocalGL₂, MapsTo (h • ·) (region Hs₂ 6) (region Hs₂ R) → (A i).label.Bdd 5 0 ((A i).label.app (view ((W / Lam.peakDeg m) • T i) h) (op c • (A i).source.sec)) := by
    obtain ⟨c, -, -, e⟩ := Bop.exists_proj (Z i)
    obtain ⟨t, b⟩ := exists_bdd_view ((p i).smul W1) (op c • (A i).source.sec) R
    refine ⟨c * (Bop.power K t).1, ?_, fun h m => Eq.subst (funext (by simp [mul_assoc])) (((b h m).mul_right (Bop.norm_power t).le).mono (by simp) (add_neg_cancel t).le)⟩
    rw [← mul_assoc, show _ * c = c from Bop.ext <| Lin.Map.ext fun y => ?_, ← e, Bop.range_mul, ← Bop.span_lattice (Bop.power K t).1]
    · simp [Bop.lattice]
    obtain ⟨w, -, e⟩ := Lin.Map.mem_image.1 (le i (e.le (Lin.Map.mem_image.2 ⟨y, by simp, rfl⟩)))
    have := (A i).source.proj_mul_proj
    generalize (A i).source.proj = π at e this ⊢
    simpa [e] using congr(Bop.val $this w)
  choose c range bdd using ex
  choose u cost box using fun i => cost (A i).label _ _ (p i) (sh i) _
    (Submodule.smul_mem _ _ (by simpa only [smul_smul, mul_div_cancel₀ W (Nat.cast_ne_zero.2 μ.ne'), ← w] using (A i).source.sec_mem)) ((win i).symm ▸ chart) (bdd i)
  filter_upwards [Length.eventually_typical (𝒰 := 𝒰) (R := 0) (.of_forall cost) (fun _ => hz) e] with g k
  filter_upwards [k] with i k x
  obtain ⟨g', h, y, hy, rfl⟩ : ∃ (g : G) (h : LocalGL₂), ∃ y ∈ region Hs₂ 1, Lam.place (G.toGc g) (h • y) = x := by
    obtain ⟨g, y, rfl⟩ := Lam.exists_place x
    obtain ⟨g, rfl⟩ := G.toGc_surjective g
    choose h m using fun j => Lam.exists_smul_mem_chamber (y j)
    exact ⟨g, (h ·)⁻¹, fun j => h j • y j, mem_region_pi.2 fun j => Lam.chamber_subset (m j), congrArg _ (funext fun j => inv_smul_smul (h j).toGL (y j))⟩
  have rate (g h) {z} (m : z ∈ region Hs₂ 2) := tendsto_nhds_unique (((cost i).super g h).tendsto_rate m) ((box i).tendsto o.measurableSet (sh i) (region_mono (by simp) m)
    ((smul_set_mono (by simpa using room.self_of_nhds)).trans ((chart g h).choose_spec.1.trans (win i).ge)) h)
  replace k := k.trans (add_le_add (show _ ≤ Length.rate (u i g' h · y) from le_ciInf fun θ => (le_div_iff₀ θ.2).2 ((cost i).mul_le (R := 0) g' h hy θ.2.le)) le_rfl)
  have r : 0 < boxRank (A i).label (T i) U := mul_pos (mul_pos (A i).label.unit_pos
    (ENNReal.toReal_pos (o.measure_ne_zero _ ne.of_image) (measure_ne_top_of_subset l cpt.measure_ne_top))) (div_pos (𝔾.vol_pos (p i)) (by positivity))
  rw [rate _ _ (region_mono (by simp) hz), rate _ _ (region_mono (by simp) hy), one_smul, range, ← sub_le_iff_le_add', sub_sub_sub_cancel_left, ← sub_div, div_le_iff₀ r,
    boxRank, Lam.volume_onLeaf 1] at k
  unfold Lam.cellUnit; linear_combination k

end SteinbergForms.Deform
