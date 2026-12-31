import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.PartialLinearOperators
import Gln.GaussianModel.SteinbergForms.Lamination.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.ComplementaryParts
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.OperatorLifts
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices
import Gln.GaussianModel.Foundations.CodesAndCurves.Growth.Count

namespace SteinbergForms.Lam.Turn
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts SteinbergForms.Rotation Filter Topology MeasureTheory Function MulOpposite
open SteinbergForms.Lam.Lists (expand staircaseJets mass_singleton)
open SteinbergRankThree (AdicField Bop)

noncomputable section

section
variable {Ω : Lin} [Tensor Ω] {ι : Type} {X Y Z N : Ω.Sub Unit}

theorem exc_le_of_inf_le₂ (x : X ≤ N) (l : N ⊓ Y ≤ Z) : exc X Z ≤ exc X Y := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_mono (by order)) _
theorem exc_sup_left_eq_add₂ (X Y Z : Ω.Sub Unit) : exc (X ⊔ Y) Z = exc Y Z + exc X (Y ⊔ Z) := by simp [exc, sup_assoc]

theorem exc_finsetInf_le_sum₄ (X : Ω.Sub Unit) (s : Finset ι) (Y : ι → Ω.Sub Unit) : exc X (s.inf Y) ≤ ∑ a ∈ s, exc X (Y a) := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero₂.2 le_top).le
  | cons _ _ _ h => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le₂, h]

theorem exc_iInf_iSup_eq_prod [Complete Ω] [Fintype ι] {S : ι → Set Site} {X Y : ι → Ω.Sub Unit} (d : Pairwise fun a b => Disjoint (S a) (S b)) (x : ∀ a, On (S a) (X a))
    (y : ∀ a, On (S a) (Y a)) : exc (⨅ a, X a) (⨆ a, Y a) = ∏ a, exc (X a) (Y a) := by
  rw [← Finset.inf_univ_eq_iInf, ← Finset.sup_univ_eq_iSup]; exact Probe.Growth.exc_finset_inf_sup_eq_prod d x y _

end

section
variable [SteinbergRankThree.Datum] {σ : Scale} {P P₁ P₂ : Type} [Leaf P] [Leaf P₁] [Leaf P₂] (e : LeafHalves P P₁ P₂) {f : P → Cl} {𝕜 𝕜₀ : Coef}

def onFirst (A : (P₁ → Cl) → P₁ → Cl) (f : P → Cl) (z : P) : Cl := A (fun y => f (e.pair y (e.snd z))) (e.fst z)

theorem isReg_first (h : IsFn 𝕜 f) (w) : ∀ᶠ 𝕜 in atTop, IsFn 𝕜 fun y => f (e.pair y w) := (e.symm.exists_isFn_right h w).choose_spec.isReg

theorem onFirst_outer {A f₁} (h : ∀ 𝕜 ≥ 𝕜₀, IsLinear 𝕜 A) (k : IsFn 𝕜 f₁) (f₂) : onFirst e A (e.outer f₁ f₂) = e.outer (A f₁) f₂ := by
  ext; simp [onFirst, LeafHalves.outer, mul_comm _ (f₂ _), apply_const_mul (P := fun _ => P₁) (a := ()) h k]

theorem isOper_onFirst {A : σ → (P₁ → Cl) → P₁ → Cl} (h : IsOper A) : IsOper fun i => onFirst e (A i) := by
  refine ⟨?_, fun R => ?_⟩
  · refine h.linear.imp fun 𝕜₀ h => h.mono fun i h 𝕜 l => ?_
    have add {f g : P → Cl} (u : IsFn 𝕜 f) (v : IsFn 𝕜 g) : onFirst e (A i) (f + g) = onFirst e (A i) f + onFirst e (A i) g := funext fun z =>
      let ⟨F, l, u, v⟩ := ((eventually_ge_atTop 𝕜₀).and ((isReg_first e u (e.snd z)).and (isReg_first e v (e.snd z)))).exists
      congrFun ((h F l).add u v) _
    have smul (c : Cl) {𝕜} {f : P → Cl} (k : IsFn 𝕜 f) : onFirst e (A i) (c • f) = c • onFirst e (A i) f := funext fun z =>
      let ⟨_, k⟩ := (isReg_first e k (e.snd z)).exists; apply_const_mul (P := fun _ => P₁) (a := ()) h k c _
    refine ⟨fun {f} k => e.induction (f := f) k (fun c m f₁ f₂ a b => ?_) fun f g u v x y => add u v ▸ x.add y, add, fun _ => smul _⟩
    rw [smul c (e.isFn_outer a b), onFirst_outer e h a]
    exact (isFn_const m).mul (e.isFn_outer ((h 𝕜 l).isFn (a.mono bot_le)) (b.mono bot_le))
  obtain ⟨S, t, h⟩ := h.le R
  refine ⟨R ⊔ S, t, h.mono fun i h 𝕜 f k z m => ?_⟩
  obtain ⟨F, u⟩ := (isReg_first e k.1 (e.snd z)).exists
  rw [e.mem_region] at m
  exact h F _ ⟨u, fun y l => k.2 _ (e.pair_mem (region_mono le_sup_right l) (region_mono le_sup_left m.2))⟩ _ m.1

theorem onFirst_comp (A B : (P₁ → Cl) → P₁ → Cl) : onFirst e (fun f => A (B f)) f = onFirst e A (onFirst e B f) := by ext; simp [onFirst]

end

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V V₁ V₂ : Type} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁]
  [Fintype V₂] [DecidableEq V₂] {z : Hs₂} {g : LeafGroup}

def leavesOf (g : LeafGroup) (W : Set 𝔾) : Set LeafGroup := {h | shift g h 1 ∈ W}

theorem measurable_leavesOf (g) (ψ : Cell 𝔾) : MeasurableSet (leavesOf g ψ.supp) :=
  (ψ.isCompact_supp.isClosed.preimage (continuous_shift continuous_const continuous_id 1)).measurableSet

def cutOff (z : Hs₂) (t : Width) (i : σ) := expand (staircaseJets m {t} i) z

theorem isOper_cutOff (z t) : IsOper (cutOff (σ := σ) z t) := Cells.isOper_stair _ _

def Fills (T : Framing K) (z : Hs₂) (Y : Set LeafGroup) (t : Width) : Prop :=
  Almost (LinearMap.range (jetsOn T.label.toCuts Y z {t})) ((T.label.sections (canonical T.w)).map (jetsOn T.label.toCuts Y z {t}))

theorem exists_profile {C O : Set 𝔾} (c : IsCompact C) (o : IsOpen O) (s : C ⊆ O) : ∃ f : Profile 𝔾, (∀ u ∈ C, f u = 1) ∧ tsupport f ⊆ O ∧ ∀ u, f u ≤ 1 :=
  have ⟨f, a, b, c, d⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen c o s
  ⟨.ofFun f (fun u => (d u).1) f.continuous b, a, c, fun u => (d u).2⟩

theorem fills (T : Framing K) {O : Set 𝔾} {ψ : Cell 𝔾} {t : Width} (o : IsOpen O) (s : ψ.supp ⊆ O) (c : IsCompact (closure O)) (sp : Sparse graphSpread O) (p : t.Pos)
    (l : ∀ j, (unitThicknessEdgeWidthCost + 4 * peakDeg m) * t j < T.w j) (win : leavesOf g O ⊆ T.label.window) (range : O ⊆ Set.range (α := 𝔾) LeafGroup.toTranslationGroup) :
    Fills T z (leavesOf g ψ.supp) t := by
  have y : MeasurableSet (leavesOf g O) := (o.preimage (continuous_shift continuous_const continuous_id 1)).measurableSet
  suffices Fills T z (leavesOf g O) t by
    have e : jetsOn T.label.toCuts (leavesOf g ψ.supp) z {t} ∘ₗ jetsOn T.label.toCuts (leavesOf g O) z {t} = _ :=
      LinearMap.ext (jetsOn_jetsOn (measurable_leavesOf g ψ) y (fun _ h => s h) (by simp))
    simpa only [Fills, ← LinearMap.range_comp, ← Submodule.map_comp, e] using Almost.map this (jetsOn T.label.toCuts (leavesOf g ψ.supp) z {t})
  have fin := dim_range_jetsOn_ne_top T.label.toCuts y z {t}
  refine .of_dim_le fin ?_
  rw [inf_eq_right.2 LinearMap.map_le_range, ← ofReal_realModuleDim fin, ← ofReal_realModuleDim (dim_map_ne_top T.source.dim_ne_top _), ← inf_top_eq (T.label.sections _),
    ← T.source.excess_sub_ker_eq_rdim_map, dim_range_jetsOn _ y win (LeafGroup.toTranslationGroup g), mass_singleton p.le, T.source.sub_top, mul_comm (volume.real _), ← mul_assoc]
  have pos := mul_pos (cellUnit_pos T.label.toCuts) (𝔾.vol_pos p)
  have top : volume O ≠ ⊤ := measure_ne_top_of_subset subset_closure c.measure_ne_top
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀' pos).1 ((measureReal_mono (α := 𝔾) (s₂ := O) (by rintro _ ⟨h, k, rfl⟩; simpa [leavesOf, shift, onLeaf] using k) top).trans
    (ENNReal.toReal_le_of_le_ofReal (div_nonneg (exc_nonneg ..) pos.le) ?_)))
  rw [o.measure_eq_iSup_isCompact]
  refine iSup₂_le fun C sub => iSup_le fun c => ?_
  rw [← ofReal_measureReal c.measure_ne_top]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀' pos).2 ?_)
  obtain ⟨f, one, supp, le⟩ := exists_profile c o sub
  replace supp := ((Cell.supp_scale_subset t _).trans (Cell.supp_cube_subset f)).trans supp
  have peak : (t • Cell.cube f).peak ≤ t := Cell.peak_le p.le fun u _ k j => (((Cell.mem_scale_cube p).1 k).2 j).le.trans (mul_le_of_le_one_right (p j).le (le u))
  have a (j) := mul_nonneg unitThicknessEdgeWidthCost.cast_nonneg (p j).le
  have b (j) := mul_nonneg (peakDeg m).cast_nonneg (p j).le
  refine le_trans ?_ (excess_mono₃ le_rfl (T.source.sub_mono (B := cellKer _ (place g z) (t • Cell.cube f : Cell 𝔾))
    (A := T.label.sections (canonical T.w) ⊓ _) ?_ |>.trans' (T.source.sub_sections_inf _).ge))
  · refine le_of_le_of_eq ?_ (excess_K_eq_unit_mul_area_of_modular (ψ := t • Cell.cube f) T.frame_mem (fun j => ?_) fun A x B y => (T.K_inf
      (sp.mono le_rfl ((Cell.supp_subset (sup_le x y)).trans supp)) (fun j => by grw [(Cell.peak_mono (sup_le x y)).trans peak j]; linarith [l j, b j]) _).symm).symm
    · rw [Cell.area_scale p, ← mul_assoc, Cell.area_cube, ← integral_indicator_one c.measurableSet]
      refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall (Set.indicator_nonneg (by simp))) ((f.continuous.pow _).integrable_of_hasCompactSupport
        (f.hasCompactSupport.comp_left (g := (· ^ (2 * 𝔾.m))) (zero_pow (by have := 𝔾.m_pos; omega)))) (.of_forall (Set.indicator_le' (by simp +contextual [one])
          fun u _ => pow_nonneg (f.nonneg u) _))) pos.le
    have := rate_pos
    change _ * (t • Cell.cube f).peak j ≤ rate * T.w j
    grw [peak j]; nlinarith [l j, a j]
  refine fun s ⟨x, k⟩ => cellKer_anti ?_ ((mem_cellKer_prod (u := LeafGroup.toTranslationGroup g) x (smul_inv_smul ..) y win).2 ((only_mem_pointIdeal y).2 k))
  rintro ⟨u, a⟩ k
  obtain ⟨h, rfl⟩ := range (supp (Cell.mem_supp k))
  exact ⟨⟨g * h⁻¹, by simpa [leavesOf, shift] using! supp (Cell.mem_supp k), by simp [onLeaf]⟩, (Cell.le_peak k).trans peak⟩

variable (T : DisjointFramings K V) {X : K.Sub Unit}

def among (v : V₁ → V) (h : Injective v) : DisjointFramings K V₁ := ⟨fun a => T (v a), T.disjoint.comp_of_injective h⟩

def jetsAll (z : Hs₂) (Y : V → Set LeafGroup) (t : V → Width) : T.label.End := T.label.only (.pi .univ Y) * T.label.app fun i => onFactors fun a => cutOff z (t a) i

theorem fills_all {Y : V → _} {t : V → _} (y : ∀ a, MeasurableSet (Y a)) (h : ∀ a, Fills (T a) z (Y a) (t a)) :
    Almost (LinearMap.range (jetsAll T z Y t)) ((T.label.sections T.cocycle).map (jetsAll T z Y t)) := by
  have e := dim_range T.label.toCuts (.univ_pi y) (IsProjection.onFactors (P := fun _ => Hs₂) fun a => Cells.isProjection_stair (σ := σ) {t a} z)
  refine .of_dim_le (e.trans_ne ENNReal.ofReal_ne_top) (e.trans_le ?_)
  rw [inf_eq_right.2 LinearMap.map_le_range, ← ofReal_realModuleDim (dim_map_ne_top T.source.dim_ne_top _), ← inf_top_eq (T.label.sections _), ← T.source.excess_sub_ker_eq_rdim_map,
    T.source.sub_top, T.space_eq]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (excess_mono₃ le_rfl ((Label.Source.sub_ker_pi _ T.disjoint y fun a => isOper_cutOff z (t a)).trans_le inf_le_right)))
  rw [exc_iInf_iSup_eq_prod T.disjoint (fun a => (T a).source.on_space) fun a => (T a).source.on_sub_ker ((T a).source.on_only_app _ (isOper_cutOff ..))]
  refine le_trans (le_of_eq ?_) (Finset.prod_le_prod₀ (fun _ _ => realModuleDim_nonneg₂ _) fun a _ =>
    (ENNReal.toReal_mono (dim_map_ne_top (T a).source.dim_ne_top _) (Almost.dim_le (h a))).trans_eq (by simpa using! ((T a).source.excess_sub_ker_eq_rdim_map ⊤ (jetsOn _ (Y a) z {t a})).symm))
  simp only [jetsOn, rdim_range_of_isProjection _ (y _) (Cells.isProjection_stair _ z), Finset.prod_mul_distrib, DisjointFramings.label, Apart.unit_pi, Apart.window_pi, ← Set.pi_inter_distrib,
    Measure.real, volume_pi_pi, ENNReal.toReal_prod]

def secs (X : K.Sub Unit) : T.label.Sub := .map T.source.decode ((columnsOf X).comap (.pi fun _ => .id))

theorem mem_sections₂ {s} : s ∈ secs T X ↔ ∃ c, (Bop.val c).range ≤ X ∧ op c • T.source.sec = s := by simp [secs, columnsOf]
theorem secs_le_sections (X) : secs T X ≤ T.label.sections T.cocycle := Submodule.map_le_iff_le_comap.2 fun _ _ => Submodule.smul_mem _ _ T.source.sec_mem

variable {T} in
theorem sub_sections_eq (l : X ≤ T.source.space) : T.source.sub (secs T X) = X := by
  refine le_antisymm (opSpan_le_iff.2 ?_) (T.source.sub_eq _ ▸ le_inf l (le_of_ranges fun c l => le_opSpan ((mem_sections₂ T).2 ⟨c, l, rfl⟩)))
  rintro _ ⟨_, ⟨-, h⟩, rfl⟩
  obtain ⟨c, k, rfl⟩ := (mem_sections₂ T).1 h
  obtain ⟨x, e⟩ := exists_comp_of_range_le (k.trans l)
  rwa [map_smul, op_smul_eq_mul, ← Label.Source.proj, show T.source.proj * c = c from Bop.ext (by
    rw [map_mul, ← e]; exact (mul_assoc ..).symm.trans (congrArg (Bop.val · * x) T.source.proj_mul_proj))]

variable {T} in
theorem le_sub {B} (l : X ≤ T.source.space) : X ≤ T.source.sub B ↔ Almost (secs T X) B := by
  conv_lhs => rw [← sub_sections_eq l]
  rw [T.source.sub_le_sub_iff, inf_eq_right.2 (secs_le_sections T X)]

def axis (z : Hs₂) (a : V) (j : Fin 2) (t : ℝ) : T.label.Sub := T.label.vanishTo (fun y => gap (z j) (y a j)) t

def boxes (v : V₁ → V) (z : Hs₂) (Y : V₁ → Set LeafGroup) (t : V₁ → Width) : T.label.Sub :=
  (⨆ (a) (j), axis T z (v a) j (t a j)).comap (T.label.only ((fun g a => g (v a)) ⁻¹' .pi .univ Y))

theorem sub_cutOff {s} (e : T.label.only .univ s = s) (a t) :
    s - T.label.app (fun i => onFactor (P := fun _ => Hs₂) a (cutOff z t i)) s ∈ ⨆ j, axis T z a j (t j) := by
  have b := Diag.isBox_point a z
  rw [Jets.app_congr ((isOper_cutOff z t).onFactor (P := fun _ => Hs₂)) (b.isOper t 0), b.app_eq, ← sub_add_sub_cancel s ((slot a 0).along T.label.toCuts (fun _ => z 0) (t 0) s)]
  · exact add_mem (Submodule.mem_iSup_of_mem 0 ((b.axis 0).sub_along_mem e _)) (Submodule.mem_iSup_of_mem 1 ((b.axis 1).sub_along_mem (((b.axis 0).only_along _ _ _).trans (congrArg _ e)) _))
  filter_upwards [((Diag.isBox_leaf z).isOper (σ := σ) t 0).ext_outer (isOper_cutOff z t) (.of_forall fun i _ k =>
    (Cells.poly_poly_outer z (fun j => expo (t j) i) k).trans (by simp [cutOff, staircaseJets]))] with i h f k
  refine .trans (funext fun y => congrFun (h _ _ (k.eventually_slice y a).exists.choose_spec).symm _) ?_
  simpa [Diag.boxPoly] using! congr($(Diag.onFactor_boxPoly (σ := σ) a (1, z) (1, t)) i f)

variable (u : V₁ ⊕ V₂ ≃ V)

abbrev first := among T (fun a => u (.inl a)) (u.injective.comp Sum.inl_injective)
abbrev second := among T (fun a => u (.inr a)) (u.injective.comp Sum.inr_injective)

def lift := onFirst (Factors.power Hs₂ Γ LeafGroup u).leaf

theorem isOper_lift {A : σ → _} (h : IsOper A) : IsOper fun i => lift u (A i) := isOper_onFirst _ h

theorem pair_update (y : V → Hs₂) (a x) : letI e := (Factors.power Hs₂ Γ LeafGroup u).leaf; e.pair (update (e.fst y) a x) (e.snd y) = update y (u (.inl a)) x :=
  funext (u.surjective.forall.2 (by simp [update_apply]))

theorem lift_mix (a j D q) : lift u (mix z a j D q) = mix z (u (.inl a)) j D fun e y => q e fun a => y (u (.inl a)) := by
  ext; simp only [lift, onFirst, mix, part, slot_set, pair_update]; rfl

theorem lift_poly (a j D) : lift u ((slot a j).poly D fun _ => z j) = (slot (u (.inl a)) j).poly D fun _ => z j := by rw [poly_eq_mix, poly_eq_mix, lift_mix]; rfl

theorem isProduct : IsProduct (.power Hs₂ Γ LeafGroup u) T.label (first T u).label (second T u).label := isProduct_power _ _ _ _ (fun _ => rfl) fun _ => rfl

theorem lifts {A} (o : IsOper A) : (isProduct T u).Lifts (T.label.app fun i => lift u (A i)) ((first T u).label.app A) :=
  (isProduct T u).lifts_app (isOper_lift u o) o (o.linear.choose_spec.mono fun _ l _ _ k _ => onFirst_outer _ l k _)

variable {T u} {Y : V₁ → Set LeafGroup} {t : V₁ → Width} (y : ∀ a, MeasurableSet (Y a)) {A : σ → ((V₁ → Hs₂) → Cl) → (V₁ → Hs₂) → Cl}
include y

theorem ker_le_boxes : LinearMap.ker (T.label.only ((fun g a => g (u (.inl a))) ⁻¹' .pi .univ Y) * T.label.app fun i => lift u (onFactors fun a => cutOff z (t a) i)) ≤
    boxes T (fun a => u (.inl a)) z Y t := fun s k => by
  have o (l : List V₁) : IsOper fun (i : σ) f => l.foldr (fun a => onFactor (P := fun _ => Hs₂) a (cutOff z (t a) i)) f :=
    l.rec .id fun a _ h => ((isOper_cutOff z (t a)).onFactor (P := fun _ => Hs₂)).comp h
  have main {s} (e : T.label.only .univ s = s) (l : List V₁) : s - T.label.app (fun i => lift u fun f =>
      l.foldr (fun a => onFactor (P := fun _ => Hs₂) a (cutOff z (t a) i)) f) s ∈ ⨆ (a) (j), axis T z (u (.inl a)) j (t a j) := by
    induction l with
    | nil => simp [show (lift u fun f => f) = fun f => f by ext; simp [lift, onFirst, -Factors.power_leaf_pair]]
    | cons a l ih =>
      convert add_mem ih (Submodule.mem_iSup_of_mem a (sub_cutOff T (z := z) (by rw [only_app _ (isOper_lift u (o l)), e]) (u (.inl a)) (t a))) using 1
      rw [sub_add_sub_cancel, ← Module.End.mul_apply, ← Jets.app_comp ((isOper_cutOff z (t a)).onFactor (P := fun _ => Hs₂)) (isOper_lift u (o l))]
      congr 3; ext i f : 2
      refine (onFirst_comp _ (onFactor (P := fun _ => Hs₂) a _) _).trans ?_
      ext y; rw [onFirst]; simp only [onFactor, pair_update]; rfl
  rw [LinearMap.mem_ker, Module.End.mul_apply, only_app _ (isOper_lift u (.onFactors fun a => isOper_cutOff z (t a)))] at k
  have := main (only_univ_cut (Z := (fun g a => g (u (.inl a))) ⁻¹' .pi .univ Y) ((MeasurableSet.univ_pi y).preimage (by fun_prop)) s) Finset.univ.toList
  exact Submodule.mem_comap.2 ((Submodule.sub_mem_iff_left _ (by convert Submodule.zero_mem _ using 1; exact k)).1 this)

omit y in
theorem on_jetsAll (T : DisjointFramings K V₁) (o : IsOper A) (x) : (jetsAll T z Y t (T.label.app A T.source.sec) x).On T.source.sites := by
  have k := IsOper.onFactors (P := fun _ => Hs₂) fun a => isOper_cutOff (σ := σ) z (t a)
  simpa only [Jets.app_comp k o] using! T.source.on_only_app (.pi .univ Y) (k.comp o) x

theorem mem_boxes (o : IsOper A) {c d : Bop K} (h : jetsAll (first T u) z Y t (op c • (first T u).label.app A (first T u).source.sec) =
    jetsAll (first T u) z Y t (op d • (first T u).source.sec)) :
    op c • T.label.app (fun i => lift u (A i)) T.source.sec - op d • T.source.sec ∈ boxes T (fun a => u (.inl a)) z Y t := by
  have split {Φ Φ₁} (l : (isProduct T u).Lifts Φ Φ₁) (o : ∀ x, (Φ₁ (first T u).source.sec x).On (first T u).source.sites) (x) :
      Φ T.source.sec x = (second T u).source.sec (fun a => x (u (.inr a))) * Φ₁ (first T u).source.sec fun a => x (u (.inl a)) := by
    have e (w) : (isProduct T u).slice w T.source.sec = op ((second T u).source.sec w) • (first T u).source.sec := Jets.Fun.ext fun x => by
      have p {V} [Fintype V] [DecidableEq V] (T : DisjointFramings K V) (x) : T.source.sec x = _ := T.apart.tensor_apply (Label.Source.separate _ T.disjoint) x
      rw [IsProduct.slice_apply, Jets.smul_apply, unop_op, p, p, p, Bop.prod_halves u T.disjoint fun a => (T a).source.on_sec _]
      simp; rfl
    have := congr($(l.slice (Label.mem_sections.1 T.source.sec_mem).1 ((Factors.power Hs₂ Γ LeafGroup u).leaf.snd x)) ((Factors.power Hs₂ Γ LeafGroup u).leaf.fst x))
    rw [e, map_smul, IsProduct.slice_apply] at this
    refine .trans (.trans (congrArg _ (by simp [-Factors.power_leaf_pair])) this) (((o _).commute ((second T u).source.on_sec _) ?_).eq)
    exact Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => T.disjoint (by simp)
  have l := ((isProduct T u).lifts_only (.univ_pi y)).mul (lifts T u (.onFactors fun a => isOper_cutOff z (t a)))
  refine ker_le_boxes y ((map_sub ..).trans (sub_eq_zero.2 (Jets.Fun.ext fun x => ?_)))
  replace h := congr($h fun a => x (u (.inl a)))
  simp only [map_smul, Jets.smul_apply, unop_op] at h ⊢
  exact (congrArg (· * c) (split (l.mul (lifts T u o)) (on_jetsAll _ o) x)).trans (.trans (by rw [mul_assoc, mul_assoc _ _ d]; exact congrArg _ h)
    (congrArg (· * d) (split l ((first T u).source.on_only_app _ (.onFactors fun a => isOper_cutOff z (t a))) x)).symm)

theorem almost_lift (h : ∀ a, Fills (T (u (.inl a))) z (Y a) (t a)) (o : IsOper A) (far : On (first T u).source.sitesᶜ X) :
    letI M := secs T ((first T u).source.space ⊓ X); Almost M ((M ⊔ boxes T (fun a => u (.inl a)) z Y t).comap (T.label.app fun i => lift u (A i))) := by
  obtain ⟨π, off, -, idem, rfl⟩ := Bop.exists_proj_off (first T u).source.countable far
  have le (a b : Bop K) : (Bop.val (a * b)).range ≤ (Bop.val a).range := (Bop.range_mul a b).le.trans (Lin.Map.image_mono _ le_top)
  refine almost_iff_eventually.2 fun _ mem => ?_
  obtain ⟨c, k, rfl⟩ := (mem_sections₂ T).1 mem
  have fix : π * c = c := by
    obtain ⟨x, e⟩ := exists_comp_of_range_le (k.trans inf_le_right)
    exact Bop.ext (by rw [map_mul, ← e]; exact (mul_assoc ..).symm.trans (congrArg (Bop.val · * x) idem))
  filter_upwards [almost_iff_eventually.1 (fills_all (first T u) y h) _ ⟨op c • (first T u).label.app A (first T u).source.sec, rfl⟩] with e ⟨s, k, eq⟩
  refine Submodule.mem_sup.2 ⟨_, (mem_sections₂ T).2 ⟨π * (first T u).source.code s, le_inf ?_ (le ..), rfl⟩, _,
    mem_boxes (c := c * e) (d := π * (first T u).source.code s) y o (Jets.Fun.ext fun x => ?_), by simp [mul_smul]⟩
  · rw [← (first T u).source.proj_mul_code k, (off.commute (first T u).source.on_proj disjoint_compl_left).left_comm]; exact le ..
  rw [← (first T u).source.code_smul_sec k] at eq
  replace eq := congr(π * $eq x)
  simp only [map_smul, Jets.smul_apply, unop_op] at eq ⊢
  rw [mul_assoc, (off.commute (on_jetsAll _ o x) disjoint_compl_left).left_comm, ← mul_assoc π c, fix] at eq
  exact eq.symm.trans ((off.commute ((first T u).source.on_only_app _ (.onFactors fun a => isOper_cutOff z (t a)) x) disjoint_compl_left).left_comm _)

theorem sub_ker_le (o : IsOper A) : T.source.space ⊓ (first T u).source.sub (LinearMap.ker (jetsAll (first T u) z Y t * (first T u).label.app A)) ≤
    T.source.sub ((boxes T (fun a => u (.inl a)) z Y t).comap (T.label.app fun i => lift u (A i))) := by
  rw [T.source.sub_eq, (first T u).source.sub_eq]
  exact inf_le_inf_left _ (inf_le_of_right_le (opSpan_mono fun c k => by simpa using mem_boxes (T := T) (u := u) (z := z) (t := t) (c := c) (d := 0) y o (by simpa using k)))

end
end SteinbergForms.Lam.Turn
