import Gln.GaussianModel.AllRanks.ShtukaField.Genericity

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Blur.Dense
open Grand GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology 𝔸 Matrix Far Finset
open scoped NumberField
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} {I : Type} {ε H D : ℝ}

theorem alike_smul (g : GL (Fin n) 𝔸) (α) {a : Qbar} (z : a ≠ 0) (w) : Alike (FarPoint.model W ⟨g, a • α⟩ w) (FarPoint.model W ⟨g, α⟩ w) := by
  unfold FarPoint.model
  exact (FarPoint.alike_smul ⟨g, α⟩ ((levels W).frame (w * density g)).toActs (w := w) (l := id) z (by simp) (by simp) (by simp)).symm

def joint (t : FarTest L n) (x : t.Frames → FarPoint n) : ℝ :=
  solCount t.frame ((constants L).incl t.coeff) fun s => (x (t.frame s)).model W (t.kind (t.frame s)) (t.label s)

variable [HasField n]

def Congruent (ε H D : ℝ) (𝔭 : FPrime (Fld n)) (T T' : I → L.Sub Unit) : Prop := ∃ K K', Akin ε K T ∧ Alike K' T' ∧ (∀ i, Bdl (K i) ∧ ht (K i) ≤ H) ∧
  ∀ i, distAt (D • (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)).div 𝔭) (K' i) (K i) ≤ 3 * ε

variable {W} in
theorem Congruent.alike {𝔭 : FPrime (Fld n)} {T T' U U' : I → L.Sub Unit} (a : Alike T U) (b : Alike T' U') : Congruent W ε H D 𝔭 T T' → Congruent W ε H D 𝔭 U U'
  | ⟨K, K', x, y, h⟩ => ⟨K, K', x.trans_alike a, y.trans b, h⟩

theorem congruent_refine [Finite I] (l : I → Cond n) (w : Pos) (pos : 0 < ε) : ∀ᶠ N in divisible, ∀ᶠ g in recedingFilter n, ∀ α, ∃ H, ∀ D > 0, ∀ᶠ 𝔭 in cofinite,
    ∀ {q M g' α'}, Refines N M g g' → FCyclic 𝔭 q M α α' →
      Congruent W ε H D 𝔭 (fun i => FarPoint.model W ⟨g, intDir α⟩ w (l i)) fun i => FarPoint.model W ⟨g', intDir α'⟩ w (l i) := by
  filter_upwards [eventually_clusters W l w.2 pos, divisible_ne_zero] with N h z
  filter_upwards [h] with g h α
  obtain ⟨H, h⟩ := h α
  have s : 0 < w * density g := mul_pos w.2 (density_pos g)
  refine ⟨w * density g * H, fun D deep => ?_⟩
  filter_upwards [FPrime.tendsto_p.eventually_gt_atTop N,
    (FPrime.tendsto_log.const_mul_atTop (mul_pos pos s)).eventually_ge_atTop (D * fdeg n)] with 𝔭 large depth q M g' α' r c
  obtain ⟨K, K', akin, alike, height, cong⟩ := h r c (Nat.not_dvd_of_pos_of_lt z.bot_lt large)
    ((levels W).frame (w * density g)) ((levels W).frame (w * density g')) (((levels W).scale_width s).symm ▸ s)
    (by rw [Levels.scale_width _ s, Levels.scale_width _ (mul_pos w.2 (density_pos g')), r.density_eq, c.det_eq]; ring)
  simp only [Levels.scale_width _ s] at height cong
  unfold FarPoint.model
  exact ⟨K, K', akin, alike, height, fun i => (cong (Reduction.posDiv_prime (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)) 𝔭 deep) pos.le
    ((smul_smul ..).trans_le (smul_le_smul_of_nonneg_right depth (𝔭.div_nonneg W _))) i).trans_eq (by ring)⟩

theorem congruent_finite [Finite I] (l : I → Cond n) (w : Pos) (pos : 0 < ε) : ∀ᶠ g in recedingFilter n, ∀ (α : Fin n → Fld n) K, IsCompact K → ∃ H, ∀ D > 0,
    ∀ᶠ z : _ × FPrime (Fld n) in comap Units.val (𝓝 g.1) ×ˢ cofinite, realGL z.1 = realGL g → ∀ v, finite (address z.1 v) ∈ K →
      density z.1 < 2 * ‖z.2.hom (∑ i, v i * α i)‖ * density g →
      Congruent W ε H D z.2 (fun i => FarPoint.model W ⟨g, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ w (l i)) fun i => FarPoint.model W ⟨z.1, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ w (l i) := by
  obtain ⟨N, z, h⟩ := (divisible_ne_zero.and (congruent_refine W l w pos)).exists
  filter_upwards [h.recedingFilter_rat] with g h α K k
  obtain ⟨δ, int⟩ := exists_mul_mem_integralGL (finiteGL g)
  obtain ⟨N₀, z₀, den, whole⟩ := (divisible_ne_zero.and ((eventually_subset_lattice k).and (eventually_all.2 fun i => eventually_isIntegral ((α ᵥ* δ.1.map (↑)) i)))).exists
  obtain ⟨β, b⟩ : ∃ β : Fin n → 𝓞 (Fld n), ∀ i, (β i : Fld n) = N₀ * (α ᵥ* δ.1.map (↑)) i := ⟨fun i => ⟨_, whole i⟩, fun _ => rfl⟩
  have same (g : GL (Fin n) 𝔸) : Alike (FarPoint.model W ⟨g * ratGL δ, intDir β⟩ w) (FarPoint.model W ⟨g, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ w) := by
    rw [← FarPoint.model_mul_rat W ⟨g, _⟩ δ]
    convert alike_smul W _ _ (Nat.cast_ne_zero.2 z₀) w using 3
    ext i; rw [intDir, b]; simp [vecMul, dotProduct]
  have near : ∀ᶠ X in 𝓝 g.1, ∀ i j, ((X * (ratGL δ).1 - g.1 * (ratGL δ).1 : Matrix _ _ 𝔸) i j).2 ∈ multiples N := eventually_all.2 fun i => eventually_all.2 fun j =>
    (continuous_snd.comp (.matrix_elem (by fun_prop) i j)).continuousAt.eventually_mem ((isOpen_multiples (Nat.cast_ne_zero.2 z)).mem_nhds (by simp))
  refine (h δ β).imp fun H h D deep => ?_
  filter_upwards [(tendsto_comap.eventually near).prod_mk ((h D deep).and (FPrime.tendsto_p.eventually_gt_atTop N₀))]
  rintro ⟨g', 𝔭⟩ ⟨near, h, large⟩ re v m lt
  have co := Nat.not_dvd_of_pos_of_lt z₀.bot_lt large
  obtain ⟨γ, M, e, r⟩ := exists_refines_of_near (g := g * ratGL δ) (g' := g' * ratGL δ) (N := N) (by rwa [map_mul]) (by simpa using re) near
  obtain ⟨v, rfl⟩ := ((mulVec_surjective_iff_isUnit.2 δ.isUnit).comp (mulVec_surjective_iff_isUnit.2 γ.isUnit)) v
  replace m := den _ m
  rw [Function.comp_apply, ← address_mul_rat, ← address_mul_rat, finite_address_eq, integralGL_mem_iff r.2] at m
  obtain ⟨q, β', c, e⟩ := exists_fieldCyclic e β co m <| by
    have : density g' = M.det.natAbs * density g := by simpa [density] using r.density_eq
    rw [Function.comp_apply, sum_mulVec_mul, this, mul_lt_mul_iff_left₀ (density_pos g)] at lt
    simp only [b, mul_left_comm _ (N₀ : Fld n), ← Finset.mul_sum]
    rwa [map_mul, norm_mul, map_natCast, Padic.norm_natCast_eq_one_iff.2 (𝔭.p.2.coprime_iff_not_dvd.2 co), one_mul]
  refine (h r c).alike ((same g).comp l) (Alike.comp (.trans ?_ (same g')) l)
  rw [e, ← FarPoint.model_mul_rat W ⟨g' * ratGL δ, _⟩ γ]
  exact alike_smul W _ _ (Nat.cast_ne_zero.2 c.pos.ne') w

variable (n) in
structure Finer where
  l : Filter ℝ
  [neBot : l.NeBot]
  a : Fin (frank n)
  h : ℝ → GL (Fin n) 𝔸
  w : ℝ → GL (Fin n) 𝔸
  𝔭 : ℝ → FPrime (Fld n)
  linear (i) : w i ∈ linearGL n
  recede : Tendsto w l (recedingFilter n)
  one : Tendsto h l (𝓝 1)
  near : Tendsto (fun i => (h i * w i).1) l (𝓝 1)
  large : Tendsto 𝔭 l cofinite
  real (i) : realGL (h i * w i) = 1
  pole : ∃ K, IsCompact K ∧ ∀ᶠ i in l, ∃ v, finite (address (h i * w i) v) ∈ K ∧ density (h i * w i) < 2 * ‖(𝔭 i).hom (∑ j, v j * linDir n (Pi.single a (1 : Fld n)) j)‖

attribute [instance] Finer.neBot

open RamanujanBound.Cusp (global) in
open Grand.Refine in
instance [NeZero n] : Nonempty (Finer n) := by
  obtain ⟨⟨X, bounded⟩, M, 𝔭, ρ, large, near, det, pole⟩ := approaches_one (F := Fld n) (k := frank n)
  have le := Ultrafilter.of_le (atBot : Filter ℝ)
  replace pole := pole.filter_mono le
  simp only [Ultrafilter.eventually_exists_iff] at pole
  obtain ⟨a, b, pole⟩ := pole
  obtain ⟨K, k, m⟩ := exists_compact_mem_nhds X
  set g := fun t : ℝ => RamanujanBound.Cusp.torus (Fld n) fun _ : Fin (frank n) => t
  let w (i) := resGL n (g i * global (M i))
  have lim : Tendsto w atBot (comap Units.val (𝓝 (1 : GL (Fin n) 𝔸).1)) := map_one (resGL n) ▸ tendsto_res near
  let h (i) := joinGL (realGL (w i))⁻¹ 1
  have one : Tendsto h atBot (𝓝 1) :=
    ((continuous_joinGL (g := fun A => A⁻¹) (k := fun _ => 1) (by fun_prop) continuous_const).tendsto' _ _ (by simp)).comp ((tendsto_realGL_near 1).comp lim)
  refine ⟨Ultrafilter.of (atBot : Filter ℝ), a, h, w, 𝔭, fun _ => restrictScalarsGL_mem .., .mono_left ?_ le, one.mono_left le, .mono_left ?_ le, large.mono_left le, fun i => by simp [h],
    _, k.image (f := fun Y => finite (adelicCoordinates n (Y *ᵥ Pi.single b 1))) (continuous_finite.comp ((continuous_adelicCoordinates₃ n).comp (continuous_id.matrix_mulVec continuous_const))), ?_⟩
  · have : Tendsto (fun i => resGL n (g i)) atBot (recedingFilter n) := by
      simp only [g, restrictScalarsGL_torus]
      exact tendsto_torus.comp (tendsto_atBot.2 fun b => eventually_all.2 fun i => eventually_le_atBot (b i))
    exact tendsto_iff_eventually.2 fun _ e => (this.eventually e.recedingFilter_rat).mono fun i h => by simpa only [w, map_mul, restrictScalarsGL_global] using h _
  · simpa [Function.comp_def] using ((Units.continuous_val.tendsto _).comp one).mul (tendsto_comap_iff.1 lim)
  filter_upwards [pole, le (bounded.eventually_mem m), le ((det.const_mul (3 / 2)).eventually_const_lt (u := 1) (by norm_num)),
    le (((continuous_density.tendsto _).comp one).eventually_lt_const (u := 4 / 3) (by norm_num))] with i pole m index dense
  refine ⟨restrictionCoordinates n ((M i)⁻¹.1 · b), ⟨_, m, ?_⟩, ?_⟩
  · rw [show ∀ v, finite (address (h i * w i) v) = finite (address (w i) v) by simp [finite_address_eq, h], address_apply, ← adelicCoordinates_rat, restrictScalarsGL_adelicCoordinates]
    simp only [mulVec_single_one]
    exact congrArg (fun x : RamanujanBound.Cusp.GA _ (Fld n) => finite (adelicCoordinates n (x.1 · b))) (mul_inv_cancel_right (g i) (global (M i))).symm
  have := sum_linDir n ((M i)⁻¹.1 · b) (Pi.single a (1 : Fld n))
  simp only [Rat.smul_def, Pi.single_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', Algebra.algebraMap_self_apply] at this
  have lt : density (w i) < 3 / 2 * ‖(𝔭 i).hom ((M i)⁻¹.1 a b)‖ := by
    simp only [w, map_mul (resGL n), restrictScalarsGL_global, density, map_mul absDet, absDet_rationalGL, absDet_restrictScalarsGL, mul_one]
    rw [inv_lt_iff_one_lt_mul₀ (GaussianFoundations.Ideles.inorm_pos _)]
    linarith [mul_le_mul_of_nonneg_left pole (GaussianFoundations.Ideles.inorm_pos (g i).det).le, index]
  rw [this]
  exact (density_mul ..).trans_lt ((mul_lt_mul'' dense lt (density_pos _).le (density_pos _).le).trans_eq (by ring))

namespace Finer
variable (𝓕 : Finer n)

abbrev pt (g : GL (Fin n) 𝔸) : FarPoint n := ⟨g, fun j => embeddingInAlgebraicClosure₂ n (linDir n (Pi.single 𝓕.a (1 : Fld n)) j)⟩

theorem congruent [Finite I] (l : I → Cond n) (w : Pos) (pos : 0 < ε) : ∀ᶠ g in recedingFilter n, ∃ H, ∀ D > 0, ∀ᶠ j in 𝓕.l,
    Congruent W ε H D (𝓕.𝔭 j) (fun i => (𝓕.pt g).model W w (l i)) fun i => (𝓕.pt (g * (𝓕.h j * 𝓕.w j))).model W w (l i) := by
  obtain ⟨K, k, pole⟩ := 𝓕.pole
  filter_upwards [congruent_finite W l w pos] with g h
  refine (h (linDir n (Pi.single 𝓕.a (1 : Fld n))) _ (k.image (f := ((finiteGL g).1 *ᵥ ·)) (by fun_prop))).imp fun H h D deep => ?_
  have t : Tendsto (fun j => g * (𝓕.h j * 𝓕.w j)) 𝓕.l (comap Units.val (𝓝 g.1)) := tendsto_comap_iff.2 (by simpa [Function.comp_def] using 𝓕.near.const_mul g.1)
  filter_upwards [(t.prodMk 𝓕.large).eventually (h D deep), pole] with j h ⟨v, m, lt⟩
  refine h (by rw [map_mul, 𝓕.real, mul_one]) v ⟨_, m, by simp [finite_address_eq]⟩ ?_
  rw [density_mul, mul_comm]; exact mul_lt_mul_of_pos_right lt (density_pos g)

theorem joint_le (t : FarTest L n) (pos : 0 < ε) : ∃ S ∈ recedingFilter n, ∀ G : t.Frames → GL (Fin n) 𝔸, (∀ a, G a ∈ S) →
    ∀ᶠ j in 𝓕.l, joint W t (fun a => 𝓕.pt (G a * (𝓕.h j * 𝓕.w j))) ≤ joint W t (fun a => 𝓕.pt (G a)) + ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt pos (weightOf ((constants L).incl t.coeff) + 3 * Fintype.card t.Slots + 1)
  refine ⟨_, eventually_all.2 fun a => 𝓕.congruent W t.label (t.kind a) d, fun G m => ?_⟩
  choose H h using fun a => m a a
  obtain ⟨D, deep, low⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop (∑ s, H (t.frame s) + ht ((constants L).incl t.coeff))).eventually_le_const d)).exists
  filter_upwards [eventually_all.2 fun a => h a D deep] with j h
  choose K K' akin alike height cong using h
  have v := Reduction.posDiv_prime (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)) (𝓕.𝔭 j) deep
  have x (a) (s : {s // t.frame s = a}) : t.frame s = a := s.2
  have a : joint W t (fun a => 𝓕.pt (G a * (𝓕.h j * 𝓕.w j))) ≤ _ := solCount_le_of_below (ε := 0) t.frame ((constants L).incl t.coeff) (K' := fun s => K' (t.frame s) s)
    fun a => by simp only [x a]; exact (alike a).ge.comp (Subtype.val (p := (t.frame · = a)))
  have b : _ ≤ joint W t (fun a => 𝓕.pt (G a)) + _ := solCount_le_of_below (ε := δ) t.frame ((constants L).incl t.coeff) (K := fun s => K (t.frame s) s)
    fun a => by simp only [x a]; exact (akin a).le.comp (Subtype.val (p := (t.frame · = a)))
  have := solCount_le_of_distAt t.frame (K := fun s => K (t.frame s) s) (fun s => K' (t.frame s) s) v ((constants L).incl_mem t.coeff).1 fun s => (height ..).1
  grw [sum_le_sum fun s _ => (height (t.frame s) s).2, sum_le_sum fun s _ => cong (t.frame s) s] at this
  simp only [map_smul, (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)).divisorDegree_div, smul_eq_mul, mul_one, sum_const, card_univ, nsmul_eq_mul, id] at this low
  linarith
  exact v.pos.le

theorem genericCount_le (t : FarTest L n) (pos : 0 < ε) : ∃ S ∈ recedingFilter n, ∀ G : t.Frames → GL (Fin n) 𝔸, (∀ a, G a ∈ S) → ∀ t' : FarTest L n,
    (∀ g, (𝓕.pt g).count W t' = joint W t fun a => 𝓕.pt (G a * g)) → genericCount W t' ≤ (𝓕.pt 1).count W t' + ε := by
  have d : 0 < ε / 3 := by positivity
  obtain ⟨S, s, h⟩ := 𝓕.joint_le W t d
  refine ⟨S, s, fun G m t' e => ?_⟩
  obtain ⟨j, a, b, c⟩ := ((h G m).and ((𝓕.recede.eventually (eventually_le_count W t' d)).and ((𝓕.one.prodMk 𝓕.recede).eventually (eventually_count_near W t' d)))).exists
  replace b := b (𝓕.pt 1).α ((FarPoint.isLinear_iff_isLinDir (𝓕.linear j)).2 ((isLinDir_linDir ..).map (Algebra.ofId _ _)))
  replace c := neg_lt_of_abs_lt (c (𝓕.pt 1).α)
  have := e 1
  simp only [mul_one] at this
  rw [← e, ← this] at a
  dsimp only [pt] at a b c ⊢; linarith

end Finer
end FormsAsCovers.Blur.Dense
