import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.LiouvilleSolutions
import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.SpanningRows
import Gln.GaussianModel.SteinbergForms.Theta.OrdinaryConfigurations.Main
import Gln.GaussianModel.SteinbergForms.Theta.SolutionCounts
import Gln.GaussianModel.MaassForms.AdicConstants.BoundedMatrices

noncomputable section
namespace SteinbergForms.Theta.Many
open GaussianFoundations Lin.Sub Maass Filter Topology Finset NumberField Module
open GaussianFoundations.Motives (Qbar)
open Fintype (card)
open Real (exp)
open scoped Matrix

variable {τ : Scale} {ι κ μ : τ → Type} {K α : Type} [Field K] [NumberField K] [Fintype α] {L : Lin} [World L] {w : InfinitePlace K} {x y : ℝ}

def Small (w : InfinitePlace K) (a : ∀ i, Matrix (κ i) (ι i) K) (x : ℝ) : Prop := ∀ᶠ i in τ.𝒰, ∀ u u', w (a i u u') ≤ exp (x * τ.N i)

theorem two_le_exp (i : τ) : 2 ≤ exp (τ.N i) := by linarith [Real.add_one_le_exp (τ.N i), (Nat.one_le_cast (α := ℝ)).2 (τ.N_pos i)]

theorem house_le_iff {a : K} : house a ≤ x ↔ ∀ w : InfinitePlace K, w a ≤ x := by
  rw [InfinitePlace.le_iff_le]; exact canonicalEmbedding.norm_le_iff a x

section
variable {a b : ∀ i, Matrix (κ i) (ι i) K}

theorem eventually_small (h : Adic.Admissible a) (w) : ∀ᶠ x in atTop, Small w a x := by
  obtain ⟨D, h⟩ := h
  filter_upwards [eventually_ge_atTop (D none / finrank ℚ K)] with x l
  refine h.mono fun i h u u' => house_le_iff.1 (le_of_pow_le_pow_left₀ finrank_pos.ne' (Real.exp_nonneg _) ((h none u u').trans ?_)) w
  rw [← Real.exp_nat_mul, ← mul_assoc]; grw [← (div_le_iff₀' (mod_cast finrank_pos)).1 l]

omit [NumberField K] in
theorem Small.smul {c : τ → K} (h : ∀ᶠ i in τ.𝒰, w (c i) ≤ exp (x * τ.N i)) (k : Small w a y) {z} (l : x + y ≤ z) : Small w (fun i => c i • a i) z := by
  filter_upwards [h, k] with i h k u u'
  grw [Matrix.smul_apply, smul_eq_mul, map_mul, h, k, ← Real.exp_add, ← add_mul, l]

theorem admissible_third (k : ℕ) : Adic.Admissible (Adic.asMatrix fun i : τ => (3⁻¹ : K) ^ (k * τ.N i)) := .pow _ (C := k) (by simp)

omit [NumberField K] in
theorem third_le (w : InfinitePlace K) (k : ℕ) (i : τ) : w (3⁻¹ ^ (k * τ.N i)) ≤ exp (-k * τ.N i) := by
  rw [map_pow, map_inv₀, show w 3 = 3 from w.map_natCast 3, show -k * (τ.N i : ℝ) = (k * τ.N i : ℕ) * -1 by simp, Real.exp_nat_mul, Real.exp_neg]
  gcongr; exact Real.exp_one_lt_three.le

theorem exists_admissible (a : InfinitePlace K → ∀ i, Matrix (κ i) (ι i) K) (h : ∀ w, Small w (a w) 0) (T : ℝ) :
    ∃ b, Adic.Admissible b ∧ ∀ w, Small w (fun i => b i - a w i) T := by
  obtain ⟨C, near⟩ := exists_integer_near K
  obtain ⟨k, l⟩ := exists_nat_ge (1 - T)
  choose b near using fun i u u' => near fun w => 3 ^ (k * τ.N i) * a w i u u'
  have big := (Real.tendsto_exp_atTop.comp τ.tendsto_cast).eventually_ge_atTop C
  refine ⟨fun i => (3⁻¹ : K) ^ (k * τ.N i) • Matrix.of fun u u' => (b i u u' : K), (admissible_third k).smul ?_, fun w => ?_⟩
  · refine Adic.Below.admissible (.of_isIntegral (C := k * Real.log 3 + 2) ?_)
    filter_upwards [eventually_all.2 h, big] with i h (big : _ ≤ exp _) u u'
    refine ⟨(b i u u').2, house_le_iff.2 fun w => ?_⟩
    have o : (1 : ℝ) ≤ 3 ^ (k * τ.N i) := one_le_pow₀ (by simp)
    have := two_le_exp i
    calc _ = w (b i u u' - 3 ^ (k * τ.N i) * a w i u u' + 3 ^ (k * τ.N i) * a w i u u') := by simp
      _ ≤ exp (τ.N i) + 3 ^ (k * τ.N i) := (w.1.add_le ..).trans (add_le_add ((near i u u' w).trans big) (show w _ ≤ _ by
        grw [map_mul, h, map_pow, show w 3 = 3 from w.map_natCast 3]; simp))
      _ ≤ 3 ^ (k * τ.N i) * (exp (τ.N i) * 2) := by nlinarith
      _ ≤ exp (Real.log 3) ^ (k * τ.N i) * (exp (τ.N i) * exp (τ.N i)) := by rw [Real.exp_log three_pos]; gcongr
      _ = _ := by simp only [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  filter_upwards [big] with i (big : _ ≤ exp _) u u'
  calc _ = w (3⁻¹ ^ (k * τ.N i) * (b i u u' - 3 ^ (k * τ.N i) * a w i u u')) := by congr 1; simp [mul_sub]
    _ ≤ _ := by grw [map_mul, third_le, near, big, ← Real.exp_add, ← add_one_mul, show -k + 1 ≤ T by linarith]

end

section
variable (𝓦 : Wide τ K L) (R : Chart ι) {a : ∀ i, Matrix (ι i) (ι i) K} {c c' : τ → K}

def scalar (c : τ → K) : L.Map Unit Unit := 𝓦.act ((Chart.unit τ).kernel (Adic.asMatrix c))

theorem act_smul (h : Adic.Admissible a) (k : Adic.Admissible (Adic.asMatrix c)) : 𝓦.act (R.kernel fun i => c i • a i) = 𝓦.act (R.kernel a) * scalar 𝓦 c := by
  rw [scalar, ← 𝓦.act_tens R (.unit τ) (by simp) h k]
  refine congrArg _ (Eq.symm (Chart.kernel_eq (fun _ => Prod.fst)  (fun i u v x y => ?_) (by simp [mul_comm]) (by simp)))
  rw [Chart.links_tens]; simp [Chart.Links, Chart.unit]

def poles (D : Spot K →₀ ℝ) : L.Div := 𝓦.divisor (D.erase none)

theorem poles_inf {D : Spot K →₀ ℝ} (h : 0 ≤ D) (p : 0 ≤ x) : poles 𝓦 D ⊓ x • 𝓦.div none = 0 := by
  have z : (D.erase none ⊓ .single none x : Spot K →₀ ℝ) = 0 := by ext (_ | v) <;> simp [p]; exact h _
  simpa [z, poles] using (𝓦.divisor_inf (D.erase none) (.single none x)).symm

theorem mem_scalar (h : Adic.Admissible (Adic.asMatrix c)) {X : L.Sub Unit} {x} (m : x ∈ X) : scalar 𝓦 c x ∈ X :=
  ((Adic.image_of_indep (On.indep_compl (𝓦.on_act (.unit τ) h) (Y := X) (by simp))).le (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)).2

theorem ht_relComp_le {κ : Type} [Finite κ] {S : L.Sub (Unit ⊕ κ)} {T : L.Sub (Unit ⊕ Unit)} (s : Bdl S) (t : Bdl T) : ht (S.relComp T) ≤ ht S + ht T := by
  have s' : Bdl S.relSymm := Bdl.comap s
  refine (ht_map_le _ (Bdl.inf (Bdl.comap t) (Bdl.comap s'))).trans ((ht_inf_le (Bdl.comap t) (Bdl.comap s')).trans ?_)
  grw [ht_comap_le _ s', ht_comap_le _ t, relSymm, ht_comap_le _ s, add_comm]

theorem le_rk_preimage (f : L.Map Unit Unit) (X) : rk X ≤ rk (f.preimage X) := by
  grw [f.rk_preimage, excess_mono₃ (le_top (a := f.range)) le_rfl, excess_of_ge₂ le_top]; simp

omit [NumberField K] in
theorem Small.lim (h : Small w a x) (y) (l : x < y) : Small w a y := h.mono fun _ h _ _ => by grw [h, l]

theorem eventually_mor (h : Adic.Admissible a) (s : ∀ w, ∀ y > -x, Small w a y) :
    ∀ᶠ D in atTop, (𝓦.act (R.kernel a)).Mor 0 fun _ => poles 𝓦 D - (finrank ℚ K * x) • 𝓦.div none := by
  obtain ⟨E, e⟩ := id h
  filter_upwards [eventually_ge_atTop E] with D l
  have s : Adic.SizeLe a (D.erase none - .single none (finrank ℚ K * x)) := fun v c lt => by
    have d : (0 : ℝ) < finrank ℚ K := mod_cast finrank_pos
    obtain _ | v := v
    · filter_upwards [eventually_all.2 fun w => s w (c / finrank ℚ K) ((lt_div_iff₀' d).2 (by simpa using lt))] with i s u u'
      exact (pow_le_pow_left₀ (house_nonneg _) (house_le_iff.2 fun w => s w u u') _).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; field)
    · exact e.mono fun i e u u' => by grw [e, l (some v), ← lt.le]; simp
  refine Lin.Map.mor_iff.2 ⟨𝓦.bdl_graph R h, ?_⟩
  simpa [Degrees.ht_top, poles, Pi.zero_def, -Finsupp.single_mul] using (𝓦.deg_graph R h s).ge

end

def HeightLe (a : ∀ i, Matrix (κ i) (ι i) K) (h : ℝ) : Prop := ∀ᶠ i in τ.𝒰, ∀ u u', IsIntegral ℤ (a i u u') ∧ house (a i u u') ≤ exp (h * τ.N i)

theorem HeightLe.admissible {a : ∀ i, Matrix (κ i) (ι i) K} (h : HeightLe a x) : Adic.Admissible a := (Adic.Below.of_isIntegral h).admissible

variable (W : AllFields τ L) (j : K →+* Qbar) (R : Chart ι)

theorem degree_smul_infinite_divisor (x : ℝ) : ddeg ((finrank ℚ K * x) • (W.wide j).div none) = x := by
  have : (finrank ℚ K : ℝ) ≠ 0 := mod_cast finrank_pos.ne'
  rw [map_smul, Wide.divisorDegree_div, W.unit_wide, smul_eq_mul]; field

theorem HeightLe.mor {a : ∀ i, Matrix (ι i) (ι i) K} (h : HeightLe a x) : ((W.wide j).act (R.kernel a)).Mor 0 fun _ => (finrank ℚ K * x) • (W.wide j).div none :=
  Lin.Map.mor_iff.2 ⟨Wide.bdl_graph _ R h.admissible, by
    simpa [Degrees.ht_top, Pi.zero_def, -Finsupp.single_mul] using ((W.wide j).deg_graph R h.admissible (Adic.Below.of_isIntegral h).sizeLe).ge⟩

theorem ht_le_of_mor {κ : Type} [Finite κ] {f : L.Map Unit κ} (p : 0 ≤ x) (m : f.Mor 0 fun _ => (finrank ℚ K * x) • (W.wide j).div none) : ht f.graph ≤ x :=
  (ht_graph_le m (Subtype.coe_le_coe.1 (smul_nonneg (α := ℝ) (β := _ → ℝ) (by positivity) ((W.wide j).div_nonneg none)))).trans_eq (degree_smul_infinite_divisor W j x)

variable [∀ i, Fintype (ι i)]

abbrev ofMatrices {α : Type} {κ : α → τ → Type} (A : ∀ a i, Matrix (κ a i) (ι i) K) : Config L α := .ofSubspaces W (.id _) R fun a i => LinearMap.ker ((A a i).map j).mulVecLin

theorem exists_square {k ι κ : Type} [Field k] [Fintype ι] [Nonempty κ] (A : Matrix κ ι k) :
    ∃ e : ι → κ, LinearMap.ker (A.submatrix e id).mulVecLin = LinearMap.ker A.mulVecLin := by
  obtain ⟨μ, a, -, s, l⟩ := exists_linearIndependent' k A.row
  have := l.finite; have := Fintype.ofFinite μ
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := μ) (β := ι) (by simpa using l.fintype_card_le_finrank)
  refine ⟨Function.extend f a fun _ => Classical.arbitrary _, le_antisymm (fun x h => funext fun r => ?_) fun x h => funext fun _ => congrFun h _⟩
  refine (s.ge.trans (Submodule.span_le (p := LinearMap.ker ((dotProductBilin k k).flip x)).2 (Set.range_subset_iff.2 fun m => ?_))) (Submodule.subset_span ⟨r, rfl⟩)
  have : A (Function.extend f a _ (f m)) ⬝ᵥ x = 0 := congrFun h (f m)
  rwa [f.injective.extend_apply] at this

theorem count_le_submatrix {ν : τ → Type} (A : α → ∀ i, Matrix (κ i) (ι i) K) (e : α → ∀ i, ν i → κ i) (Y) :
    (ofMatrices W j R A).count Y ≤ (ofMatrices W j R fun a i => (A a i).submatrix (e a i) id).count Y :=
  Config.count_comap_le (.ofSubspaces W (.id _) R id) (p := fun a i => LinearMap.ker ((A a i).map j).mulVecLin)
    (q := fun a i => LinearMap.ker (((A a i).submatrix (e a i) id).map j).mulVecLin)
    fun a => .inr (.inr ⟨a, admissibleCommonKer_mono (.of_forall fun _ _ h => funext fun _ => congrFun h _), le_rfl⟩)

variable {W R} [HasAdic W] [∀ i, DecidableEq (ι i)] (full : IsFull W R) {Y : α → L.Sub Unit}

omit [HasAdic W] [∀ i, DecidableEq (ι i)] [∀ i, Fintype (ι i)] in
variable (R Y) in
theorem exists_perm_off : ∃ g, ∀ a, On (↑R.sites)ᶜ (perm g (Y a)) := by
  obtain ⟨g, o⟩ := Config.exists_off (⟨R.sites, R.sites.countable_toSet, fun _ => ⊤, fun _ => GaussianFoundations.Class.top _⟩ : Config L Unit) Y
  exact ⟨g⁻¹, fun a => On.mono (On.image (o a) g⁻¹) (by rintro _ ⟨s, n, rfl⟩ m; exact n ⟨_, m, by simp⟩)⟩

include full

theorem count_ofMatrices {A : α → ∀ i, Matrix (ι i) (ι i) K} (h : ∀ a, Adic.Admissible (A a)) (o : ∀ a, On (↑R.sites)ᶜ (Y a)) :
    (ofMatrices W j R A).count Y = rk ((Lin.Map.tuple fun a => (W.wide j).act (R.kernel (A a))).preimage (.pi Y)) := by
  have e (a) : (ofMatrices W j R A).ker a ⊔ Y a = ((W.wide j).act (R.kernel (A a))).preimage (Y a) := by
    rw [Config.ofSubspaces_ker, full.admissibleCommonKer_eq j (h a) (.of_forall fun _ => rfl), RingHom.id_comp, sup_comm, ← Lin.Map.preimage_image,
      Adic.image_of_indep (On.indep_compl (Matrices.on_act _ R (h a)) (o a))]
    ext; simp
  rw [Config.count_eq (c := ofMatrices W j R A) o]; congr 1; ext x; simp only [Config.mem_sol, e]; simp

theorem le_count_of_small [∀ i, Nonempty (κ i)] {A : α → ∀ i, Matrix (κ i) (ι i) K} {k : ℕ} {θ s : ℝ} (h : ∀ a, HeightLe (A a) k) (n : ∀ a, Neutral (Y a)) (p : 0 < θ)
    (near : ∀ w, ∃ B : α → ∀ i, Matrix (κ i) (ι i) K, (∀ a, Adic.Admissible (B a)) ∧ (∀ a, Small w (fun i => A a i - B a i) (-θ - 1)) ∧ s ≤ (ofMatrices W j R B).count Y) :
    s - 3 * k / θ ≤ (ofMatrices W j R A).count Y := by
  classical
  choose r hr using fun a i => exists_square ((A a i).map j)
  obtain ⟨g, off⟩ := exists_perm_off R Y
  choose B hB small many using near
  let A' a i := (A a i).submatrix (r a i) id
  let B' w a i := (B w a i).submatrix (r a i) id
  replace h (a) : HeightLe (A' a) k := (h a).mono fun _ h _ _ => h ..
  replace hB (w a) : Adic.Admissible (B' w a) := (hB w a).submatrix _ _
  have hA (a) := (h a).admissible
  replace small (w a) : Small w (fun i => A' a i - B' w a i) (-θ - 1) := (small w a).mono fun _ h _ _ => h ..
  replace many (w) := (many w).trans ((count_le_submatrix W j R _ r Y).trans_eq ((Config.count_perm _ g Y).symm.trans (count_ofMatrices j full (hB w) off)))
  rw [show ofMatrices W j R A = ofMatrices W j R A' from congrArg _ (funext₂ hr).symm, ← Config.count_perm _ g, count_ofMatrices j full hA off]
  obtain ⟨T, pT, big⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun w => eventually_all.2 fun a => eventually_all.2 (eventually_small ((hA a).sub (hB w a))))).exists
  choose e he close using fun w : InfinitePlace K => exists_admissible (τ := τ) (fun v => Adic.asMatrix fun _ => if w = v then 1 else 0)
    (fun v => .of_forall fun _ _ _ => by split <;> simp) (-θ - T - 1)
  obtain ⟨e, rfl⟩ : ∃ e' : _ → τ → K, e = fun w => Adic.asMatrix (e' w) := ⟨fun w i => e w i () (), rfl⟩
  replace close (w v : InfinitePlace K) : ∀ᶠ i in τ.𝒰, v (e w i - if w = v then 1 else 0) ≤ exp ((-θ - T - 1) * τ.N i) := (close w v).mono fun _ h => h () ()
  have far {w v : InfinitePlace K} (n : w ≠ v) : ∀ᶠ i in τ.𝒰, v (e w i) ≤ exp ((-θ - T - 1) * τ.N i) := by simpa [n] using close w v
  have one (w v : InfinitePlace K) (ε) (pε : 0 < ε) : ∀ᶠ i in τ.𝒰, v (e w i) ≤ exp (ε * τ.N i) := by
    filter_upwards [close w v, (Scale.Poly.const (σ := τ) 2).le_exp pε] with i h l
    refine le_trans ?_ l
    rw [← sub_add_cancel (e w i) (if w = v then 1 else 0), Nat.cast_two, ← one_add_one_eq_two]
    exact (v.1.add_le ..).trans (add_le_add (h.trans (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by simp)))) (by split <;> simp))
  let 𝓦 := W.wide j
  let z (i : τ) : K := 3⁻¹ ^ (k * τ.N i)
  have hz := admissible_third (τ := τ) (K := K) k
  have m₁ (a) := eventually_mor 𝓦 R (x := 0) (hz.smul (hA a)) fun w => Small.lim (.smul (y := k) (.of_forall (third_le w k))
    ((h a).mono fun _ h _ _ => house_le_iff.1 (h ..).2 w) (by simp))
  have m₂ (w) := eventually_mor 𝓦 (.unit τ) (x := 0) (he w) fun v ε l => (one w v ε (by simpa using l)).mono fun _ h _ _ => h
  have all := Adic.Admissible.sum (s := univ) fun w _ => he w
  have m₃ := eventually_mor 𝓦 (.unit τ) (x := θ) (all.sub .one) fun v => Small.lim <| by
    filter_upwards [eventually_all.2 (close · v), (Scale.Poly.const (σ := τ) (card (InfinitePlace K))).le_exp one_pos] with i h l u u'
    calc _ = v.1 (∑ w, (e w i - if w = v then 1 else 0)) := congrArg v (by simp [Matrix.sum_apply])
      _ ≤ card (InfinitePlace K) • _ := (v.1.sum_le ..).trans (sum_le_card_nsmul _ _ _ fun w _ => h w)
      _ ≤ _ := by grw [nsmul_eq_mul, l, ← Real.exp_add, ← add_mul, show 1 + (-θ - T - 1) ≤ -θ by linarith]
  have m₄ (w w') (n : w ≠ w') := eventually_mor 𝓦 (.unit τ) (x := θ) ((he w').smul (he w)) fun v => Small.lim <| by
    obtain rfl | d := eq_or_ne w v
    exacts [.smul (far n.symm) ((one w w 1 one_pos).mono fun _ h _ _ => h) (by linarith), .smul (one w' v 1 one_pos) ((far d).mono fun _ h _ _ => h) (by linarith)]
  have m₅ (w a) := eventually_mor 𝓦 R (x := θ) ((he w).smul (hz.smul ((hA a).sub (hB w a)))) fun v => Small.lim <| by
    have := k.cast_nonneg (α := ℝ)
    obtain rfl | d := eq_or_ne w v
    · exact .smul (one w w 1 one_pos) (.smul (.of_forall (third_le w k)) (small w a) le_rfl) (by linarith)
    · exact .smul (far d) (.smul (.of_forall (third_le v k)) (big w a v) le_rfl) (by linarith)
  obtain ⟨D, pD, m₁, m₂, m₃, m₄, m₅⟩ := ((eventually_ge_atTop 0).and <| (eventually_all.2 m₁).and <| (eventually_all.2 m₂).and <| m₃.and <|
    (eventually_all.2 fun w => eventually_all.2 fun v => eventually_all.2 (m₄ w v)).and (eventually_all.2 fun w => eventually_all.2 (m₅ w))).exists
  simp only [mul_zero, zero_smul, sub_zero, act_smul 𝓦 R (hA _) hz] at m₁ m₂
  have sum (t : Finset (InfinitePlace K)) : 𝓦.act ((Chart.unit τ).kernel fun i => ∑ w ∈ t, Adic.asMatrix (e w) i) = ∑ w ∈ t, scalar 𝓦 (e w) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons w t _ ih => simp only [sum_cons, ← ih]; exact 𝓦.act_add _ (he w) (.sum fun w _ => he w)
  rw [𝓦.act_sub _ all .one, sum, 𝓦.act_unit] at m₃
  let F := Lin.Map.tuple fun a => 𝓦.act (R.kernel (A' a))
  have pV : PosDiv ((finrank ℚ K * θ) • 𝓦.div none) := .smul ⟨𝓦.div_nonneg _, 𝓦.divisorDegree_div _ ▸ 𝓦.unit_pos⟩ (mul_pos (mod_cast finrank_pos) p)
  have main : Solves (F.comp (scalar 𝓦 z)) _ (.pi fun a => perm g (Y a)) s := solves_of_idempotents (e := fun w => scalar 𝓦 (e w)) pV (poles_inf 𝓦 pD (by positivity))
    (Lin.Map.Mor.congr (.tuple (E := fun _ => poles 𝓦 D) m₁) fun _ => rfl) m₂ (fun w => by simpa using! 𝓦.on_act (.unit τ) (he w)) m₃
    (fun w v n => by simpa only [act_smul 𝓦 _ (he w) (he v)] using! m₄ w v n) fun w =>
    ⟨(scalar 𝓦 z).preimage _, _, (many w).trans (le_rk_preimage ..), .tuple (m₅ w), fun x m => by
      simp only [Lin.Map.mem_preimage, Lin.Sub.mem_pi] at m ⊢
      intro a
      have := mem_scalar 𝓦 (he w) (X := (𝓦.act (R.kernel (B' w a)) * scalar 𝓦 z).preimage (perm g (Y a))) (Lin.Map.mem_preimage.2 (m a))
      simp only [act_smul 𝓦 R (hz.smul ((hA _).sub (hB w _))) (he w), act_smul 𝓦 R ((hA _).sub (hB w _)) hz, 𝓦.act_sub R (hA _) (hB w _)]
      simpa [F, z] using this⟩
  have three : HeightLe (Adic.asMatrix fun i : τ => (3 : K) ^ (k * τ.N i)) (2 * k) := .of_forall fun i _ _ => ⟨(isIntegral_natCast 3).pow _, house_le_iff.2 fun w => by
    change w (3 ^ _) ≤ _
    rw [map_pow, show w 3 = 3 from w.map_natCast 3, show 2 * k * (τ.N i : ℝ) = (k * τ.N i : ℕ) * 2 by push_cast; ring, Real.exp_nat_mul]
    gcongr; linarith [Real.add_one_le_exp 2]⟩
  have inv {c c' : τ → K} (h : Adic.Admissible (Adic.asMatrix c)) (h' : Adic.Admissible (Adic.asMatrix c')) (e : ∀ i, c' i * c i = 1) (x) : scalar 𝓦 c (scalar 𝓦 c' x) = x :=
    congr($((act_smul 𝓦 (.unit τ) h h').symm.trans (Eq.trans (by congr 2; ext; simp [e]) 𝓦.act_unit)) x)
  have i₁ := inv hz three.admissible (by simp); have i₂ := inv three.admissible hz (by simp)
  have symm : (scalar 𝓦 z).graph = (scalar 𝓦 fun i => 3 ^ (k * τ.N i)).graph.relSymm := by
    rw [← Lin.Map.graph_inv _ (Function.bijective_iff_has_inverse.2 ⟨_, i₁, i₂⟩)]
    congr 1; ext1 x; conv_rhs => rw [← i₂ x, Lin.Map.inv_apply_apply]
  have mF : F.Mor 0 fun _ => (finrank ℚ K * k : ℝ) • 𝓦.div none := .tuple fun a => (h a).mor W j R
  have mz : (scalar 𝓦 fun i => 3 ^ (k * τ.N i)).Mor 0 _ := three.mor W j (.unit τ)
  have bz : Bdl (scalar 𝓦 z).graph := symm ▸ Bdl.relSymm mz.bundle_graph₃
  have nZ : Neutral (Lin.Sub.pi fun a => perm g (Y a)) := GaussianFoundations.Class.pi _ fun a => by simpa using n a
  have l := (main.le (Class.HasMap.comp (P := Bdl) mF.bundle_graph₃ bz) nZ).trans ((congrArg ht (Lin.Map.graph_comp (scalar 𝓦 z) F)).trans_le (ht_relComp_le mF.bundle_graph₃ bz))
  grw [symm, relSymm, ht_comap_le _ mz.bundle_graph₃, ht_le_of_mor W j (by simp) mF, ht_le_of_mor W j (by simp) mz, Lin.Map.preimage_comp, ← le_div_iff₀ pV.pos, degree_smul_infinite_divisor] at l
  have back := le_rk_preimage (scalar 𝓦 fun i => 3 ^ (k * τ.N i)) ((scalar 𝓦 z).preimage (F.preimage (.pi fun a => perm g (Y a))))
  rw [← Lin.Map.preimage_comp _ (scalar 𝓦 z), show (scalar 𝓦 z).comp _ = 1 from Lin.Map.ext i₁, Lin.Map.preimage_one] at back
  linear_combination l + back

end SteinbergForms.Theta.Many
