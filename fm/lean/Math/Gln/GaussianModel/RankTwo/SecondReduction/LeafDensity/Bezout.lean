import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.RelationProportions

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology Finset MeasureTheory
open ValuedField hiding move
open Component.JetRanks (Mesh plane mesh)
open Grid (LocalRingAtPrime)
open scoped Classical

section
variable {K : Lin} [Ranked K] {α ι κ : Type} [Finite ι] [Finite κ]

theorem excess_preimage_le_excess (f : K.Map ι κ) (X Y) : exc (f.preimage X) (f.preimage Y) ≤ exc X Y :=
  (excess_map_le₃ ..).trans ((excess_inf_inf ..).trans (by simpa using excess_comap_le₄ (.snd : Mat (ι ⊕ κ) κ) X Y))

theorem excess_inf_inf_le_sum (s : Finset α) (X Y : α → K.Sub ι) : exc (s.inf X) (s.inf Y) ≤ ∑ a ∈ s, exc (X a) (Y a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h => grw [inf_cons, inf_cons, sum_cons, excess_inf_inf, h]

theorem excess_inf_le_sum₅ (s : Finset α) (X) (Y : α → K.Sub ι) : exc X (s.inf Y) ≤ ∑ a ∈ s, exc X (Y a) :=
  le_trans (by gcongr; simp) (excess_inf_inf_le_sum s (fun _ => X) Y)

end

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {Λ : Levels W} {σ η : ℝ}

theorem sampled_cons {j} (z) (t : Fin j → F.I → ℕ) : sampled (Fin.cons z t) = insert (.ofNat z) (sampled t) := by ext; simp [Fin.exists_fin_succ, eq_comm]

theorem card_sampled_le {j} (t : Fin j → F.I → ℕ) : #(sampled t) ≤ j := card_image_le.trans (by simp)

theorem pow_sampled (j) (Φ : Finset (Slope F) → ℝ) :
    (F.slope.pow (j + 1) fun t => Φ (sampled t)) = F.slope.pow j fun t => F.slope fun y => Φ (insert (.ofNat y) (sampled t)) := by
  induction j generalizing Φ with
  | zero => simp only [Weight.pow_succ_apply, Weight.pow_zero_apply, sampled_cons]
  | succ j h =>
    rw [Weight.pow_succ_apply, Weight.pow_succ_apply _ j]
    exact Weight.congr _ fun z => by simpa only [sampled_cons, insert_comm (Slope.ofNat z)] using h fun t => Φ (insert (.ofNat z) t)

variable [Countable F.I] (P : F.Polys) (d : Disjoint P.low.sites Λ.sites) (π : ∀ i, LocalRingAtPrime (F.p i)) (A : F.Pt → F.K.Sub Unit) (m : ℕ)

def RandomBezout (σ k : ℝ) : Prop := ∀ v ≥ (0 : ℝ), ∀ r : ℕ, ∃ i₀ : ℕ, ∀ D ≥ i₀, ∀ᶠ q : ℕ in atTop, ∀ (M) [NeZero M], i₀ ≤ M → ∀ᶠ u : ℕ in atTop,
  ∀ (κ : Type) [Finite κ] (i : ℝ) (n), n ≤ r * u → 2 * D ≤ Nat.card κ → i₀ ≤ i → i ≤ Nat.card κ → (F.lattice fun l => F.slope.pow n fun y => F.slope.pow (D * q) fun x =>
    letI G := mesh M P d (M * u) (q : ℝ)⁻¹ π A l y x
    (M * G.rank (Fin m) (G.window κ (Fin m) i) (v / M) univ - σ * m * v)⁺) ≤ σ * m * k

variable (M : ℕ) [NeZero M] (n D q : ℕ) (i : ℝ)

def rankOn (w : ℝ) (b : G) (t : Finset (Slope F)) (x : Fin (D * q) → F.I → ℕ) : ℝ := exc (rectangle P d m M w) (t.inf (windowCond P d π A m M n D q i b x))

@[fun_prop] theorem bdd_rankOn {Ω : Type*} (w) (b : Ω → _) (t : Ω → _) (x : Ω → _) : Bdd fun z => rankOn P d π A m M n D q i w (b z) (t z) (x z) := bdd_excess_ranked ..

theorem share_eq (w b t y x) : share P d π A m M n D q i w b t y x = rankOn P d π A m M n D q i w b (insert y t) x - rankOn P d π A m M n D q i w b t x := by
  simp only [share, rankOn, inf_insert, excess_eq_rank_sub_rank_inf₂]; ac_nf; ring

variable {A}

theorem IsKernel.eventually_rankOn (k : IsKernel A) (b j) (e : 0 < η) :
    ∀ᶠ c in 𝓝 b, ∀ w t x, #t ≤ j → |rankOn P d π A m M n D q i w c t x - rankOn P d π A m M n D q i w b t x| ≤ η := by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (j * (D * q * (2 * D)))
  filter_upwards [k.eventually_near b p] with c h w t x card
  have {b c : G} (h : ∀ y x, dist (A (cross c y x)) (A (cross b y x)) ≤ δ) : rankOn P d π A m M n D q i w b t x - rankOn P d π A m M n D q i w c t x ≤ η := by
    have one (y : Slope F) : exc (windowCond P d π A m M n D q i c x y) (windowCond P d π A m M n D q i b x y) ≤ ∑ _ : Fin (D * q), 2 * D * δ := by
      refine (excess_preimage_le_excess ..).trans ((excess_preimage_le_excess ..).trans ((excess_sup_sup ..).trans ?_))
      rw [excess_self₃, add_zero]
      refine (ValuedField.red.excess_spec_le ..).trans ((excess_inf_inf_le_sum ..).trans (sum_le_sum fun k _ => (excess_preimage_le_excess ..).trans ?_))
      grw [excess_le_dist₂, dist_pow]; exact mul_le_mul (by simp) (h ..) dist_nonneg (by positivity)
    refine sub_le_iff_le_add'.2 ((excess_triangle₄ ..).trans (add_le_add_right ?_ _))
    grw [excess_inf_inf_le_sum, sum_le_sum fun y _ => one y, ← l, ← card]; simp [mul_assoc]
  exact abs_sub_le_iff.2 ⟨this fun y x => (dist_comm ..).trans_le (h y x), this h⟩

theorem IsKernel.eventually_share (k : IsKernel A) (b j) (e : 0 < η) : ∀ᶠ c in 𝓝 b, ∀ w (t : Fin j → _) y x,
    |share P d π A m M n D q i w c (sampled t) y x - share P d π A m M n D q i w b (sampled t) y x| ≤ η :=
  (k.eventually_rankOn P d π m M n D q i b (j + 1) (half_pos e)).mono fun c h w t y x => by
    have l := card_sampled_le t
    have := h w (sampled t) x (by omega); have := h w (insert y (sampled t)) x (by grw [card_insert_le, l])
    simp only [share_eq]; grind only [abs, max_def]

theorem continuous_of_near {f : G → ℝ} (h : ∀ b, ∀ η > 0, ∀ᶠ c in 𝓝 b, |f c - f b| ≤ η) : Continuous f :=
  Metric.continuous_iff'.2 fun b _ e => (h b _ (half_pos e)).mono fun _ l => l.trans_lt (half_lt_self e)

theorem IsKernel.rank_mesh (k : IsKernel A) {l b j} {y : Fin j → _} {x} (t : Tendsto (fun i => basis (l i)) F.𝒰 (𝓝 b)) (h : Spread (sampled y) x) (w) :
    letI G := mesh M P d n (q : ℝ)⁻¹ π A l y x
    G.rank (Fin m) (G.window (Fin (2 * D)) (Fin m) i) w univ = rankOn P d π A m M n D q i w b (sampled y) x := by
  have : mesh M P d n (q : ℝ)⁻¹ π A l y x = meshOf P d π A M n _ b (fun r => .ofNat (y r)) fun k => .ofNat (x k) := by
    simp [mesh, meshOf, Slope.num, fun p (n : ℕ) => map_natCast (LocalRingAtPrime.toQbar p) n ▸ Function.leftInverse_invFun (Rows.toQbar_injective p) n, fun r c => k.point_eq_cross t (h.apart c (.ofNat (y r)) (by simp))]
  rw [this, rankOn, sampled, inf_image]; rfl

variable {P d π m}

theorem rankAt_le {J : G → F.K.Res.Sub (Fin m)} (off : ∀ z, On (P.low.sites ∪ Λ.sites)ᶜ (A z)) (o : ∀ g, On Λ.sitesᶜ (J g)) (v T b t x) :
    rankAt P d π J M n v T ≤ M * (rankOn P d π A m M n D q i (v / M) b t x + ∑ g ∈ T, (share P d π A m M n D q i (v / M) b t (.ofRat (rowOf g)) x +
      exc ((meshOf P d π A M n (q : ℝ)⁻¹ b id fun k => .ofNat (x k)).window (Fin (2 * D)) (Fin m) i (.ofRat (rowOf g))) (J g) / n)) := by
  refine mul_le_mul_of_nonneg_left ((excess_triangle₄ _ (rectangle P d m M (v / M) ⊓ t.inf (windowCond P d π A m M n D q i b x)) _).trans
    (add_le_add (by simp [rankOn, rectangle, excess_eq_rank_sub_rank_inf₂]) ((excess_inf_le_sum₅ ..).trans (sum_le_sum fun g _ => ?_)))) M.cast_nonneg
  refine (excess_triangle₄ _ (windowCond P d π A m M n D q i b x (.ofRat (rowOf g))) _).trans (add_le_add le_rfl ?_)
  exact (meshOf P d π A M n (q : ℝ)⁻¹ b id fun k => .ofNat (x k)).excess_preimage_le_div (.ofRat (rowOf g)) (window_off P d M n off ..) (o g)

theorem lineBezout {J : G → F.K.Res.Sub (Fin m)} {a a' : ℝ} (prime : ∀ᶠ i in F.𝒰, Associated (π i) (F.p i : ℕ)) (off : ∀ z, On (P.low.sites ∪ Λ.sites)ᶜ (A z))
    (k : IsKernel A) (hσ : σ ∈ Set.Ioc 0 1) (rank : (F.w fun z => |1 - rk (A z) - σ|) = 0) (mixed : MixedOn Λ A σ) (windows : HasWindows P d π A J)
    (random : RandomBezout P d π A m σ a) (hm : 0 < m) (lt : a < a') : LineBezout P d π J σ a' := by
  refine ((eventually_ge_atTop 0).mono fun v hv δ hδ => ?_).frequently
  have pm : (1 : ℝ) ≤ m := mod_cast hm
  have pσ := hσ.1
  obtain ⟨η, rfl⟩ : ∃ η, δ = 9 * η := ⟨δ / 9, by ring⟩
  have hη : 0 < η := by linarith
  obtain ⟨r, hr, lr⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (m * (v + 1))).eventually_lt_const hη)).exists
  obtain ⟨i₀, random⟩ := random v hv r
  obtain ⟨s, near⟩ := windows.near η hη
  obtain ⟨i, i₁, i₂⟩ := exists_ge_ge (i₀ : ℝ) s
  have cast (c : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨D, hD, D₁, D₂, D₃⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop i₀).and ((cast (i + s)).and (cast (i + m))))).exists
  have pD : (0 : ℝ) < D := by positivity
  obtain ⟨q, hq, random, e₁, s₁, near⟩ := ((eventually_gt_atTop 0).and ((random D D₁).and
    ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually (near D)))).exists
  filter_upwards [mixed.carry P d (m := m) prime off hD hq (i₀.cast_nonneg.trans i₁) (by linarith) k ⟨pσ.le, hσ.2⟩ rank hv hη, eventually_ge_atTop i₀] with M carry hM _
  have two : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  refine (two.comp (tendsto_id.const_mul_atTop' (NeZero.pos M))).frequently (Eventually.frequently ?_)
  filter_upwards [carry, two.eventually (random M hM), eventually_gt_atTop 0] with u ⟨e₂, s₂, carry⟩ random hu
  rw [mul_left_comm M] at random
  simp only [Function.comp, id] at near ⊢
  generalize hn : 2 * (M * u) = n at *
  have pM := NeZero.pos M
  have pn : 0 < n := hn ▸ by positivity
  have := NeZero.of_pos pn
  let w := v / M + (n : ℝ)⁻¹
  let f (j b) := F.slope.pow j fun t => F.slope.pow _ (rankOn P d π A m M n D q i w b (sampled t))
  let β (j w b y) := F.slope.pow j fun t => F.slope.pow _ (share P d π A m M n D q i w b (sampled t) y)
  have step (j b) : f (j + 1) b - f j b = F.slope.pow j fun t => F.slope fun y => F.slope.pow _ (share P d π A m M n D q i w b (sampled t) (.ofNat y)) := by
    simp [f, pow_sampled j fun t => F.slope.pow _ (rankOn P d π A m M n D q i w b t), funext (share_eq P d π A m M n D q i w b _ _)]
  have bf (j b) : f j b ∈ Set.Icc 0 (m * w) := Weight.mem_Icc _ fun _ => Weight.mem_Icc _ fun _ => ⟨exc_nonneg .., (excess_le_rk₂ ..).trans <| by
    simp only [rectangle, rk_pow, Spec.rk_eq, Nat.card_fin, Component.JetRanks.plane_polys M P d (show 0 ≤ w by positivity)]
    gcongr; exact rk_polys_le _ _ _ (by positivity)⟩
  have cf (j) : Continuous (f j) := continuous_of_near fun b η e => (k.eventually_rankOn P d π m M n D q i b j e).mono fun c h =>
    Weight.abs_sub_le_const _ fun t => Weight.abs_sub_le_const _ fun x => h _ _ _ (card_sampled_le t)
  have df (j) : Bdd (f j) := .of_le (g := fun _ => m * w) (fun b => (bf j b).1) fun b => (bf j b).2
  have int (j) : Integrable fun l => f j (basis l) := .of_bound (by fun_prop) _ (.of_forall fun _ => (df j).choose_spec _)
  obtain ⟨j, hj, least⟩ : ∃ j ∈ range (r * (2 * u)), ∫ l, f (j + 1) (basis l) - f j (basis l) < η / n := exists_lt_of_sum_lt <| by
    simp only [integral_sub (int _) (int _), sum_range_sub fun j => ∫ l, f j (basis l)]
    grw [← integral_nonneg (f := fun l => f 0 (basis l)) fun _ => (bf ..).1, integral_mono (int _) (integrable_const _) fun _ => (bf ..).2]
    have : (1 : ℝ) ≤ u := mod_cast hu
    simp [w, ← hn]; field_simp at lr ⊢; nlinarith
  have s₃ := (small_of_integral (Ψ := fun b => f (j + 1) b - f j b) (by fun_prop) (by fun_prop)
    (fun b => step j b ▸ Weight.nonneg _ fun _ => Weight.nonneg _ fun _ => Weight.nonneg _ fun _ => exc_nonneg ..) least).const_mul (c := 2 * n) (by positivity)
  have bβ (b y) : β j (v / M) b y ∈ Set.Icc 0 (m : ℝ) :=
    Weight.mem_Icc _ fun _ => Weight.mem_Icc _ fun _ => ⟨exc_nonneg .., (excess_le_rk₂ ..).trans ((rk_mono le_top).trans (by simp))⟩
  have mβ : Measurable fun g : G => n * β j (v / M) (basis g) (.ofRat (rowOf g)) :=
    Congruence.Rows.measurable_cases (fun a (g : G) => n * β j (v / M) (basis g) (.ofRat a)) Congruence.Rows.measurable_slope fun a => by
      have : Continuous (β j (v / M) · (.ofRat a)) := continuous_of_near fun b η e => (k.eventually_share P d π m M n D q i b j e).mono fun c h =>
        Weight.abs_sub_le_const _ fun t => Weight.abs_sub_le_const _ fun x => h ..
      exact (this.measurable.comp (f := fun g : G => basis g) (by fun_prop)).const_mul _
  have s₄ : Small (7 * η) fun g : G => n * β j (v / M) (basis g) (.ofRat (rowOf g)) := .of_eventually <| by
    filter_upwards [((s₃.add s₂).const_mul zero_le_two).small_of_sum_le (M * u) (n * m) (δ' := 7 * η) (by field_simp; norm_num)] with R h
    refine (h _ mβ (fun g => by grw [(bβ ..).2]) (fun l T uT cT inj => ?_) (by positivity)).of_le (fun _ => mul_nonneg (by simp) (bβ ..).1) (fun _ => le_posPart _) mβ
    have := (F.slope.pow j).mono_ae ((ae_spread _ j).mono (carry l T uT cT inj))
    simp only [Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.map_add, Weight.map_sum, Weight.const_mul] at this
    rw [← step] at this
    rw [sum_congr rfl fun g i => by rw [(uT g i).1], sum_congr (f := fun g : G => 2 * (2 * n * (f (j + 1) (basis g) - f j (basis g)) + e₂ g)) rfl fun g i => by rw [(uT g i).1], ← mul_sum]
    refine (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans_eq ?_
    simp [← mul_sum, sum_add_distrib, cT, ← hn]; field_simp; ring
  let Ψ (b) := F.slope.pow j fun t => F.slope.pow _ fun x => (M * rankOn P d π A m M n D q i (v / M) b (sampled t) x - σ * m * v)⁺
  have cΨ : Continuous Ψ := continuous_of_near fun b η e => (k.eventually_rankOn P d π m M n D q i b j (η := η / M) (by positivity)).mono fun c h =>
    Weight.abs_sub_le_const _ fun t => Weight.abs_sub_le_const _ fun x => (abs_max_sub_max_le_abs ..).trans <| by
      rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, Nat.abs_cast, ← le_div_iff₀' (by positivity)]; exact h _ _ _ (card_sampled_le t)
  have bΨ : Bdd Ψ := by unfold Ψ; fun_prop
  have mean := random (Fin (2 * D)) i j (mem_range.1 hj).le (by simp) i₁ (by simp; linarith)
  rw [lattice_eq_integral cΨ (by fun_prop) bΨ fun l b t => Weight.congr _ fun y =>
    Weight.congr_ae _ ((ae_spread (sampled y) _).mono fun x h => by rw [k.rank_mesh P d π m M n D q i t h])] at mean
  have s₅ := (small_of_integral (δ := σ * m * a') cΨ bΨ (fun _ => Weight.nonneg _ fun _ => Weight.nonneg _ fun _ => posPart_nonneg _)
    (mean.trans_lt (by gcongr))).const_mul (c := (σ * m)⁻¹) (by positivity)
  have s₆ := s₄.add (s₁.add ((small_special (δ := η / m) (by positivity)).const_mul m.cast_nonneg))
  refine ⟨fun l => (σ * m)⁻¹ * Ψ (basis l), _, s₅.mono (by field_simp; rfl), s₆.mono (by field_simp; norm_num), fun l T hT => ?_⟩
  let win (g : G) (x : Fin (D * q) → _) := exc ((meshOf P d π A M n (q : ℝ)⁻¹ (basis l) id fun k => .ofNat (x k)).window (Fin (2 * D)) (Fin m) i (.ofRat (rowOf g))) (J g)
  have bw (g) : Bdd (win g) := bdd_excess_ranked ..
  have lw (g) (h : g ∈ T) : F.slope.pow _ (win g) ≤ e₁ g + m * if ¬Usual g then 1 else 0 := by
    by_cases u : Usual g
    · simpa [u, hT g h] using! near M n (D * q) (Fin (2 * D)) i i₂ (by simpa [hq.ne']) (by simp [hq.ne']) (by simp; linarith) g u
    · exact le_add_of_nonneg_of_le (s₁.nonneg g) (Weight.le_const _ fun _ => (excess_le_rk₂ ..).trans ((rk_mono le_top).trans (by simp [u])))
  have := (F.slope.pow j).const_le fun t => (F.slope.pow (D * q)).const_le (f := fun x => σ * m * v + (M * rankOn P d π A m M n D q i (v / M) (basis l) (sampled t) x - σ * m * v)⁺ +
    M * ∑ g ∈ T, (share P d π A m M n D q i (v / M) (basis l) (sampled t) (.ofRat (rowOf g)) x + win g x / n)) fun x => by
      grw [← le_posPart, add_sub_cancel, ← mul_add]; exact rankAt_le M n D q i off windows.off ..
  simp only [Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.map_add, Weight.map_sum, Weight.const_mul, Weight.div_const] at this
  rw [mul_add]
  refine this.trans (add_le_add (le_of_eq (by simp only [Ψ]; generalize F.slope.pow j _ = X; field_simp)) (le_trans ?_
    (le_mul_of_one_le_left (mul_nonneg (by positivity) (sum_nonneg fun g _ => s₆.nonneg g)) pm)))
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun g h => ?_
  grw [lw g h, hT g h]
  simp only [β]; generalize F.slope.pow j _ = X; field_simp; rfl

end RankTwoForms.Integers.Dense
