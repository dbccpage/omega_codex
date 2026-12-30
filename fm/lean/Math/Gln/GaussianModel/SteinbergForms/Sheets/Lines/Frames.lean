import Gln.GaussianModel.SteinbergForms.Sheets.Lines.GroundFieldPoint
import Gln.GaussianModel.SteinbergForms.Sheets.Lines.StepsGenerate
import Gln.GaussianModel.SteinbergForms.Sheets.Lines.GenericSteps

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations Maass Maass.Legs Maass.Legs.Exact RankTwoForms Filter Topology SteinbergRankThree
open GaussianFoundations.Motives (Qbar)
open SteinbergRankThree.Line.Stretch (marked)
open Fintype (card)

variable {τ : Scale} {L : Lin} [World L] {Λ : Type} [Fintype Λ] {ε δ s D H : ℝ} {T : Set Site}

theorem exists_height (C c : ℕ) : ∃ H, ∀ {τ L} [World L] (W : AllFields τ L) {w : τ → ℕ} (B : Chart fun i => Fin (w i)) (n : τ → ℕ), (∀ i, w i ≤ C * τ.N i) →
    Bdl (op (rational W) B fun i => cutMat ℚ _ (n i) c).graph ∧ ht (op (rational W) B fun i => cutMat ℚ _ (n i) c).graph ≤ H := by
  let I := Σ N : ℕ, Fin (C * N + 1) × Fin (C * N + 1) × ℕ
  have short (f : ∀ x : I, Fin (C * x.1 + 1)) : Blocks.Jet.Short (fun x : I => x.1) (f ·) := ⟨C, fun x => (f x).is_le.trans (by gcongr; simp [Blocks.size_eq])⟩
  have tame := Blocks.Jet.TamePoly.pow (K := ℚ) .X (short (·.2.1))
  obtain ⟨D, h⟩ := (tame_sub tame (.mul (.pow (.X - .C c) (short (·.2.2.1))) (tame_div (k := (·.2.2.1)) tame c))).coeff (k := (·.2.2.2))
  refine ⟨((2 : ℝ) • (D ⊔ 0)).sum fun _ c => c, fun {τ _} _ W w B n l => ?_⟩
  have k (i v) (a b) : Spot.abs v (cutMat ℚ (w i) (n i) c a b) ≤ Real.exp (((2 : ℝ) • (D ⊔ 0)) v * τ.N i) := by
    refine le_trans (le_of_eq ?_) ((h v ⟨τ.N i, ⟨b, by grind⟩, ⟨min (n i) (w i), by grind⟩, a⟩).trans (Real.exp_le_exp.2 ?_))
    · simp only [← Polynomial.modByMonic_eq_sub_mul_div, cutMat, Matrix.of_apply]
      obtain l | l := le_total (n i) (w i)
      · rw [min_eq_left l]
      have e {m} (l : w i ≤ m) := (Polynomial.modByMonic_eq_self_iff (p := .X ^ b.1) ((Polynomial.monic_X_sub_C (c : ℚ)).pow m)).2
        (Polynomial.degree_lt_degree (by simpa [-map_natCast] using b.2.trans_le l))
      rw [min_eq_right l, e l, e le_rfl]
    · have : (1 : ℝ) ≤ τ.N i := mod_cast τ.N_pos i
      simp only [Blocks.size_eq, Finsupp.smul_apply, Finsupp.sup_apply, smul_eq_mul, Finsupp.zero_apply, Nat.cast_add_one]
      nlinarith [le_max_left (D v) 0, le_max_right (D v) 0]
  refine ⟨Wide.bdl_graph _ B ⟨_, .of_forall k⟩, ((W.wide _).ht_graph_le B ⟨_, .of_forall k⟩ (D := (2 : ℝ) • (D ⊔ 0))
    (fun v c l => .of_forall fun i a b => by grw [k, l.lt]) (smul_nonneg zero_le_two le_sup_right)).trans (by simp [W.unit_wide])⟩

theorem ht_relation {l : Λ → L.Map Unit Unit} {M} {H : Λ → ℝ} (h : ∀ a, Bdl (l a).graph ∧ ht (l a).graph ≤ H a) (n : ∀ a, Neutral (M a)) :
    Bdl (relation l M) ∧ ht (relation l M) ≤ ∑ a, H a :=
  have b (a) := Bdl.sup (h a).1 (Neutral.map (f := .inr) (n a)).1
  ⟨Bdl.inter fun a => Bdl.comap (b a), (ht_inter_le fun a => Bdl.comap (b a)).trans (Finset.sum_le_sum fun a _ =>
    (ht_comap_le _ (b a)).trans ((ht_sup_neutral (h a).1 (Neutral.map (n a))).trans (h a).2))⟩

theorem exists_polys (𝓜 : Matrices τ ℚ Adic.Admissible L) {β : ℝ} {w : ℕ} (p : 0 < β) (q : 0 < w) (c : T.Countable) :
    ∃ (B : Chart fun i : τ => Fin (w * block β i)) (P : Polys 𝓜), Disjoint T B.sites ∧ op 𝓜 B (fun _ => 1) = 1 ∧ P.sites = B.sites ∧ P.whole = ⊤ ∧ P.width = w * β ∧
      ∀ s c : ℕ, (op 𝓜 B fun i => cutMat ℚ _ (s * block β i) c) = P.cut c (s * β) ∧ Adic.Admissible fun i : τ => cutMat ℚ (w * block β i) (s * block β i) c := by
  have len : IsLen (τ := τ) (block β) β := by simpa using (IsLen.floor (τ := τ) p.le).add (.const 1)
  obtain ⟨B, d, one⟩ := exists_chart 𝓜 (ι := fun i => Fin (w * block β i)) (by simpa using (Scale.Poly.const w).mul (poly_block β))
    (.of_forall fun _ => ⟨0, by positivity⟩) c
  let P := Polys.ofChart B (fun _ => .refl _) (len.mul w) (by positivity) one
  refine ⟨B, P, d, one, rfl, Polys.whole_ofChart .., rfl, fun s c => ?_⟩
  have m := P.admissible_mat (IsModulus.pow (c : ℚ) (len.mul s)).op
  have k : ∀ᶠ i in τ.𝒰, P.mat (fun i p => p.modByMonic ((.X - .C (c : ℚ)) ^ (s * block β i))) i = cutMat ℚ _ (s * block β i) c :=
    (P.coord_monomial (fun _ => .refl _) fun _ _ => rfl).mono fun _ h => Matrix.ext fun _ _ => h ..
  exact ⟨(op_congr 𝓜 B k m).symm.trans (P.rem_pow _ (len.mul s)), m.congr k⟩

theorem dist_jets {𝓜 : Matrices τ ℚ Adic.Admissible L} (P : Polys 𝓜) {X : Marked ℚ L} {a} {η x y : ℝ} (o : ∀ b, On P.sitesᶜ (X b)) (top : X a = ⊤) (p : 0 ≤ η)
    (l : η ≤ P.width) (lo : x + (X.support.card + 1) * η < P.width) (hi : P.width + X.support.card * η < y) (m : D ∈ Set.Icc x y) :
    dist ((P.cut a η).image (P.sols X s)) ((P.cut a η).image (step 𝓜 X s a D)) ≤ exc (step 𝓜 X s a y) (step 𝓜 X s a x) * (P.unit * η) := by
  have e : (P.cut a η).image (P.sols X s) = P.jets X s a η P.width := by
    rw [Polys.jets, P.low_width, inf_eq_left.2 fun _ h => ((P.mem_sols o).1 h).1]
  have rank (t) : rk (step 𝓜 X s a t ⊓ P.low η) = rk (step 𝓜 X s a t) * (P.unit * η) := by
    rw [← P.rk_low p l]; exact Indep.rk_inf (by sites [on_step (𝓜 := 𝓜) (s := s) (a := a) (D := t) o, P.on_low η])
  rw [e, dist_eq_rk, excess_of_ge₂ (step_mono (m.1.trans m.2)), sub_mul, ← rank, ← rank]
  refine sub_le_sub (rk_mono (sup_le (le_inf (jets_le_step P o top p P.width_pos.le hi) (jets_le_low P)) ?_)) (rk_mono (le_inf (step_le_jets P o top p lo le_rfl) ?_))
  · exact Lin.Map.image_le_iff.2 fun v h => Lin.Map.mem_preimage.2 ⟨P.cut_mem _ _ (on_step o) (step_mono m.2 h), P.cut_mem_low ..⟩
  · exact fun v h => Lin.Map.mem_image.2 ⟨v, step_mono m.1 h.1, P.cut_of_mem a h.2⟩

theorem exists_design (m : ℕ) (p : 0 < ε) (s0 : 0 < s) (D0 : 0 < D) : ∃ η : ℕ, 0 < η ∧ ∀ γ > 0, ∃ S : Design m ε, S.η = η ∧ S.δ = 31 / S.D ∧ S.s * S.β = s ∧
    η ≤ S.D ∧ D ≤ S.D * S.β ∧ S.D * S.β + (m + 1) * (η * S.β) < D + γ := by
  obtain ⟨η, l, η0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (124 * (3 * m + 4) * (m + 4) : ℝ)).eventually_le_const p).and (eventually_gt_atTop 0)).exists
  refine ⟨η, η0, fun γ γ0 => ?_⟩
  obtain ⟨n, k, n0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat s).eventually_lt_const (u := min (D / η) (γ / ((m + 1) * η + 1))) (by positivity)).and (eventually_gt_atTop 0)).exists
  have β0 : 0 < s / n := by positivity
  have e : n * (s / n) = s := by field_simp
  generalize s / n = β at *
  rw [lt_min_iff, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at k
  have a := (div_le_iff₀ β0).1 (Nat.le_ceil (D / β))
  have b := (lt_div_iff₀ β0).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_pos D0 β0).le))
  generalize ⌈D / β⌉₊ = w at a b
  have le : η ≤ w := Nat.cast_le.1 (le_of_mul_le_mul_right (by linarith [k.1]) β0)
  have w0 := η0.trans_le le
  refine ⟨⟨⟨β, w, β0, w0⟩, n, η, w / η + 1, 31 / w, (Nat.lt_mul_div_succ _ η0).le, by rw [← mul_div_assoc]; gcongr; norm_num, le_trans ?_ l⟩, rfl, rfl, e, le, a, by
    dsimp; linarith [k.2]⟩
  grw [show ((w / η + 1 : ℕ) : ℝ) ≤ w / η + w / η from (Nat.cast_add_one _).trans_le (add_le_add Nat.cast_div_le ((one_le_div (by positivity)).2 (mod_cast le)))]
  exact le_of_eq (by field_simp; ring)

def outer {ι : τ → Type} (B : Chart ι) (𝒱) : Chart fun i : τ.outer 𝒱 => ι i.2 := ⟨B.sites, (B.Copy ·.2), (B.emb ·.2), B.inj⟩

variable {O : Origin}

theorem point_op [SteinbergRankThree.Datum] {S : O.Stretch} {𝒱} (𝔊 : GroundField S 𝒱) {ι : S.τ → Type} (B : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) ℤ)
    (h : Adic.Admissible fun i => (a i).map (Int.castRingHom ℚ)) :
    𝔊.point (op (rational S.W) B fun i => (a i).map (Int.castRingHom ℚ)).graph = (ordMap 𝔊.K (outer B 𝒱) fun i => (a i.2).map (Int.castRingHom _)).graph := by
  have e (i) : ((a i).map (Int.castRingHom ℚ)).map (𝔊.deep.num.comp (algebraMap ℚ Qbar)) = (a i).map (Int.castRingHom _) := by ext; simp
  have := 𝔊.deep.hat_act (algebraMap ℚ Qbar) (outer B 𝒱) (fun i => (a i.2).map (Int.castRingHom ℚ)) fun _ => h
  simp only [e] at this
  exact this (.of_le_one fun _ _ _ => IsUltrametricDist.norm_intCast_le_one ..)

theorem IsStep.exists_fits {X : Marked ℚ O.L} {a : ℕ} {Y} (h : IsStep X a s D Y) (top : X a = ⊤) {pt : X.support → ℕ} (hpt : ∀ b, pt b = b.1) (p : 0 < ε) :
    ∃ (d : Design (card X.support) ε) (H : ℝ), ∀ [SteinbergRankThree.Datum] (S : O.Stretch), ∃ t : RankTest S.L, Bdl t.2.2.2 ∧ ht t.2.2.2 ≤ H ∧ ∀ᶠ x in keeping S,
      d.Fits pt a (fun b => x.2.point (marked S.Λ X b)) (fun j => x.2.leg O.codes.Θ.cover (O.codes.Θ.cover.act (Flow.line.real (Real.log ℓ) ^ j) Y))
        (rk (t.2.2.2.map t.2.2.1) ≤ ValuedField.test d.depth t.2.2.1 (x.2.point t.2.2.2) + d.δ) := by
  obtain ⟨η, η0, design⟩ := exists_design (card X.support) p h.s_pos h.D_pos
  obtain ⟨γ, γ0, near⟩ := h.near (31 / η) (by positivity)
  obtain ⟨d, rfl, hδ, rfl, le, lo, hi⟩ := design γ γ0
  replace hi : d.D * d.β + (X.support.card + 1) * (d.η * d.β) < D + γ := by simpa only [Fintype.card_coe] using hi
  have β0 := d.β_pos; have D0 := d.D_pos; have s0 := pos_of_mul_pos_left h.s_pos β0.le
  choose H height using exists_height (d.D * (⌈d.β⌉₊ + 1))
  refine ⟨d, ∑ b, H (pt b) + ∑ b : Option _, H (b.elim a pt), fun S => ?_⟩
  obtain ⟨T, -, cT, oT⟩ := (marked S.Λ X).exists_on (R := .univ) fun b => (exists_on (marked S.Λ X b)).elim fun _ h => On.mono h.2 (Set.subset_univ _)
  choose B P off one sites whole width cut using fun j => exists_polys (rational S.W) β0 (Nat.mul_pos D0 (NeZero.pos (ℓ ^ j))) cT
  let c (j s c) := op (rational S.W) (B j) fun i => cutMat ℚ _ (s * ℓ ^ j * block d.β i) c
  let M (b : X.support) := marked S.Λ X b
  replace height (s b) : Bdl (c 0 s b).graph ∧ ht (c 0 s b).graph ≤ H b := height b S.W _ _ fun i => by
    have : block d.β i ≤ ⌈d.β⌉₊ * S.τ.N i + S.τ.N i := add_le_add (Nat.floor_le_of_le (by rw [Nat.cast_mul ⌈d.β⌉₊]; grw [← Nat.le_ceil])) (S.τ.N_pos i)
    grw [this]; exact le_of_eq (by ring)
  have h₁ := ht_relation (M := M) (fun b => height d.s (pt b)) fun _ => Marked.neutral ..
  have h₂ := ht_relation (l := (Option.elim · (c 0 d.η a) (c 0 d.s <| pt ·))) (M := (Option.elim · ⊥ M)) (H := fun b => H (b.elim a pt))
    (Option.forall.2 ⟨height .., fun _ => height ..⟩) (Option.forall.2 ⟨Neutral.bot, fun _ => Marked.neutral ..⟩)
  obtain ⟨t, bdl, sum, test⟩ := exists_test .fst .fst h₁.1 h₂.1
  refine ⟨t, bdl, sum.trans_le (add_le_add h₁.2 h₂.2), ?_⟩
  let c' (x : Σ 𝒱, GroundField S 𝒱) (j) := d.cut x.2.K (ℓ ^ j) (outer (B j) x.1)
  have kept (j s b) : Kept (c j s b).graph fun x => (c' x j s b).val.graph := .of_forall fun x => by
    have := point_op x.2 (B j) fun i => cutMat ℤ _ (s * ℓ ^ j * block d.β i) b
    simp only [map_cutMat] at this; exact this (cut ..).2
  have sol (j) := Kept.sols (fun b => kept j d.s (pt b)) M
  have image {j V V'} (h : Kept V V') : Kept ((c j d.η a).image V) fun x => (c' x j d.η a).val.image (V' x) := ((h.comap _).inf (kept ..)).map _
  filter_upwards [eventually_countable_forall.2 fun j => Eventually.and (sol j) (.and (image (j := j) (sol j))
      (image (j := j) (.self (S.leg O.codes.Θ.cover (O.codes.Θ.cover.act (Flow.line.real (Real.log ℓ) ^ j) Y))))), Kept.relation (fun b => kept 0 d.s (pt b)) M,
    Kept.relation (l := (Option.elim · (c 0 d.η a) (c 0 d.s <| pt ·))) (l' := fun x b => Bop.val (b.elim (c' x 0 d.η a) (c' x 0 d.s <| pt ·)))
      (Option.forall.2 ⟨kept .., fun _ => kept ..⟩) (Option.elim · ⊥ M)] with x k r₁ r₂
  refine ⟨T, d.s / d.D * count (rational S.W) (marked S.Λ X) 1 (d.D / d.s), cT, fun _ => x.2.point.on (oT _), fun j => ?_⟩
  have q0 : (0 : ℝ) < (ℓ ^ j : ℕ) := mod_cast NeZero.pos _
  have eq := h.eq S (Flow.line.real (Real.log ℓ) ^ j)
  rw [show Flow.line.exp (Flow.line.real (Real.log ℓ) ^ j) = (ℓ ^ j : ℕ) by simp [Flow.exp, Real.exp_nat_mul, Real.exp_log (one_pos.trans Bop.one_lt)]] at eq
  have o (b) : On (P j).sitesᶜ (marked S.Λ X b) := sites j ▸ On.mono (oT b) (off j).subset_compl_right
  have scale (n : ℕ) : (n * ℓ ^ j : ℕ) * d.β = (ℓ ^ j : ℕ) * (n * d.β) := by push_cast; ring
  have same : sols (c j d.s <| pt ·) M = (P j).sols (marked S.Λ X) ((ℓ ^ j : ℕ) * (d.s * d.β)) := Lin.Sub.ext fun v => by
    simp only [sols, (P j).mem_sols o, whole, c, (cut ..).1, hpt, scale, Lin.Sub.mem_inter, Lin.Map.mem_preimage, Lin.Sub.mem_top, true_and]
    exact ⟨fun h b => (em (X b = ⊤)).elim (fun m => by simp [m]) fun _ => h ⟨b, by simpa⟩, fun h b => h b⟩
  have unit := eq_inv_of_mul_eq_one_left (a := (P j).unit) (b := (P j).width) (by simp [← Polys.rk_whole, whole])
  replace width := (width j).trans (scale _)
  refine ⟨x.2.point.on ((congrArg (On T ·) eq).mpr (on_step oT)), outer (B j) x.1, ⟨off j, Lin.Map.graph_injective ?_⟩, ?_, ?_, ?_⟩
  · have := point_op x.2 (B j) fun _ => 1
    simp only [Matrix.map_one _ (map_zero _) (map_one _), one] at this
    rw [← this .one, ← Lin.Map.ofMat_one, ← Lin.Map.ofMat_one, Lin.Map.graph_ofMat, Lin.Map.graph_ofMat]
    exact x.2.neutral.map_relOfMat
  · refine (congrArg rk (k j).1).symm.trans ?_
    have := Line.Scales.out (S.W.wide (algebraMap ℚ Qbar)) (marked S.Λ X) (d.D / d.s) (mul_pos q0 h.s_pos)
    rw [show (ℓ ^ j : ℕ) * (d.s * d.β) * (d.D / d.s) = (P j).width by rw [width]; field_simp] at this
    rw [Spec.rk_eq, same, rk_sols _ o, this, unit, width]; field_simp
  · refine (congrArg₂ dist (k j).2.1 (k j).2.2).ge.trans ((Spec.dist_le ..).trans ?_)
    rw [same, eq, show c j d.η a = _ from (cut ..).1, scale]
    have pos : 0 < d.η * d.β := by positivity
    refine (dist_jets (P j) (x := (ℓ ^ j : ℕ) * (D - γ)) (y := (ℓ ^ j : ℕ) * (D + γ)) o (by simp [top]) (by positivity) (by rw [width]; gcongr) ?_ ?_
      ⟨by gcongr; linarith, by gcongr; linarith⟩).trans ?_
    iterate 2 rw [width, Line.Stretch.support_marked]; nlinarith
    rw [unit, width]; grw [near S _ q0, hδ]; exact le_of_eq (by field_simp)
  rintro ⟨low, rfl⟩
  have loss {Λ : Type} [Fintype Λ] {l : Λ → Bop x.2.K} {M R} (e : x.2.point R = relation (Bop.val <| l ·) M)
      (h : rk (R.map .fst) ≤ ValuedField.test d.depth .fst (x.2.point R) + d.δ) : loss d.depth l M ≤ d.δ := by
    rw [loss, ← e]; linarith [sub_nonneg.1 (x.2.point.testLoss_nonneg .fst R)]
  exact (test _ d.depth_pos low).imp (loss r₁) (loss (r₂.trans (congrArg _ (funext (Option.forall.2 ⟨Lax.map_bot _, fun _ => rfl⟩)))))

end SteinbergForms.Sheets.Lines
