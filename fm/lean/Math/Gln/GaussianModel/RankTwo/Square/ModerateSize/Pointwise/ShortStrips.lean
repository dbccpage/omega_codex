import Gln.GaussianModel.RankTwo.Square.ModerateSize.FarImageRates
import Gln.GaussianModel.RankTwo.Square.FarImages.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Square.Kernels.ShortStripEnergy

noncomputable section
namespace RankTwoForms.Square.Moderate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {F : Q.Factor} {ℓ θ ε H G G' : ℝ}

structure Tiny (F : Q.Factor) (ℓ H G : ℝ) : Prop where
  two_le : 2 ≤ H
  pos : 0 < ℓ
  short : sideOf ℓ ≤ (H ^ 4)⁻¹
  log_le : log (2 / ℓ) ≤ G
  wide : H + 1 ≤ F.width
  width_le : F.width ≤ G

theorem Tiny.mono (s : Tiny F ℓ H G) (l : G ≤ G') : Tiny F ℓ H G' := { s with log_le := s.log_le.trans l, width_le := s.width_le.trans l }

theorem Tiny.inv_le (s : Tiny F ℓ H G) {n : ℕ} (z : n ≠ 0 := by simp) : (H ^ n)⁻¹ ≤ 1 / 2 := by
  rw [one_div]; exact inv_anti₀ two_pos (s.two_le.trans (le_self_pow₀ (by linarith [s.two_le]) z))

theorem Tiny.half (s : Tiny F ℓ H G) : ℓ ≤ 1 / 2 := (le_sideOf ℓ).trans (s.short.trans s.inv_le)

theorem Tiny.mem (s : Tiny F ℓ H G) : ℓ ∈ Ioc 0 1 := ⟨s.pos, by linarith [s.half]⟩

def drop (F : Q.Factor) (ψ : Posn → ℝ) (U : L.Sub ι) : ℝ := ht U - ht (U ⊓ (F.K ψ).pow ι)

variable (Q) [Q.Kernels]

theorem ht_tiny : ∃ c > 0, ∀ {F : Q.Factor} {ℓ H G h : ℝ}, Tiny F ℓ H G → 0 ≤ h → h ≤ H + 1 →
    Bdl (F.K (strip 0 ℓ h)) ∧ ht (F.K (strip 0 ℓ h)) ≤ (3 * G + c * G ^ 3) * ℓ := by
  obtain ⟨_, -, tame⟩ := Kernels.strips (Q := Q)
  refine Q.exists_E_strip_log.imp fun c ⟨p, k⟩ => ⟨p, fun {F ℓ H G h} s z l => ?_⟩
  have ⟨two, pos, _, g, w, w'⟩ := s
  have one : ℓ ≤ 1 := by linarith [s.half]
  have t := (tame 0 ℓ h pos.le one z).1
  have : 0 < G := by linarith
  refine ⟨F.bundle_K t, ?_⟩
  grw [F.ht_K_le t, div_le_self t.E_nonneg (by linarith), k 0 ℓ h pos one z, comass_strip_le pos.le z, g, Prod.fst_zero, zero_add, exp_zero]
  calc _ ≤ 3 * (ℓ * G) + c * 1 * G ^ 2 * ℓ * G := by gcongr <;> linarith [exp_le_exp.2 (sideOf_le_one one), exp_one_lt_three]
    _ = _ := by ring

variable [Q.Crossings]

theorem far_tiny : ∃ D : ℕ, ∀ {ι : Type} [Finite ι] {F : Q.Factor} {V : L.Sub ι} {ℓ θ H G : ℝ}, Tiny F ℓ H G → Nat.card ι ≤ H → θ ∈ Icc H⁻¹ H →
    Bdl V → ht V ≤ G * ℓ → Q.Save (G ^ D) fun x => F.jets (strip 0 ℓ θ) V ⊥ - 2 / H ≤ F.far x θ (strip x.1.frob ℓ (H ^ 5)⁻¹) V ⊥ := by
  obtain ⟨c, pc, k⟩ := ht_tiny Q
  refine (exists_pow fun G => 2 * G * G * (G ^ 10 + 1) * (G + 2 * G * (3 * G + c * G ^ 3)) * G ^ 6).imp fun D hD ι _ F V ℓ θ H G s card t v hv => ?_
  have ⟨two, l, short, _, w, w'⟩ := s; have := F.width_pos
  have pG : 0 < G := by linarith
  have pθ : 0 < θ := lt_of_lt_of_le (by positivity) t.1
  have iθ : θ⁻¹ ≤ H := inv_le_of_inv_le₀ (by positivity) t.1
  have S : F.Scales (H ^ 4)⁻¹ 0 ℓ θ (H ^ 5)⁻¹ ⌈H ^ 10⌉₊ := ⟨.zero, s.inv_le, l, short, by positivity, by grw [← t.1]; field_simp; rfl,
    by grw [t.2, ← Nat.le_ceil]; field_simp; rfl, by grw [mass_zero, s.half, s.inv_le (n := 5), t.2]; linarith⟩
  obtain ⟨g, n, i, b, a⟩ := F.rare_layerLoss (χ := 0) (N := ⌈H ^ 10⌉₊) (H := (3 * G + c * G ^ 3) * ℓ) (τ := (H ^ 5)⁻¹ / 2) v (by positivity)
    (profile_strip (ξ := 0) (ℓ := ℓ) pθ.le) fun a ⟨n, o⟩ => by rw [zero_add, smul_strip]; exact k s (by positivity) (by nlinarith [t.2])
  refine (Save.of_loss (ε := H⁻¹) (.of_forall n) i b (by positivity) (a.mono fun v a p r e => ?_)).mono (le_trans ?_ (hD G (by linarith))) fun _ _ => id
  · have m : min (0 : Posn).1 p.frob.1 = 0 := min_eq_left (log_natCast_nonneg _)
    have f := S.far_image (x := (p, v)) (U := V) (t := p.frob) (ξ := 0) (n := 1) (τ := (H ^ 5)⁻¹ / 2) r.pos (by simp) one_ne_zero (by rw [m, exp_zero]; linarith) (by simp)
    rw [m, exp_zero, mul_one, Factor.jetsOver_zero, zero_add, div_mul_eq_mul_div] at f
    have : 4 * Nat.card ι * (H ^ 4)⁻¹ ≤ H⁻¹ := by grw [card]; field_simp; nlinarith
    simp only [Factor.far, bot_sup_eq, mass_strip l.le]
    linarith [a p r.pos, (div_le_iff₀ r.pos).2 e, div_eq_mul_inv 2 H]
  · grw [mass_strip l.le, hv]
    calc _ = 2 * F.width * θ⁻¹ * ⌈H ^ 10⌉₊ * (G + 2 * Nat.card ι * (3 * G + c * G ^ 3)) * H ^ 6 := by field_simp
      _ ≤ _ := by grw [(Nat.ceil_lt_add_one (by positivity)).le]; gcongr <;> linarith

variable {Q} in
omit [Q.Kernels] in
theorem save_sup {X Y : L.Sub ι} (a : Bdl X) (b : Bdl Y) (t : 0 < θ) (e : 0 < ε) (k : ht X + ht Y - ht (X ⊓ Y) ≤ G) :
    Q.Save (G / (θ * ε)) fun x => exc (Q.red x θ (X ⊔ Y)) (Q.red x θ X ⊔ Q.red x θ Y) ≤ ε := by
  obtain ⟨f, i, n, g, h⟩ := Motives.cost_lengthBound_sup a b
  refine .of_loss n i (by linarith [ht_nonneg (Bdl.sup a b)]) (by positivity) (h.mono fun v h s r l => ?_)
  have p := mul_pos t r.pos
  rw [excess_of_ge₂ (Lax.sup_le ..), Spec.rk_eq]
  exact le_of_mul_le_mul_left ((h r.regular _ p).trans (by linarith)) p

theorem sharp_tiny : ∃ D : ℕ, ∀ {ι : Type} [Finite ι] {F : Q.Factor} {U N : L.Sub ι} {ℓ θ H G : ℝ}, Tiny F ℓ H G → Nat.card ι ≤ H → θ ∈ Icc H⁻¹ H →
    Bdl U → drop F (strip 0 ℓ (H + 1)) U ≤ G * ℓ → Neutral N → On F.sitesᶜ N →
    Q.Save (G ^ D) fun x => F.Sharp θ (4 / H) (strip 0 ℓ θ) (strip x.1.frob ℓ (H ^ 5)⁻¹) U N x := by
  obtain ⟨c, pc, k⟩ := ht_tiny Q
  obtain ⟨C, far⟩ := far_tiny Q
  refine (exists_pow fun G => 2 * ((G + 2 * (G * (3 * G + c * G ^ 3))) ^ C + (G + 2 * (G * (3 * G + c * G ^ 3))) * G * G * G ^ 6)).imp
    fun D hD ι _ F U N ℓ θ H G s card t u d n o => ?_
  have ⟨two, l, _, _, w, w'⟩ := s; have := F.width_pos
  have pG : 0 < G := by linarith
  have pθ : 0 < θ := lt_of_lt_of_le (by positivity) t.1
  have iθ : θ⁻¹ ≤ H := inv_le_of_inv_le₀ (by positivity) t.1
  have thick : θ + (H ^ 5)⁻¹ ≤ H + 1 := by linarith [t.2, s.inv_le (n := 5)]
  replace hD := hD G (by linarith)
  replace k {h} (a : 0 ≤ h) (b : h ≤ H + 1) : Bdl ((F.K (strip 0 ℓ h)).pow ι) ∧ ht ((F.K (strip 0 ℓ h)).pow ι) ≤ G * (3 * G + c * G ^ 3) * ℓ :=
    have ⟨a, b⟩ := k s a b; ⟨Bdl.pow a, by grw [ht_pow a, b, mul_assoc]; gcongr; linarith⟩
  have pM : 0 < G * (3 * G + c * G ^ 3) := by positivity
  generalize G * (3 * G + c * G ^ 3) = M at hD k pM
  have := mul_pos pM l
  obtain ⟨k₁, h₁⟩ := k (by linarith) le_rfl; obtain ⟨k₂, h₂⟩ := k (by positivity) thick
  obtain ⟨W, eW⟩ : ∃ W, W = U ⊔ (F.K (strip 0 ℓ (H + 1))).pow ι := ⟨_, rfl⟩
  have b : Bdl W := eW ▸ Bdl.sup u k₁
  rw [drop] at d
  have hW : ht W ≤ (G + M) * ℓ := by rw [eW]; linarith [ht_sup_add_inf u k₁]
  have s' := s.mono (G' := G + 2 * M) (by linarith)
  have e : 0 < ℓ * (H ^ 5)⁻¹ / (F.width * H) := by positivity
  have A := far s' card t (Bdl.sup b n.1) (by linarith [ht_sup_le b n.1, n.2])
  have B := far s' card t (Bdl.inf b (Bdl.sup n.1 k₂)) (by linarith [ht_inf_le b (Bdl.sup n.1 k₂), ht_sup_le n.1 k₂, n.2])
  have X := save_sup (Q := Q) (G := (G + 2 * M) * ℓ) u k₁ pθ e (by linarith)
  have Y := save_sup (Q := Q) (G := (G + 2 * M) * ℓ) b n.1 pθ e (by linarith [n.2, ht_nonneg (Bdl.inf b n.1)])
  have : (G + 2 * M) * ℓ / (θ * (ℓ * (H ^ 5)⁻¹ / (F.width * H))) ≤ (G + 2 * M) * G * G * G ^ 6 :=
    calc _ = (G + 2 * M) * F.width * θ⁻¹ * H ^ 6 := by field_simp
      _ ≤ _ := by gcongr <;> linarith
  refine ((A.and B).and (X.and Y)).mono (by linarith) fun x r ⟨⟨A, B⟩, X, Y⟩ => ?_
  have p : 0 < (H ^ 5)⁻¹ := by positivity
  have thin : (H ^ 5)⁻¹ ≤ (H ^ 2)⁻¹ * θ := by grw [← t.1, ← mul_inv, ← pow_succ]; gcongr <;> linarith
  generalize (H ^ 5)⁻¹ = h at A B X Y p thin thick ⊢
  have bot : On F.sitesᶜ (⊥ : L.Sub ι) := Class.bot _
  have fermat : Q.red x θ (F.K (strip 0 ℓ (θ + h))) ≤ Q.red x θ (F.K (strip x.1.frob ℓ h)) := by
    rw [← excess_eq_zero₂, ← r.reductionRankModulo_eq pθ]; simpa using reductionRankModulo_enlargedScale (ξ := 0) (ℓ := ℓ) F r.pos p.le pθ.le
  have same (N) : F.jets (strip 0 ℓ θ) U N = F.jets (strip 0 ℓ θ) W N := by
    rw [← F.sup_K_jets (U := W), eW, sup_assoc, (sup_eq_right (a := (F.K _).pow ι)).2 (pow_mono (F.K_anti (φ := strip 0 ℓ θ) (ψ := strip 0 ℓ (H + 1)) (by profile) (by profile)
      (strip_mono (by linarith)))), F.sup_K_jets]
  have unit : F.width / (ℓ * h) * (ℓ * h / (F.width * H)) = H⁻¹ := by field_simp
  have near {N : L.Sub ι} (o : On F.sitesᶜ N) : F.far x θ (strip x.1.frob ℓ h) U N ≤ F.far x θ (strip x.1.frob ℓ h) W N ∧
      F.far x θ (strip x.1.frob ℓ h) W N ≤ H⁻¹ + F.far x θ (strip x.1.frob ℓ h) U N := by
    simp only [r.far_eq F pθ o, mass_strip l.le, ← unit, ← mul_add, eW]
    refine ⟨by gcongr; simp, mul_le_mul_of_nonneg_left ((excess_triangle₄ ..).trans (add_le_add X ((excess_sup_le₂ ..).trans_eq (add_eq_left.2 (excess_eq_zero₂.2 ?_))))) (by positivity)⟩
    rw [Lax.map_pow]; exact le_sup_of_le_right (pow_mono ((Lax.mono _ (F.K_anti (by profile) (by profile) (strip_mono thick))).trans fermat))
  have image : F.jets (strip 0 ℓ θ) W N - 2 / H - H⁻¹ ≤ F.far x θ (strip x.1.frob ℓ h) W N := by
    have f := (F.far_le_jets (x := x) (θ := θ) (φ := strip x.1.frob ℓ h) (by profile) N ⊥).trans (F.jets_off_le (by profile) o bot)
    rw [F.jets_sup, sup_bot_eq, F.jets_off (by profile) (by rw [mass_strip l.le]; positivity) (by grw [mass_strip l.le, s.half]; linarith) o bot] at A
    simp only [r.far_eq F pθ bot, r.far_eq F pθ o, Lax.map_bot, bot_sup_eq, mass_strip l.le] at A f ⊢
    grw [excess_triangle₄ _ (Q.red x _ W ⊔ Q.red x _ N), Y, excess_sup_eq_add₆] at A
    linarith
  have kernel : F.jets (strip 0 ℓ θ) W ⊥ - F.jets (strip 0 ℓ θ) W N - 2 / H - H⁻¹ ≤ F.far x θ (strip x.1.frob ℓ h) W ⊥ - F.far x θ (strip x.1.frob ℓ h) W N := by
    have j : F.jets (strip 0 ℓ θ) W ⊥ - F.jets (strip 0 ℓ θ) W N ≤ H⁻¹ + F.jets (strip 0 ℓ θ) (W ⊓ (N ⊔ (F.K (strip 0 ℓ (θ + h))).pow ι)) ⊥ := by
      simp only [Factor.jets, bot_sup_eq, mass_strip l.le]
      grw [← sub_div, ← mul_sub, ← excess_inf_of_le₄ le_sup_right, excess_triangle₄ _ (W ⊓ (N ⊔ (F.K (strip 0 ℓ (θ + h))).pow ι)), mul_add, add_div]; gcongr
      grw [excess_inf_inf, excess_sup_sup, excess_self₃, excess_self₃, excess_pow, excess_thicker_strip_le F l.le pθ.le p.le, thin, card]
      exact le_of_eq (by field_simp; ring)
    simp only [r.far_eq F pθ bot, r.far_eq F pθ o, Lax.map_bot, bot_sup_eq, mass_strip l.le] at B ⊢
    grw [Lax.inf_le, F.red_sup_K o, fermat, excess_inf_of_le₄ le_sup_right] at B
    linarith
  refine ⟨r, ?_, ?_⟩ <;> simp only [same] <;> linarith [near o, near bot, div_eq_mul_inv 2 H, div_eq_mul_inv 4 H]

end RankTwoForms.Square.Moderate
