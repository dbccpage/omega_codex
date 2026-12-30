import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.LayerDescent

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Filter Topology Function MeasureTheory
variable {Z : Flow} {L : Lin} [World L] {A B Y N N' : L.Sub Unit} {W r : ℝ}

theorem h0_layer {K K' : L.Sub Unit} {u : ℝ} {R} (h : IsSubbundlePair K' K) (g : SlopesGe 0 ⊥ K (-u)) (g' : SlopesGe 0 ⊥ K' (-u)) (b : Bdl Y)
    (_ : On R K) (_ : On R K') (_ : On Rᶜ Y) (l : B ⊓ K ≤ K' ⊔ Y) (v : ℝ) :
    h0 ⊥ (B ⊓ K) (u + v) - h0 ⊥ (B ⊓ K') (u + v) ≤ exc K K' * h0 ⊥ Y v + (h0 ⊥ K u - h0 ⊥ K' u) * rk Y := by
  have e (Q : L.Sub Unit) : Q.pow Unit = Q := by ext x; simp
  have x := Rules.h0_subadd' (A := B ⊓ K) (isSubbundlePair_bot h.1) bot_le (u + v)
  have y := (adds_layer (isSubbundlePair_bot b) h).symm.h0_le_add (-u) (u + v)
  have z := Rules.h0_mono' (A' := K' ⊔ Y ⊓ K) h.1 le_sup_right
    (sup_le ((le_inf l inf_le_right).trans_eq (sup_inf_assoc_of_le _ h.3)) le_sup_left) (le_refl (u + v))
  rw [inf_assoc, inf_eq_right.2 h.3] at x
  simp only [e, bot_inf_eq, sup_bot_eq, neg_neg, neg_add_cancel_left, rk_bot, (g.quot bot_le).h0_eq h (neg_add_cancel u).ge] at y
  rw [g.h0_eq (isSubbundlePair_bot h.2) (by simp), g'.h0_eq (isSubbundlePair_bot h.1) (by simp), excess_of_ge₂ h.3]
  linarith

theorem eventually_near (A : L.Sub Unit) (v : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ Y, exc Y A ≤ δ → h0 ⊥ Y v < h0 ⊥ A v + ε ∧ rk Y < rk A + ε := by
  obtain ⟨b, h⟩ := Rules.exists_hp_le A v (half_pos p)
  filter_upwards [eventually_add_mul_lt (half_pos p) |b|, eventually_add_mul_lt p 1] with δ x y Y l
  exact ⟨by nlinarith [Rules.h0_le_hp b Y v, Rules.hp_le_hp_add_mul_exc b Y A v, abs_nonneg b], by linarith [rk_le_rk_add_excess Y A]⟩

theorem of_eventually_h0 {d : ℝ} (b : Bdl A) (h : ∀ᶠ v in atTop, W * h0 ⊥ A v = d + r * v) : W * rk A = r ∧ W * ht A = -d := by
  have x : Tendsto (fun v => (W * rk A - r) * v - d) atTop (𝓝 (W * ht A)) :=
    ((Rules.tendsto_sub_h0 b).const_mul W).congr' (h.mono fun v e => by linarith)
  have e : W * rk A - r = 0 := by
    simpa using tendsto_nhds_unique tendsto_const_nhds (((x.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub x).congr
      (f₂ := fun _ => W * rk A - r) fun v => by simp only [comp, id]; ring)
  exact ⟨sub_eq_zero.1 e, by simpa [e, eq_comm] using x⟩

theorem mul_mass_le {χ χ' d : Z → ℝ} {m : ℝ} (a : IsBdd χ) (b : IsBdd χ') (l : χ ≤ χ') (c : Continuous d) (h : ∀ σ, χ σ < χ' σ → m ≤ d σ) :
    m * (mass χ' - mass χ) ≤ (∫ σ, d σ * χ' σ) - ∫ σ, d σ * χ σ := by
  rw [← mass_sub b a, ← mass_smul, ← integral_sub (b.continuous_mul c).integrable (a.continuous_mul c).integrable]
  refine mass_mono ((b.sub a).smul m) ((b.continuous_mul c).sub (a.continuous_mul c)) fun σ => ?_
  obtain e | e := (l σ).eq_or_lt
  · simp [e]
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; nlinarith [h σ e]

namespace PointEnsembleRules
variable {T : Tr Z} (P : PointEnsembleRules L T) {y : ℕ} {a b a' b' c v : ℝ} {φ : Test Z}

theorem h0_K {w : ℝ} (g : P.Good y w c φ) (l : μ φ < w) : w * h0 ⊥ (P.K y w φ) c = c * (w - μ φ) - T.hgt w φ := by
  have x := P.rk_K y ((μ_nonneg g.1.2).trans_lt l) g.1
  rw [mass_coe, max_eq_left (by linarith)] at x
  rw [g.3.h0_eq (isSubbundlePair_bot g.2) (by simp), ← P.ht_K y g.1.2 l, ← x, ht_bot, rk_bot]; ring

theorem loss_le {ψ : Test Z} {w m : ℝ} {d : Z → ℝ} (p : 0 ≤ ψ) (q : 0 ≤ φ) (hψ : T.Fits ψ a b) (hφ : T.Fits φ a' b') (lw : a + a' < w)
    (lc : b + b' < c) (pW : 0 ≤ W) (hd : HasMean φ d m)
    (H : ∀ ε > 0, ∀ z ∈ tsupport φ, ∃ Y, Bdl Y ∧ On (P.S y)ᶜ Y ∧ W * h0 ⊥ Y v < d z + ε ∧ W * rk Y < r + ε ∧
      ∀ᶠ δ in 𝓝[>] 0, ∀ χ χ', Layer δ z χ χ' → χ' ≤ ⇑(ψ + φ) → B ⊓ P.K y w χ ≤ P.K y w χ' ⊔ Y) :
    w * W * (h0 ⊥ (B ⊓ P.K y w ψ) (c + v) - h0 ⊥ (B ⊓ P.K y w ⇑(ψ + φ)) (c + v)) ≤ m + r * (c * μ φ + (T.hgt w (ψ + φ) - T.hgt w ψ)) := by
  have pa := (μ_nonneg q).trans hφ.le.1; have pb := (ν_nonneg q).trans hφ.le.2
  have pw : 0 < w := by linarith [μ_nonneg p, hψ.le.1]
  let e (χ : Z → ℝ) := w * h0 ⊥ (P.K y w χ) c
  let Φ (χ : Z → ℝ) := w * W * h0 ⊥ (B ⊓ P.K y w χ) (c + v)
  have good (t : ℝ) (h : t ∈ Set.Icc 0 1) : P.Good y w c ⇑(ψ + t • φ) ∧ e ⇑(ψ + t • φ) = c * (w - μ (ψ + t • φ)) - T.hgt w (ψ + t • φ) := by
    have k := hψ.add (hφ.smul h.1)
    have g := P.good (w := w) (c := c) y (add_nonneg p (Test.smul_nonneg h.1 q)) k (by nlinarith [h.2]) (by nlinarith [h.2])
    exact ⟨g, P.h0_K g (by nlinarith [h.2, k.le.1])⟩
  have g₀ := good 0 (by simp); have g₁ := good 1 (by simp)
  rw [zero_smul, add_zero] at g₀; rw [one_smul, map_add] at g₁
  have anti {χ χ'} (x : IsBoundedProfile χ) (x' : IsBoundedProfile χ') (l : χ ≤ χ') : e χ' ≤ e χ :=
    mul_le_mul_of_nonneg_left (Rules.h0_bot_mono (P.K_anti _ _ x x' l) le_rfl) pw.le
  have step {χ χ' Y} (g : P.Good y w c χ) (g' : P.Good y w c χ') (l : χ ≤ χ') (b : Bdl Y) (o : On (P.S y)ᶜ Y) (i : B ⊓ P.K y w χ ≤ P.K y w χ' ⊔ Y) :
      Φ χ - Φ χ' ≤ W * h0 ⊥ Y v * (mass χ' - mass χ) + W * rk Y * (e χ - e χ') := by
    have x := mul_le_mul_of_nonneg_left (h0_layer ⟨g'.2, g.2, P.K_anti _ _ g.1 g'.1 l⟩ g.3 g'.3 b (P.on_K ..) (P.on_K ..) o i v) (mul_nonneg pw.le pW)
    have x' := mul_le_mul_of_nonneg_left (P.width_mul_excess_le_mass_sub y pw g.1 g'.1 l) (mul_nonneg pW (Rules.h0_bot_nonneg Y v))
    simp only [Φ, e]; linarith
  suffices ∀ ε > 0, Φ ψ - Φ ⇑(ψ + φ) ≤ m + ε * μ φ + (r + ε) * (e ψ - e ⇑(ψ + φ)) by
    by_contra! n
    obtain ⟨ε, x, pε⟩ := ((eventually_add_mul_lt n (μ φ + (e ψ - e ⇑(ψ + φ)))).and eventually_mem_nhdsWithin).exists
    have := this ε pε
    simp only [g₀.2, g₁.2, Φ] at this x; linarith
  intro ε pε
  obtain ⟨cd, total⟩ := hd.add (.const φ ε)
  let I (χ : Z → ℝ) := ∫ σ, (d σ + ε) * χ σ
  have total : I ⇑(ψ + φ) = I ψ + (m + ε * μ φ) := by
    simp only [I, Test.coe_add, Pi.add_apply, mul_add, ← total]
    exact integral_add (ψ.bdd.continuous_mul cd).integrable (φ.bdd.continuous_mul cd).integrable
  have sp := P.spiral (y := y) p q hψ hφ lw lc (fun χ => Φ χ + I χ - (r + ε) * e χ) fun z hz => by
    obtain ⟨Y, b, o, x, x', h⟩ := H ε pε z hz
    obtain ⟨δ, ⟨h, pδ⟩, near⟩ := ((h.and eventually_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (eventually_closedBall_subset (continuousAt_const.eventually_lt cd.continuousAt x)))).exists
    refine ⟨δ, pδ, fun χ χ' l g g' up => ?_⟩
    have i : _ ≤ I χ' - I χ := mul_mass_le (m := W * h0 ⊥ Y v) l.1.1 l.2.1 l.le cd fun σ i => (near (l.near i)).le
    linarith [step g g' l.le b o (h χ χ' l up), mul_le_mul_of_nonneg_right x'.le (sub_nonneg.2 (anti l.1 l.2 l.le))]
  let err (t : ℝ) := W * h0 ⊥ (⊤ : L.Sub Unit) v * (t * μ φ) + |W - (r + ε)| * (e ψ - (c * (w - μ (ψ + t • φ)) - T.hgt w (ψ + t • φ)))
  have lim : Tendsto err (𝓝 0) (𝓝 0) := Continuous.tendsto' (by
    simp only [err, Tr.hgt, Tr.E, star_add, star_smul, star_trivial, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul]
    fun_prop) _ _ (by simp [err, g₀.2])
  refine sub_nonpos.1 (ge_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) ?_)
  filter_upwards [sp, Icc_mem_nhdsGT one_pos] with t ⟨χ, g, lo, up, k⟩ ht
  have i : _ ≤ I χ - I ψ := mul_mass_le (m := 0) ψ.bdd g.1.1 lo cd fun σ i => by
    obtain ⟨Y, -, -, x, -⟩ := H ε pε σ (subset_tsupport _ fun n => i.not_ge (by simpa [n] using up σ))
    exact (mul_nonneg pW (Rules.h0_bot_nonneg ..)).trans x.le
  have x := step g₀.1 g lo Bdl.top (Class.top _) (by simp)
  have x₁ := mul_le_mul_of_nonneg_left (mass_mono g.1.1 (Test.bdd _) up) (mul_nonneg pW (Rules.h0_bot_nonneg (⊤ : L.Sub Unit) v))
  have x₂ := mul_le_mul (le_abs_self (W - (r + ε))) (sub_le_sub_left (anti g.1 (good t ht).1.1 up) (e ψ)) (sub_nonneg.2 (anti g₀.1.1 g.1 lo)) (abs_nonneg _)
  simp only [rk_top, Nat.card_unique, Nat.cast_one, mass_coe, map_add, map_smul, smul_eq_mul] at x x₁
  simp only [err, ← (good t ht).2]
  linarith

variable {s : Finset ℕ} {w : ℕ → ℝ} {ψ : ℕ → ℕ → Test Z} {f : ℕ → Test Z}

theorem impose {α : ℝ → ℝ} {β : Z → ℝ → ℝ} (hy : y ∉ s) (h : Sym ψ) (p : ∀ i ∈ insert y s, 0 ≤ f i) (q : 0 ≤ φ)
    (hf : T.Fits (f y) a b) (hφ : T.Fits φ a' b') (lw : a + a' < w y) {u : ℝ} (lc : b + b' + v < u) (pW : 0 < W)
    (bN : Bdl N') (oN : On (P.S y)ᶜ N') (lN : N ≤ P.K y (w y) ⇑(f y + φ) ⊔ N')
    (falls : Falls φ (T.hgt (w y) (f y + φ) - T.hgt (w y) (f y)) α β)
    (H : ∀ z ∈ tsupport φ, ∀ v' ≥ v, W * h0 ⊥ (N' ⊓ P.F s w ψ fun j => f j + sh z (ψ j y)) v' = β z v') :
    w y * W * (h0 ⊥ (N ⊓ P.F (insert y s) w ψ f) u - h0 ⊥ (N ⊓ P.F (insert y s) w ψ (update f y (f y + φ))) u) ≤ α u := by
  obtain ⟨c, rfl⟩ : ∃ c, u = c + v := ⟨u - v, by ring⟩
  obtain ⟨r, affine, mean⟩ := falls
  obtain ⟨py, p⟩ := (Finset.forall_mem_insert ..).1 p
  have split (g) : N ⊓ P.F (insert y s) w ψ (update f y g) = N ⊓ P.D (insert y s) w ψ ⊓ P.KernelInfimum s w (f ·) ⊓ P.K y (w y) g := by
    rw [F, P.Ks_eq_erase_inf (s.mem_insert_self y), Finset.erase_insert hy, P.Ks_congr_of_eqOn (φ' := (f ·)) w (by grind)]; simp [inf_assoc]
  have split' := split (f y); rw [update_eq_self] at split'
  rw [split, split']
  refine (P.loss_le (r := r) py q hf hφ lw (by linarith) pW.le (mean v) fun ε pε z hz => ?_).trans ?_
  swap
  · linarith [(mean (c + v)).2, (((mean v).add (.const φ (r * c))).congr (g' := (β · (c + v))) (fun z => by linarith [affine z v, affine z (c + v)]) rfl).2]
  have rank := (of_eventually_h0 (Bdl.inf bN (P.bdl_F_of_nonneg w ψ fun j hj => add_nonneg (p j hj) (shift_nonneg (h.nonneg j y) z : 0 ≤ sh z _)))
    ((eventually_ge_atTop v).mono fun v l => (H z hz v l).trans (affine z v))).1
  obtain ⟨η, near, pη⟩ := ((eventually_near (N' ⊓ P.F s w ψ fun j => f j + sh z (ψ j y)) v (div_pos pε pW)).and eventually_mem_nhdsWithin).exists
  obtain ⟨η', pη', small⟩ := exists_pos_mul_lt pη (s.card : ℝ)
  have ne (j) (hj : j ∈ s) : y ≠ j := (ne_of_mem_of_not_mem hj hy).symm
  choose! Y bY oY eY lY using fun j hj => P.leading (w y) (w j) z (ne j hj) (h.nonneg j y) (p j hj) pη'
  have oY (j hj) := On.compl (oY j hj) (P.disjoint (ne j hj))
  have sum (t : Finset ℕ) (A : ℕ → L.Sub Unit) : exc (t.inf Y) (t.inf A) ≤ ∑ j ∈ t, exc (Y j) (A j) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons j t _ ih => simp only [Finset.inf_cons, Finset.sum_cons]; exact (excess_inf_inf ..).trans (by linarith)
  obtain ⟨x, x'⟩ := near (N' ⊓ (P.D s w ψ ⊓ s.inf Y)) (by
    grw [F, KernelInfimum, excess_inf_inf, excess_inf_inf, sum, Finset.sum_le_card_nsmul _ _ _ eY]; simpa using small.le)
  have cancel := mul_div_cancel₀ ε pW.ne'
  refine ⟨_, Bdl.inf bN (Bdl.inf (P.isBundle_of_profile s w ψ) (Bdl.finsetInf bY)), Class.inf _ oN (Class.inf _ (P.free_D hy ..) (Class.finsetInf _ oY)),
    by linarith [H z hz v le_rfl, mul_lt_mul_of_pos_left x pW], by linarith [mul_lt_mul_of_pos_left x' pW], ?_⟩
  filter_upwards [s.eventually_all.2 lY] with δ lY χ χ' l up
  have i {A : L.Sub Unit} (o : On (P.S y)ᶜ A) : Indep A (P.K y (w y) χ') := (On.indep_compl (P.on_K ..) o).symm
  refine le_sup_inf (i oN) (i (Class.inf _ (P.free_D hy ..) (Class.finsetInf _ oY))) ?_
    (le_sup_inf (i (P.free_D hy ..)) (i (Class.finsetInf _ oY)) ?_ (le_sup_finsetInf (fun j hj => i (oY j hj)) fun j hj => le_trans ?_ (lY j hj χ χ' l)))
  · exact inf_le_of_left_le (inf_le_of_left_le (inf_le_of_left_le (lN.trans (sup_le_sup_right (P.K_anti _ _ l.2 (isBoundedProfile_of_nonneg (add_nonneg py q)) up) _))))
  · exact le_sup_of_le_right (inf_le_of_left_le (inf_le_of_left_le (inf_le_of_right_le
      (P.le_D.2 fun j hj i hi => P.le_D.1 le_rfl j (by simp [hj]) i (by simp [hi])))))
  · rw [inf_right_comm _ (P.K y _ _)]
    exact inf_le_inf_right _ (inf_le_inf (inf_le_of_right_le (P.le_D.1 le_rfl y (by simp) j (by simp [hj]) (ne j hj).symm)) (Finset.inf_le hj))

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
