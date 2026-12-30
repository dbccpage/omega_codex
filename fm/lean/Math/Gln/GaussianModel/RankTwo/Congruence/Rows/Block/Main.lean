import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.TwoTestCriterion
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.JetFilling
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.SkewMemberValue

noncomputable section
namespace RankTwoForms.Congruence.Rows.Block
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Lattices Filter Topology Points Points.Blocks Finset

variable {τ τ' : Scale} {L K : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor K] [ValuedField K] {θ : ℝ} {k n : ℕ}

structure IsCompatibleValuedField (Φ : Frame W (.N τ)) (p : RayPrime) (v : L.Place) {q : RayPrime} (𝒜 : Polys τ' K q) (φ : Galois.Point L K) : Prop where
  prime : q = p
  test : ∀ θ > 0, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, test θ f (φ X) = testAt (power W p 1) v θ f X
  sites : 𝒜.sites = Φ.sites
  polys (s) : φ (Φ.polys Unit s) = 𝒜.polys Unit s
  kernel (ε) (x : ℕ) : φ (Φ.kernel Unit 1 x ε) = 𝒜.kernel Unit 1 x ε

theorem excMod_powKer {σ : Fin k → _} {S T} {A B : K.Sub Unit} (h : Avoids σ S T) (a : On S A) (b : On S B) (z : 0 < θ) (s) :
    excMod θ (powKer σ A s) (powKer σ B s) ≤ #s * excMod θ A B := by
  induction s using cons_induction with
  | empty => simp [powKer]
  | cons c s n l =>
    rw [powKer, powKer, sup_cons, sup_cons, ← powKer, ← powKer, excMod_eq_excess _ _, redMod_sup (h.indep a a n), redMod_sup (h.indep b b n)]
    grw [excess_sup_sup, ← excMod_eq_excess _ _, ← excMod_eq_excess _ _, l, excMod_perm, card_cons]; push_cast; linarith

theorem test_jetSum (z : 0 < θ) (P) (Z A : Fin n → K.Sub Unit) :
    test θ (jetMat n) (jetSum P Z A) = exc (redMod θ P) (univ.inf fun c => redMod θ (Z c ⊔ A c)) + ∑ c, rk (Z c ⊔ A c) := by
  have := Reduction.rk_inf_comap (.pull Prod.snd) (redMod θ P) (.pi fun c => redMod θ (Z c ⊔ A c))
  rw [show Lin.Sub.comap _ _ = univ.inf fun c => redMod θ (Z c ⊔ A c) by ext; simp] at this
  rw [test_eq_rk _ _, excess_eq_rank_sub_rank_inf₂, this]; simp [jetSum, jetMat, map_prod_comp_add, exc]

theorem typical_rowBlock {Y : Coordinate W} (u : Line.UnitDegree Y.toRules) (Φ : Frame W (.N τ))
    {σ : ∀ k, Fin k → Equiv.Perm Site} (av : ∀ k, Avoids (σ k) Y.sites Φ.sites) :
    ∀ᶠ F in typicalFar W, ∀ 𝒰, Passes Y.toRules F 𝒰 → ∀ D > (0 : ℝ), ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, ⌊D / δ⌋₊ = k → ∀ᶠ r : ℝ in atTop, ∀ l : Leg × Leg, l.1 = δ → l.2 = δ / r → ∀ᶠ n in atTop, ∀ᶠ ϱ in 𝓝[>] 0, ∀ᶠ i in F.𝒰,
      ∀ {τ' : Scale} {K : Lin} [Tensor K] [ValuedField K] {p} {𝒜 : Polys τ' K p} {φ}, IsCompatibleValuedField Φ (F.p i) (F.v i) 𝒜 φ → ∀
        {Q : Type} {𝒱 : Ultrafilter Q} {𝓕 I}, (𝓕 (1 : ℝ) fun a : Fld => 𝒜.kernel Unit 1 (datum.emb a) ϱ) → TubeContinuous 𝒱 I → (∀ z, On 𝒜.sitesᶜ (I z)) →
        (mean (𝒰 i) fun g => ultrafilterLimitMean 𝒱 fun q => excMod 1 (powKer (σ k) (φ (Y.val ⟨g, l.1 * (F.p i).leg, l.2, 0⟩))) (I (g, q))) < η ^ 3 * (1 / 2 ^ k) / 8 →
        RowBlock p (𝒰 i) 𝒱 𝓕 I (1 / 2 ^ k) D n η ϱ 𝒜.sites (fun a => 𝒜.kernel Unit 1 (datum.emb a) ϱ) η := by
  filter_upwards [typical_test u Φ av, typical_near Y] with F test near 𝒰 pass D d η hη
  have z := hη.1
  obtain ⟨s, hs, test⟩ := test D d (η ^ 4 / 600) (by positivity)
  filter_upwards [test, self_mem_nhdsWithin] with x test (δ : 0 < x) k hk
  obtain ⟨γ, γ0, small⟩ := exists_pos_mul_lt (show 0 < η ^ 3 * (1 / 2 ^ k) / 8 by positivity) (2 * k : ℝ)
  filter_upwards [test k hk, near 𝒰 pass _ δ γ γ0] with r test near l₀ e₁ e₂
  obtain ⟨θ, θ0, near⟩ := near l₀ e₁ e₂
  have C := Y.C_pos
  obtain ⟨l, test, close⟩ := ((test l₀ e₁ e₂).and_eventually (Metric.closedBall_mem_nhds _ (show 0 < γ ^ 2 / Y.C by positivity))).exists
  have ⟨la, lb⟩ : dist l.1.log l₀.1.log ≤ γ ^ 2 / Y.C ∧ dist l.2.log l₀.2.log ≤ γ ^ 2 / Y.C := max_le_iff.1 close
  rw [dist_eq_norm] at la lb
  filter_upwards [test, (tendsto_const_div_atTop_nhds_zero_nat D).eventually_le_const (lt_min θ0 one_half_pos)] with n ⟨N, ⟨N0, thin⟩, test⟩ depth
  rw [le_min_iff] at depth
  have e := N0.trans_le thin
  filter_upwards [rowBlock_of_model hη (v := 1 / 2 ^ k) (by positivity) N0 thin depth.2
    ⟨hs.1, by linarith [hs.2, pow_le_of_le_one z.le hη.2 four_ne_zero]⟩] with ϱ rule
  filter_upwards [test, near, F.tendsto_cofinite.eventually rule] with i test near rule τ' K _ _ _ 𝒜 φ h Q 𝒱 𝓕 I factor cI oI tube
  obtain rfl := h.prime
  have av : Avoids (σ k) Y.sites 𝒜.sites := h.sites ▸ av k
  have on P : On Y.sites (φ (Y.val P)) := φ.on (Y.on _)
  have cont {s w} : Continuous fun B => powKer (σ k) (φ (Y.val ⟨B, s, w, 0⟩)) := by
    have : Continuous fun B => Y.val ⟨B, s, w, 0⟩ := continuous_val Y.toRules 0 continuous_id
    unfold powKer; fun_prop
  have rank P : rk (powKer (σ k) (φ (Y.val P))) = 1 - 1 / 2 ^ k := by rw [av.rk_eq (on P) (by rw [φ.rk_eq, Y.rk_val]), card_fin]
  refine rule 𝒜 (H := fun B x => powKer (σ k) (φ (Y.val ⟨B * upper (x : Adele), l.1, l.2, 0⟩))) (pass.le i) factor cI cont
    (fun _ => cont.comp (by fun_prop)) oI (fun _ _ => av.on (on _)) (fun _ _ => rank _) ?_ ?_ tube
  · have map (x : Fin n → ℕ) (P : Fin n → _) := Data.point (S := Y.sites) (T := Φ.sites) (Z := fun c => zero Φ N (x c)) (A := fun c => Y.val (P c))
      ⟨fun _ => Φ.on_kernel, fun _ => Φ.rk_kernel (.adm _) (by positivity) N.cast_inv_le_one (by simp), fun _ => Y.on _, fun _ => Y.rk_val _⟩ (h.sites ▸ av) φ
    simp only [nearSum, ← h.test _ e, map] at test
    simp only [zero, h.polys, h.kernel, test_jetSum e, 𝒜.rk_sup (av.on (on _)) N0.le N.cast_inv_le_one, rank] at test
    simpa [onLine, Polys.rankOn, ← div_eq_mul_inv, mul_sub] using! test
  · refine (Weight.mono _ (g := fun g => k * ((testAt (power W (F.p i) 1) (F.v i)).dist θ (Y.val (onLine (basis (neighbour (F.p i) g))
      l₀ (residue (F.p i) g))) (Y.val ⟨g, l₀.1 * (F.p i).leg, l₀.2, 0⟩) + γ)) (fun g => ?_) (bdd_excMod e ..) (by fun_prop)).trans_lt ?_
    · grw [excMod_powKer av (on _) (on _) e, card_fin, excMod_eq_test _ _ e, ← Lax.map_prod, h.test _ e, φ.rk_eq, ← Tests.exc, testAt_excess_le_dist, depth.1]
      gcongr _ * ?_
      refine (testAt_dist_le_add ..).trans (add_le_add le_rfl ?_)
      rw [dist_self, add_zero, dist_comm]
      exact le_of_sq_le_sq ((Y.dist_near (.of_legs la lb)).trans_eq (mul_div_cancel₀ _ C.ne')) γ0.le
    · grw [Weight.const_mul, Weight.map_add, near]; simp at small ⊢; linarith

end RankTwoForms.Congruence.Rows.Block
