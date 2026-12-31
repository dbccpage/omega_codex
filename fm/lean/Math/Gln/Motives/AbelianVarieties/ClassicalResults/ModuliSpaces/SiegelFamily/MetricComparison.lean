import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.MetricOscillation

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Complex MvPolynomial Filter Topology
open AppellHumbert₂ (E Period lat Theta fac)
open MetricOscillationTorus

namespace MetricComparability
variable {g n d e r : ℕ}

theorem same_symm {P Q : Fin n → ℂ} (h : Same P Q) : Same Q P := by
  obtain ⟨h0, c, rfl⟩ := h
  exact ⟨right_ne_zero_of_smul h0, c⁻¹, (inv_smul_smul₀ (left_ne_zero_of_smul h0) Q).symm⟩

theorem same_trans {P Q R : Fin n → ℂ} (h : Same P Q) (h' : Same Q R) : Same P R := by
  obtain ⟨h0, c, rfl⟩ := h
  obtain ⟨-, c', rfl⟩ := h'
  exact ⟨h0, c * c', (mul_smul _ _ _).symm⟩

theorem same_iff (F : Frame g n d) {v w : E g} : Same (F.θ v) (F.θ w) ↔ ∃ a, v = w + lat F.Ω a := by
  constructor
  · obtain ⟨x, rfl⟩ := F.Ω.surjective v
    obtain ⟨y, rfl⟩ := F.Ω.surjective w
    intro h
    choose a ha using F.inj x y h
    refine ⟨a, ?_⟩
    rw [lat, ← map_add]
    congr 1
    funext i
    simp [← ha i]
  · rintro ⟨a, rfl⟩
    exact ⟨F.ne _, _, theta_shift F a w⟩

theorem same_add (F : Frame g n d) {v w : E g} (h : Same (F.θ v) (F.θ w)) (u : E g) :
    Same (F.θ (v + u)) (F.θ (w + u)) := by
  obtain ⟨a, rfl⟩ := (same_iff F).1 h
  exact (same_iff F).2 ⟨a, add_right_comm _ _ _⟩

def TendstoProjectively (U : Filter ℕ) (P : ℕ → Fin n → ℂ) (Q : Fin n → ℂ) : Prop :=
  Q ≠ 0 ∧ ∃ c : ℕ → ℂ, Tendsto (fun k => c k • P k) U (𝓝 Q)

theorem exists_lim {V : Type} [NormedAddCommGroup V] [ProperSpace V] (U : Ultrafilter ℕ) {x : ℕ → V} (h : ∀ k, ‖x k‖ = 1) :
    ∃ y, y ≠ 0 ∧ Tendsto x U (𝓝 y) := by
  obtain ⟨y, hy, ht⟩ := (isCompact_sphere (0 : V) 1).ultrafilter_le_nhds (U.map x)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun k => mem_sphere_zero_iff_norm.2 (h k))))
  exact ⟨y, norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hy]; exact one_ne_zero), ht⟩

theorem exists_pt (U : Ultrafilter ℕ) {P : ℕ → Fin n → ℂ} (h : ∀ k, P k ≠ 0) : ∃ Q, TendstoProjectively U P Q := by
  obtain ⟨Q, h0, ht⟩ := exists_lim U fun k => norm_unit (h k)
  exact ⟨Q, h0, _, ht⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} (M : Model X d) (U : Ultrafilter ℕ) {z : ℕ → Pts X} {y : Pts X}

theorem add_lim (hz : Tendsto z U (𝓝 y)) {a b : ℕ → E g} {A B C : Fin (X.n + 1) → ℂ}
    (hA : TendstoProjectively U (fun k => (M.fr (z k)).θ (a k)) A) (hB : TendstoProjectively U (fun k => (M.fr (z k)).θ (b k)) B)
    (hC : TendstoProjectively U (fun k => (M.fr (z k)).θ (a k + b k)) C) :
    ∃ s t, Same A ((M.fr y).θ s) ∧ Same B ((M.fr y).θ t) ∧ Same C ((M.fr y).θ (s + t)) := by
  obtain ⟨A0, p, hp⟩ := hA
  obtain ⟨B0, q, hq⟩ := hB
  obtain ⟨C0, s, hs⟩ := hC
  have ht : Tendsto (fun k => ((z k).1, ![p k • (M.fr (z k)).θ (a k), q k • (M.fr (z k)).θ (b k),
      s k • (M.fr (z k)).θ (a k + b k)])) U (𝓝 (y.1, ![A, B, C])) := by
    refine ((continuous_subtype_val.tendsto y).comp hz).prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_)
    fin_cases i
    exacts [hp, hq, hs]
  have hm : (y.1, ![A, B, C]) ∈ closure (graph M.toFrames) := by
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [hp.eventually_ne A0, hq.eventually_ne B0, hs.eventually_ne C0] with k h1 h2 h3
    exact ⟨z k, a k, b k, rfl, ⟨h1, _, rfl⟩, ⟨h2, _, rfl⟩, ⟨h3, _, rfl⟩⟩
  obtain ⟨y', s, t, hy, h⟩ := M.add _ hm fun i => by
    fin_cases i
    exacts [A0, B0, C0]
  obtain rfl : y = y' := Subtype.ext hy
  exact ⟨s, t, h⟩

theorem point_lim (hz : Tendsto z U (𝓝 y)) {a : ℕ → E g} {A : Fin (X.n + 1) → ℂ}
    (hA : TendstoProjectively U (fun k => (M.fr (z k)).θ (a k)) A) : ∃ s, Same A ((M.fr y).θ s) := by
  obtain ⟨C, hC⟩ := exists_pt U fun k => (M.fr (z k)).ne (a k + a k)
  obtain ⟨s, -, h, -⟩ := add_lim M U hz hA hA hC
  exact ⟨s, h⟩

theorem proportional_of_limit (hz : Tendsto z U (𝓝 y)) {b : Fin r → MvPolynomial (Fin (X.n + 1)) ℂ} (hb : ∀ i, (b i).IsHomogeneous (e + 2))
    {c : ℕ → _ → Fin r → ℂ} {c' : _ → Fin r → ℂ} (hc : Tendsto c U (𝓝 c')) {w v : ℕ → E g} {w' v' : E g} {R}
    (hR : TendstoProjectively U (fun k => (M.fr (z k)).θ (w k)) R) (hw : Same R ((M.fr y).θ w'))
    (hv : TendstoProjectively U (fun k => (M.fr (z k)).θ (v k)) ((M.fr y).θ v'))
    (h : ∀ k, TwoMinorsVanish (val b (c k) ((M.fr (z k)).θ (v k))) (sec (M.fr (z k)) e (w k) (v k))) :
    TwoMinorsVanish (val b c' ((M.fr y).θ v')) (sec (M.fr y) e w' v') := by
  obtain ⟨A, hA⟩ := exists_pt U fun k => (M.fr (z k)).ne (v k + w k)
  obtain ⟨B, hB⟩ := exists_pt U fun k => (M.fr (z k)).ne (v k - w k)
  have sA : Same ((M.fr y).θ (v' + w')) A := by
    obtain ⟨s, t, h1, h2, h3⟩ := add_lim M U hz hv hR hA
    have h4 := same_add _ (same_trans (same_symm hw) h2) s
    rw [add_comm w', add_comm t] at h4
    exact same_trans (same_add _ h1 w') (same_trans h4 (same_symm h3))
  have sB : Same ((M.fr y).θ (v' - w')) B := by
    obtain ⟨s, t, h1, h2, h3⟩ := add_lim M U hz hB hR (by simpa only [sub_add_cancel] using hv)
    have h4 := same_add _ (same_trans (same_symm h2) hw) (s - w')
    have h5 := same_add _ h3 (-w')
    rw [add_sub_cancel] at h4
    rw [← sub_eq_add_neg, show s + t + -w' = t + (s - w') by abel] at h5
    exact same_trans h5 (same_trans h4 (same_symm h1))
  obtain ⟨-, p, hp⟩ := hv
  obtain ⟨-, q, hq⟩ := hA
  obtain ⟨-, s, hs⟩ := hB
  obtain ⟨-, q', hq'⟩ := sA
  obtain ⟨-, s', hs'⟩ := sB
  have t1 := tendsto_pi_nhds.1 (((continuous_val b).tendsto _).comp (hc.prodMk_nhds hp))
  have t2 := tendsto_pi_nhds.1 (((continuous_tens (e := e)).tendsto _).comp (hp.prodMk_nhds (hq.prodMk_nhds hs)))
  have hl : TwoMinorsVanish (val b c' ((M.fr y).θ v')) (tens e ((M.fr y).θ v') A B) := fun α β => by
    refine tendsto_nhds_unique ((t1 α).mul (t2 β)) (((t1 β).mul (t2 α)).congr fun k => ?_)
    simp only [Function.comp, val_smul hb, tens_smul]
    exact (h k).smul _ _ β α
  have := hl.smul 1 (1 ^ e * q' * s')
  rwa [← tens_smul, one_smul, one_smul, ← hq', ← hs'] at this

end MetricComparability
open MetricComparability

theorem osc : AppellHumbertInputs → StOnto → StTorsion → LocallyUniformMetricComparison := by
  rintro ⟨-, -, hL, -, -, -, hc⟩ - hT ℓ _ g d X M z₀ y hz₀
  by_contra hn
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently
    (P := fun N k : ℕ => ¬∀ v w, (M.fr (z₀ k)).nrm v ≤ N * (M.fr (z₀ k)).nrm w)
    fun N => not_eventually.1 fun h => hn ⟨N, h⟩
  let z := z₀ ∘ φ
  have hz : Tendsto z atTop (𝓝 y) := hz₀.comp hφ.tendsto_atTop
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hd : 0 < d := lt_of_lt_of_le two_pos M.two
  obtain ⟨b, hb, hi⟩ := exists_forms (M.fr y) (M.eqns.hilb y (M.eqns.D + 2) (Nat.le_add_right _ _))
  choose w v₀ v₁ c c1 hp hle using fun k => exists_large (M.fr (z k)) hc hd hb (Nat.cast_nonneg k) (hbad k)
  obtain ⟨c', c0, hc'⟩ := exists_lim U c1
  obtain ⟨R, hR⟩ := exists_pt U fun k => (M.fr (z k)).ne (w k)
  obtain ⟨w', hw⟩ := point_lim M U (hz.mono_left hU) hR
  have hprl v : TwoMinorsVanish (val b c' ((M.fr y).θ v)) (sec (M.fr y) M.eqns.D w' v) := fun α β => by
    have k1 := fun α => (theta_val (M.fr y) hb c' α).diff.continuous
    have k2 := fun α => (theta_sec (e := M.eqns.D) (M.fr y) w' α).diff.continuous
    refine dense_tors (M.fr y).Ω (Fact.out : ℓ.Prime).one_lt
      (isClosed_eq ((k1 α).mul (k2 β)) ((k1 β).mul (k2 α))) (fun j a => ?_) v
    obtain ⟨a', h0, p, ht⟩ := hT ℓ g d X M z y j a hz
    exact proportional_of_limit M U (hz.mono_left hU) hb hc' hR hw ⟨h0, p, ht.mono_left hU⟩ (fun k => hp k _) α β
  obtain ⟨t, ht⟩ := exists_const hL (fun a => pow_ne_zero _ (chi_ne (M.fr y) a)) (theta_val (M.fr y) hb c')
    (theta_sec (M.fr y) w') (sec_ne (M.fr y) w') hprl
  have t0 : t ≠ 0 := by
    rintro rfl
    refine c0 (funext fun α => funext (Fintype.linearIndependent_iff.1 hi (c' α) (funext fun v => ?_)))
    simpa [val] using congrFun (ht v) α
  obtain ⟨P₀, -, h₀⟩ := exists_lim U fun k => norm_unit ((M.fr (z k)).ne (v₀ k))
  obtain ⟨P₁, P0, h₁⟩ := exists_lim U fun k => norm_unit ((M.fr (z k)).ne (v₁ k))
  obtain ⟨s, -, u, hu⟩ := point_lim M U (hz.mono_left hU) (a := v₁) ⟨P0, _, h₁⟩
  have pos : 0 < ‖val b c' P₁‖ := by
    rw [hu] at P0
    rw [norm_pos_iff, hu, val_smul hb, ht]
    exact smul_ne_zero (pow_ne_zero _ (left_ne_zero_of_smul P0)) (smul_ne_zero t0 (sec_ne _ _ _))
  have l₀ := (((continuous_val b).tendsto _).comp (hc'.prodMk_nhds h₀)).norm
  have l₁ := (((continuous_val b).tendsto _).comp (hc'.prodMk_nhds h₁)).norm
  exact not_tendsto_atTop_of_tendsto_nhds l₀
    (tendsto_atTop_mono hle ((tendsto_natCast_atTop_atTop.mono_left hU).atTop_mul_pos pos l₁))

end AbelianMotives.ClassicalResults₂.SiegelFamily
