import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.PeakedTheta.Metric
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.PeakedTheta.PoincareSeries
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.PeakedTheta.CauchyEstimate

noncomputable section
namespace ShtukaTheory.Abelian.Peak.PeakedThetaConclusion
open Real Filter Topology Theta Matrix Series

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g} {P : Patch X}

section
variable {x : Fin X.m → Qbar} {e : Qbar →+* ℂ} {T : AnalyticStructureAt P x e} {b : ℝ} {γ : ℂ → EuclideanSpace ℂ (Fin g)}
  (br : IsBranch T b γ)
include br

theorem lower_shift (a : HomologyBasisIndex g → ℤ) {t : ℂ} (ht : ‖t‖ ≤ exp (-b)) :
    exp (3 * π * ‖γ t + X.period (e ∘ x) fun i => a i‖ ^ 2 - b) ≤ ‖T.θ none (γ t + X.period (e ∘ x) fun i => a i)‖ := by
  rw [Peak.Metric.norm_shift (T.isTheta _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (br.lower t ht) (exp_pos _).le)
  rw [← exp_add, sub_add_sub_cancel]

theorem diff_div {φ : EuclideanSpace ℂ (Fin g) → ℂ} (h : Differentiable ℂ φ) (k : ℕ) (a : HomologyBasisIndex g → ℤ) {t : ℂ}
    (ht : ‖t‖ ≤ exp (-b)) : DifferentiableAt ℂ (fun t =>
      φ (γ t + X.period (e ∘ x) fun i => a i) / T.θ none (γ t + X.period (e ∘ x) fun i => a i) ^ k) t := by
  have d := (br.analytic t ht).differentiableAt.add_const (X.period (e ∘ x) fun i => a i)
  exact ((h _).comp t d).div ((((T.isTheta none).differentiable _).comp t d).pow k)
    (pow_ne_zero _ (norm_pos_iff.1 ((exp_pos _).trans_le (lower_shift br a ht))))

theorem extend {n f} (hf : f ∈ (P.tower x).level n) (a : HomologyBasisIndex g → ℤ) : ∃ F : ℂ → ℂ,
    (∀ t, ‖t‖ ≤ exp (-b) → DifferentiableAt ℂ F t) ∧ ∀ᶠ t in 𝓝 0,
      T.point (γ t + X.period (e ∘ x) fun i => a i) f = F t ∧
      HasSum (fun m => e (((P.tower x).taylor ((P.tower x).deck (X.betti x e *ᵥ fun i => a i) f)).coeff m) * t ^ m) (F t) := by
  obtain ⟨k, φ, h, eq⟩ := T.exists_theta f hf
  refine ⟨_, fun t => diff_div br h.differentiable k a, ?_⟩
  filter_upwards [br.eq, T.hasSum ((P.tower x).deck (X.betti x e *ᵥ fun i => a i) f)] with t ht ⟨mem, sum⟩
  obtain ⟨mem', add⟩ := T.point_add a _ mem
  rw [ht, ← eq _ mem', add]
  exact ⟨rfl, sum⟩

theorem eventually_point {d δ} (G : (P.tower x).Generic d δ) (a : HomologyBasisIndex g → ℤ) : ∀ᶠ t in 𝓝 0,
    (γ t + X.period (e ∘ x) fun i => a i) ∈ T.curve ∧ T.point (γ t + X.period (e ∘ x) fun i => a i) (P.tower x).t = t := by
  filter_upwards [br.eq, T.hasSum (P.tower x).t] with t ht ⟨mem, sum⟩
  obtain ⟨mem', add⟩ := T.point_add a _ mem
  rw [ht, add, G.deck_t]
  refine ⟨mem', ?_⟩
  rw [G.taylor_t] at sum
  simpa using sum.unique (hasSum_single 1 fun m h => by simp [PowerSeries.coeff_X, h])

theorem taylor_le {d δ n} (gen : (P.tower x).Generic d δ) {G : Germs (Tors ℓ (HomologyBasisIndex g) n)} (F : (P.tower x).Frame d G)
    (u : Fin G.D → ℂ) {φ : EuclideanSpace ℂ (Fin g) → ℂ} (h : Differentiable ℂ φ) (a : HomologyBasisIndex g → ℤ) {β : ℝ}
    (bd : ∀ t, ‖t‖ ≤ exp (-b) →
      ‖φ (γ t + X.period (e ∘ x) fun i => a i) / T.θ none (γ t + X.period (e ∘ x) fun i => a i)‖ ≤ exp β) :
    ∀ᶠ j : ℕ in atTop, ∀ Θ : Fin G.D → Polynomial ℂ, (∀ z ∈ T.curve,
      ∑ i, (Θ i).eval (T.point z (P.tower x).t) * T.point z (F.f i) = (∑ i, u i * T.point z (F.f i)) * (φ z / T.θ none z) ^ j) →
      ∀ m : ℕ, ‖(G.taylor e Θ fun k => PadicInt.toZModPow n ((X.betti x e *ᵥ fun i => a i) k)).coeff m‖ ≤
        exp (j * (β + 1) + m * b) := by
  choose f df ev using fun i => extend br (F.mem i) a
  have du (t : ℂ) (ht : ‖t‖ ≤ exp (-b)) : DifferentiableAt ℂ (fun t => ∑ i, u i * f i t) t :=
    .fun_sum fun i _ => (df i t ht).const_mul _
  obtain ⟨M, hM⟩ := bounded du
  filter_upwards [(tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M] with j hj Θ eq m
  rw [exp_add]
  refine cauchy ?_ (fun t ht => (du t ht).fun_mul ((diff_div br h 1 a ht).fun_pow j)) (fun t ht => ?_) m
    (a := fun m => (G.taylor e Θ fun k => PadicInt.toZModPow n ((X.betti x e *ᵥ fun i => a i) k)).coeff m)
  · filter_upwards [eventually_all.2 ev, eventually_point br gen a] with t ev ⟨mem, pt⟩
    have eq := eq _ mem
    simp only [pt, fun i => (ev i).1] at eq
    rw [pow_one, ← eq]
    simp only [Germs.taylor, map_sum, Finset.sum_mul, F.eq]
    exact hasSum_sum fun i _ => Series.hasSum_mul _ (by simpa only [PowerSeries.coeff_map] using (ev i).2)
  · rw [norm_mul, norm_pow, pow_one, mul_add_one, add_comm (_ * β), exp_add, exp_nat_mul]
    gcongr
    exacts [(hM t ht).trans hj, bd t ht]

end

theorem infiniteRadius (S : P.Standard) (Br : Branches P) : P.InfiniteRadius := by
  obtain ⟨C, met⟩ := Peak.Metric.metrics S
  obtain ⟨C', Br⟩ := Br C
  refine ⟨C', fun x hx v hv f => ?_⟩
  obtain ⟨-, e, he⟩ | ⟨h, -⟩ := v.spec
  swap; exact (h.out.ne_zero hv).elim
  obtain ⟨T, cmp⟩ := met x v e hx he
  obtain ⟨γ, br⟩ := Br x v e T hx he cmp
  obtain ⟨n, hf⟩ := (S.generic hx).exists_level f
  obtain ⟨F, dF, ev⟩ := extend br hf 0
  obtain ⟨M, hM⟩ := bounded dF
  rw [show (fun i => ((0 : HomologyBasisIndex g → ℤ) i : ℤ_[ℓ])) = 0 from funext fun _ => Int.cast_zero, mulVec_zero,
    (S.generic hx).deck_zero] at ev
  exact ⟨M, fun m => (he _).trans_le (cauchy (ev.mono fun _ h => h.2) dF hM m)⟩

theorem hasPeaks (S : P.Standard) (Br : Branches P) (bas : X.Basic) (Cr : ∀ x, P.In x → Cramer (P.tower x) P.d) :
    P.HasPeaks := by
  obtain ⟨C₁, met⟩ := Peak.Metric.metrics S
  obtain ⟨C₂, Br⟩ := Br C₁
  obtain ⟨C₃, low⟩ := Peak.Metric.lower S
  obtain ⟨K, -, Po⟩ := poincare g
  obtain ⟨K', hK⟩ := exists_nat_ge K
  refine ⟨2 * C₁ + 4 * C₂ + 2 * C₃ + K' + 10 + 1, fun k hk C hC x v e n G A B c hx he F hA hB c2 hc skew hN => ?_⟩
  have h0 := Peak.Metric.height_nonneg (P.coord x) v
  have c0 : 0 < c := by linarith
  have gen := S.generic hx
  obtain ⟨T, cmp⟩ := met x v e hx he
  obtain ⟨γ, br⟩ := Br x v e T hx he cmp
  replace low := low x v e T _ hx he cmp
  have big : ((2 * C₁ + 4 * C₂ + 2 * C₃ + K' + 10 : ℕ) : ℝ) * c ≤ c ^ k := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) hk)
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ two_pos.le c2 _)) c0.le
    exact_mod_cast Nat.lt_two_pow_self.le
  have C2 : 2 ≤ C := le_trans (by norm_cast; omega) hC
  have bd (C : ℕ) : 0 ≤ C * (localHeight (P.coord x) v + 1) ∧ C * (localHeight (P.coord x) v + 1) ≤ C * (2 * c) :=
    ⟨by positivity, by gcongr; linarith⟩
  obtain ⟨p₁, u₁⟩ := bd C₁
  obtain ⟨p₂, u₂⟩ := bd C₂
  obtain ⟨p₃, u₃⟩ := bd C₃
  generalize C₁ * (localHeight (P.coord x) v + 1) = b₁ at *
  generalize C₂ * (localHeight (P.coord x) v + 1) = b₂ at *
  generalize C₃ * (localHeight (P.coord x) v + 1) = b₃ at *
  have K0 := K'.cast_nonneg (α := ℝ)
  have Kc : (K' : ℝ) ≤ K' * c := le_mul_of_one_le_right K0 (by linarith)
  replace big : b₁ + 2 * b₂ + b₃ + K' * c + 10 * c ≤ c ^ k := by push_cast at big; linarith
  generalize c ^ k = c' at *
  obtain ⟨χ₀, u, hχ, Cr⟩ := Cr x hx n G F e gen.t_mem
  choose z₀ mem₀ eq₀ using fun z => T.exists_point (χ₀ z) (hχ z).1
  obtain ⟨ψ, -, hψ⟩ := bas.principal (hx.1.map e)
  choose φ th peak decay using fun z => Po (X.period (e ∘ x)) (ℓ ^ n) A ψ hψ hA (fun a => calc
    K * ‖a‖ ≤ K' * (c * ‖X.period (e ∘ x) (intMat ℝ A *ᵥ a)‖) := mul_le_mul hK (skew a).1 (norm_nonneg _) K0
    _ ≤ _ := by rw [← mul_assoc]; gcongr; push_cast; linarith) (z₀ z)
  choose m co f pole alg using fun z => T.algebraic (th z)
  choose centre near using fun z => exists_centre B (X.period (e ∘ x)) hA (fun a => (skew a).1) n (z₀ z)
  choose lift hl using tors_surjective B (n := n)
  have main := Cr (fun z χ => ∑ i, co z i * χ (f z i)) (K' + b₁ + b₃) (by positivity)
    (fun z => ⟨_, _, _, pole z, fun _ => rfl⟩) (fun z => by
      simp only [eq₀, ← alg z _ (mem₀ z), norm_div]
      refine le_trans ?_ (div_le_div₀ (norm_nonneg _) (peak z) (norm_pos_iff.2 (T.θ_ne _ (mem₀ z))) ((cmp _).1 none))
      rw [← exp_sub, exp_le_exp]
      linarith) (fun z χ hχ le => by
      obtain ⟨w, mem, eq⟩ := T.exists_point χ hχ
      obtain ⟨a, ha⟩ := decay z w
      simp only [eq, ← alg z _ mem, norm_div] at le ⊢
      refine (div_le_div₀ (exp_pos _).le ha (exp_pos _) (low w mem le)).trans ?_
      rw [← exp_sub, exp_le_exp]
      linarith [norm_nonneg (w - z₀ z + X.period (e ∘ x) fun i => (ℓ ^ n : ℕ) * a i)])
  have tay (z : Fin G.D) (a : Tors ℓ (HomologyBasisIndex g) n) := taylor_le br gen F (u z) (th z).differentiable (A *ᵥ lift a)
    (β := c' - 1 - torsDist B a (centre z) / c') fun t ht => by
      obtain ⟨w, hw⟩ := decay z (γ t + X.period (e ∘ x) fun i => (A *ᵥ lift a) i)
      rw [norm_div]
      refine (div_le_div₀ (exp_pos _).le hw (exp_pos _) (lower_shift br _ ht)).trans ?_
      rw [← exp_sub, exp_le_exp]
      have near := near z (lift a) w
      rw [hl] at near
      rw [add_sub_assoc (γ t), add_assoc (γ t)]
      generalize ((X.period (e ∘ x) fun i => (A *ᵥ lift a) i) - z₀ z + X.period (e ∘ x) fun i => (ℓ ^ n : ℕ) * w i) = y at *
      have : torsDist B a (centre z) / c' ≤ ‖y‖ + 1 := by
        rw [div_le_iff₀' (by linarith), mul_add_one]
        exact near.trans (by gcongr <;> linarith)
      have tri := norm_sub_le (γ t + y) (γ t)
      rw [add_sub_cancel_left] at tri
      linarith [br.small t ht]
  refine ⟨e, he, ?_⟩
  filter_upwards [main, eventually_all.2 fun z => eventually_all.2 (tay z)] with j ⟨Θ, hΘ, ⟨m₀, det⟩, eq⟩ tay
  have le : K' + b₁ + b₃ + 10 ≤ c' := by linarith
  refine ⟨Θ, centre, fun z i => ⟨?_, fun m => ((hΘ z i).2 m).trans (by gcongr)⟩, ⟨m₀, le_trans (by gcongr) det⟩, fun z a m => ?_⟩
  · exact (Nat.cast_le.2 (hΘ z i).1).trans (by push_cast; gcongr)
  have ha : (fun k => PadicInt.toZModPow n ((X.betti x e *ᵥ fun i => (A *ᵥ lift a) i) k)) = a := by
    conv_rhs => rw [← hl a, tors_eq, hB, ← mulVec_mulVec]
    congr! 3
    ext i
    simp [mulVec, dotProduct]
  have := tay z a (Θ z) (fun w hw => by
    rw [alg z w hw]
    exact eq z ((T.point w).comp ((P.tower x).level n).val.toRingHom) fun c => T.point_const c w hw) m
  rw [ha] at this
  refine this.trans (exp_le_exp.2 ?_)
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left (show b₂ ≤ c' by linarith) (m.cast_nonneg (α := ℝ))]

end ShtukaTheory.Abelian.Peak.PeakedThetaConclusion
