import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex Filter Topology MvPolynomial
open AppellHumbert₂ (E Period lat Theta Principal fac)

namespace TorsionPointContinuity

section
variable {ι : Type} {U : Filter ℕ}

theorem same_symm {P Q : ι → ℂ} (h : Same P Q) : Same Q P := by
  obtain ⟨h0, c, rfl⟩ := h
  have hc : c ≠ 0 := by
    rintro rfl
    exact h0 (zero_smul _ _)
  refine ⟨?_, c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  rintro rfl
  exact h0 (smul_zero _)

def Lim (U : Filter ℕ) (P : ℕ → ι → ℂ) (Q : ι → ℂ) : Prop := ∃ c : ℕ → ℂ, Tendsto (fun k => c k • P k) U (𝓝 Q)

theorem Lim.right {P : ℕ → ι → ℂ} {Q Q' : ι → ℂ} (h : Lim U P Q) (hQ : Same Q' Q) : Lim U P Q' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨-, s, rfl⟩ := hQ
  exact ⟨fun k => s * c k, by simpa only [mul_smul] using hc.const_smul s⟩

theorem Lim.left {P P' : ℕ → ι → ℂ} {Q : ι → ℂ} (h : Lim U P Q) (hP : ∀ k, Same (P k) (P' k)) : Lim U P' Q := by
  obtain ⟨c, hc⟩ := h
  choose s hs using fun k => (hP k).2
  exact ⟨fun k => c k * s k, by simpa only [mul_smul, ← hs] using hc⟩

theorem Lim.unique [U.NeBot] {P : ℕ → ι → ℂ} {Q Q' : ι → ℂ} (h : Lim U P Q) (h' : Lim U P Q') (hQ : Q ≠ 0) (hQ' : Q' ≠ 0) :
    Same Q Q' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hQ'
  have hi : Q' i ≠ 0 := hi
  refine ⟨hQ, Q i / Q' i, funext fun j => ?_⟩
  have h1 := (tendsto_pi_nhds.1 hc j).mul (tendsto_pi_nhds.1 hc' i)
  have h2 := (tendsto_pi_nhds.1 hc i).mul (tendsto_pi_nhds.1 hc' j)
  have h3 : Q j * Q' i = Q i * Q' j := by
    refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h3, mul_div_cancel_right₀ _ hi]

theorem exists_lim [Fintype ι] (U : Ultrafilter ℕ) (P : ℕ → ι → ℂ) (hP : ∀ᶠ k in U, P k ≠ 0) :
    ∃ Q ≠ 0, Tendsto (fun k => (‖P k‖ : ℂ)⁻¹ • P k) U (𝓝 Q) := by
  obtain ⟨Q, hQ, h⟩ := (isCompact_sphere (0 : ι → ℂ) 1).ultrafilter_le_nhds (U.map fun k => (‖P k‖ : ℂ)⁻¹ • P k) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [hP] with k hk
    have := norm_ne_zero_iff.2 hk
    simp [norm_smul, this])
  refine ⟨Q, ?_, h⟩
  rintro rfl
  simp at hQ

theorem tendsto_aeval {x : ℕ → ι → ℂ} {y : ι → ℂ} (hx : Tendsto x U (𝓝 y)) (G : MvPolynomial ι ℚ) :
    Tendsto (fun k => aeval (x k) G) U (𝓝 (aeval y G)) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact tendsto_const_nhds
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (tendsto_pi_nhds.1 hx i)

theorem secant [Fintype ι] {x x' : ℕ → ι → ℂ} {s : ℕ → ℂ} {y u : ι → ℂ} (hx : Tendsto x U (𝓝 y)) (hx' : Tendsto x' U (𝓝 y))
    (hv : Tendsto (fun k => s k • (x k - x' k)) U (𝓝 u)) (G : MvPolynomial ι ℚ) :
    Tendsto (fun k => s k * (aeval (x k) G - aeval (x' k) G)) U (𝓝 (∑ i, aeval y (pderiv i G) * u i)) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simpa using tendsto_const_nhds
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact (hp.add hq).congr fun k => by ring
  | mul_X p i hp =>
    have h := (hp.mul (tendsto_pi_nhds.1 hx i)).add ((tendsto_aeval hx' p).mul (tendsto_pi_nhds.1 hv i))
    have e : ∑ j, aeval y (pderiv j (p * X i)) * u j = (∑ j, aeval y (pderiv j p) * u j) * y i + aeval y p * u i := by
      simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [pderiv_X_of_ne hj.symm]
        · simp
    rw [e]
    refine h.congr fun k => ?_
    simp only [map_mul, aeval_X, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

theorem eval_smul {e : ℕ} {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous e) (c : ℂ) (x : ι → ℂ) :
    eval (c • x) Q = c ^ e * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hQ.degree_eq_sum_deg_support hs]
  ring

theorem tendsto_spec {m n : ℕ} {x : ℕ → Fin m → ℂ} {y : Fin m → ℂ} {P : ℕ → Fin (n + 1) → ℂ} {Q : Fin (n + 1) → ℂ}
    (hx : Tendsto x U (𝓝 y)) (hP : Tendsto P U (𝓝 Q)) (G : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℚ)) :
    Tendsto (fun k => eval (P k) (spec (x k) G)) U (𝓝 (eval Q (spec y G))) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp only [map_C, eval_C]; exact tendsto_aeval hx a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, map_X, eval_X]; exact hp.mul (tendsto_pi_nhds.1 hP i)

theorem select [Fintype ι] {β : Type} [Nonempty β] (f : ℕ → β → ι → ℂ) (Q : ι → ℂ)
    (h : ∀ U : Ultrafilter ℕ, ↑U ≤ (atTop : Filter ℕ) → ∃ b : ℕ → β, Tendsto (fun k => f k (b k)) U (𝓝 Q)) :
    ∃ b : ℕ → β, Tendsto (fun k => f k (b k)) atTop (𝓝 Q) := by
  have h1 : Tendsto (fun k => Metric.infDist Q (Set.range (f k))) atTop (𝓝 0) := by
    refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
    obtain ⟨b, hb⟩ := h U hU
    refine squeeze_zero (fun _ => Metric.infDist_nonneg) (fun k => ?_) (tendsto_iff_dist_tendsto_zero.1 hb)
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem ⟨_, rfl⟩
  have h2 : ∀ k : ℕ, ∃ b, dist (f k b) Q ≤ Metric.infDist Q (Set.range (f k)) + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := (Metric.infDist_lt_iff (x := Q) (Set.range_nonempty (f k))).1
      (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := k)))
    exact ⟨b, by rw [dist_comm]; exact hb.le⟩
  choose b hb using h2
  refine ⟨b, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hb ?_)⟩
  simpa using h1.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
end

variable {g n d : ℕ}

theorem same_of_int (F : Frame g n d) {a b : HomologyBasisIndex g → ℝ} (h : ∀ i, ∃ k : ℤ, a i - b i = k) :
    Same (F.θ (F.Ω a)) (F.θ (F.Ω b)) := by
  choose k hk using h
  have e : F.Ω a = F.Ω b + lat F.Ω k := by
    rw [lat, ← map_add]
    congr 1
    funext i
    rw [Pi.add_apply, ← hk i]
    ring
  refine ⟨F.ne _, F.χ k * fac ((d : ℂ) • 1) (lat F.Ω k) (F.Ω b), funext fun i => ?_⟩
  rw [e]
  exact (F.theta i).shift k _

theorem int_iff {N : ℕ} (hN : N ≠ 0) (a b : ℤ) : (∃ k : ℤ, (a : ℝ) / N - b / N = k) ↔ (a : ZMod N) = b := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [eq_comm (a := (a : ZMod N)), ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine exists_congr fun k => ?_
  rw [← sub_div, div_eq_iff hN', mul_comm]
  exact_mod_cast Iff.rfl

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} {Φ : Frames X d} {U : Ultrafilter ℕ} {z : ℕ → Pts X} {y : Pts X}

variable (Φ U z y) in
def R (a u : HomologyBasisIndex g → ℝ) : Prop := Lim U (fun k => (Φ.fr (z k)).θ ((Φ.fr (z k)).Ω a)) ((Φ.fr y).θ ((Φ.fr y).Ω u))

theorem R.unique {a u u' : HomologyBasisIndex g → ℝ} (h : R Φ U z y a u) (h' : R Φ U z y a u') (i) : ∃ k : ℤ, u i - u' i = k :=
  (Φ.fr y).inj _ _ (Lim.unique h h' ((Φ.fr y).ne _) ((Φ.fr y).ne _)) i

theorem R.right {a u u' : HomologyBasisIndex g → ℝ} (h : R Φ U z y a u) (h' : ∀ i, ∃ k : ℤ, u' i - u i = k) : R Φ U z y a u' :=
  Lim.right h (same_of_int _ h')

theorem R.left {a a' u : HomologyBasisIndex g → ℝ} (h : R Φ U z y a u) (h' : ∀ i, ∃ k : ℤ, a i - a' i = k) : R Φ U z y a' u :=
  Lim.left h fun _ => same_of_int _ h'

theorem exists_add (hΦ : AddClosed Φ) (hz : Tendsto z U (𝓝 y)) (a b : HomologyBasisIndex g → ℝ) :
    ∃ u v, R Φ U z y a u ∧ R Φ U z y b v ∧ R Φ U z y (a + b) (u + v) := by
  let P : Fin 3 → ℕ → Fin (X.n + 1) → ℂ := fun i k => (Φ.fr (z k)).θ ((Φ.fr (z k)).Ω (![a, b, a + b] i))
  have hP : ∀ i k, P i k ≠ 0 := fun i k => (Φ.fr (z k)).ne _
  choose Q hQ hl using fun i => exists_lim U (P i) (.of_forall (hP i))
  have hs : ∀ i k, Same ((‖P i k‖ : ℂ)⁻¹ • P i k) (P i k) := fun i k =>
    ⟨smul_ne_zero (inv_ne_zero (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hP i k)))) (hP i k), _, rfl⟩
  have hm : (y.1, Q) ∈ closure (graph Φ) := by
    refine mem_closure_of_tendsto (f := fun k => ((z k).1, fun i => (‖P i k‖ : ℂ)⁻¹ • P i k)) (b := (U : Filter ℕ))
      (((continuous_subtype_val.tendsto y).comp hz).prodMk_nhds (tendsto_pi_nhds.2 hl)) (.of_forall fun k => ?_)
    refine ⟨z k, (Φ.fr (z k)).Ω a, (Φ.fr (z k)).Ω b, rfl, hs 0 k, hs 1 k, ?_⟩
    rw [← map_add]
    exact hs 2 k
  obtain ⟨y', u, v, hy, h0, h1, h2⟩ := hΦ _ hm hQ
  obtain rfl : y = y' := Subtype.ext hy
  obtain ⟨u, rfl⟩ := (Φ.fr y).Ω.surjective u
  obtain ⟨v, rfl⟩ := (Φ.fr y).Ω.surjective v
  rw [← map_add] at h2
  exact ⟨u, v, Lim.right ⟨_, hl 0⟩ (same_symm h0), Lim.right ⟨_, hl 1⟩ (same_symm h1), Lim.right ⟨_, hl 2⟩ (same_symm h2)⟩

theorem R.add (hΦ : AddClosed Φ) (hz : Tendsto z U (𝓝 y)) {a b u v : HomologyBasisIndex g → ℝ} (h : R Φ U z y a u) (h' : R Φ U z y b v) :
    R Φ U z y (a + b) (u + v) := by
  obtain ⟨u', v', hu, hv, huv⟩ := exists_add hΦ hz a b
  refine huv.right fun i => ?_
  obtain ⟨k, hk⟩ := h.unique hu i
  obtain ⟨l, hl⟩ := h'.unique hv i
  refine ⟨k + l, ?_⟩
  simp only [Pi.add_apply, Int.cast_add, ← hk, ← hl]
  ring

theorem R.nsmul (hΦ : AddClosed Φ) (hz : Tendsto z U (𝓝 y)) {a u : HomologyBasisIndex g → ℝ} (h : R Φ U z y a u) (m : ℕ) :
    R Φ U z y ((m + 1) • a) ((m + 1) • u) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [succ_nsmul a, succ_nsmul u]
    exact ih.add hΦ hz h

theorem exists_tors (hΦ : AddClosed Φ) (hz : Tendsto z U (𝓝 y)) {N : ℕ} (hN : N ≠ 0) (a : HomologyBasisIndex g → ℤ) :
    ∃ c : HomologyBasisIndex g → ℤ, R Φ U z y (fun i => a i / N) fun i => c i / N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  obtain ⟨u, -, hu, -⟩ := exists_add hΦ hz (fun i => a i / N) 0
  have h := ((hu.nsmul hΦ hz N).left (a' := fun i => a i / N) fun i => ⟨a i, by
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring⟩).unique hu
  choose c hc using h
  refine ⟨c, ?_⟩
  have e : (fun i => (c i : ℝ) / N) = u := funext fun i => by
    rw [← hc i]
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [e]
  exact hu

theorem tendsto_w {N : ℕ} (T : Torsion Φ N) (hz : Tendsto z U (𝓝 y)) {a c : HomologyBasisIndex g → ℤ}
    (h : R Φ U z y (fun i => a i / N) fun i => c i / N) : Tendsto (fun k => T.w (z k) a) U (𝓝 (T.w y c)) := by
  obtain ⟨s, hs⟩ := h
  have hs : Tendsto (fun k => s k • (Φ.fr (z k)).tors N a) U (𝓝 ((Φ.fr y).tors N c)) := hs
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (show (Φ.fr y).tors N c ≠ 0 from (Φ.fr y).ne _)
  have hi : (Φ.fr y).tors N c i ≠ 0 := hi
  refine tendsto_pi_nhds.2 fun r => ?_
  obtain ⟨e, G, hG, hw⟩ := T.ofPoint r i
  have h1 := (tendsto_pi_nhds.1 hs i).pow e
  have h2 := (tendsto_spec ((continuous_subtype_val.tendsto y).comp hz) hs G).div h1 (pow_ne_zero e hi)
  rw [← hw, mul_div_cancel_right₀ _ (pow_ne_zero e hi)] at h2
  refine h2.congr' ?_
  filter_upwards [h1.eventually_ne (pow_ne_zero e hi)] with k hk
  rw [Pi.div_apply, div_eq_iff hk, eval_smul (hG.map _)]
  have := hw (z k) a
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← this]
  ring

theorem inj {N : ℕ} (T : Torsion Φ N) (hz : Tendsto z U (𝓝 y)) {a b c : HomologyBasisIndex g → ℤ}
    (ha : R Φ U z y (fun i => a i / N) fun i => c i / N) (hb : R Φ U z y (fun i => b i / N) fun i => c i / N) (i) :
    ∃ k : ℤ, (a i : ℝ) / N - b i / N = k := by
  have hz' := tendsto_pi_nhds.1 ((continuous_subtype_val.tendsto y).comp hz)
  have key : ∀ {a : HomologyBasisIndex g → ℤ}, (R Φ U z y (fun i => a i / N) fun i => c i / N) →
      Tendsto (fun k => Sum.elim (z k).1 (T.w (z k) a)) U (𝓝 (Sum.elim y.1 (T.w y c))) := fun h =>
    tendsto_pi_nhds.2 fun r => match r with
      | .inl r => hz' r
      | .inr r => tendsto_pi_nhds.1 (tendsto_w T hz h) r
  have h1 : ∃ k, T.w (z k) a = T.w (z k) b := by
    by_contra hne
    obtain ⟨v, hv, hl⟩ := exists_lim U (fun k => T.w (z k) a - T.w (z k) b)
      (.of_forall fun k hk => hne ⟨k, sub_eq_zero.1 hk⟩)
    refine hv (T.unram y c v fun G hG => ?_)
    have h2 := secant (s := fun k => (‖T.w (z k) a - T.w (z k) b‖ : ℂ)⁻¹) (u := Sum.elim 0 v) (key ha) (key hb)
      (tendsto_pi_nhds.2 fun r => match r with
        | .inl r => by simp
        | .inr r => tendsto_pi_nhds.1 hl r) G
    simp only [T.mem _ _ G hG, sub_self, mul_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      Finset.sum_const_zero, zero_add] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  obtain ⟨k, hk⟩ := h1
  obtain ⟨r, p, hp⟩ := T.toPoint
  obtain ⟨hpa, j, l, hj⟩ := hp (z k) a
  have hpb := (hp (z k) b).1 j
  rw [← hk] at hpb
  obtain ⟨-, s, hs⟩ := same_symm ⟨fun h => hj (congrFun h l), hpa j⟩
  obtain ⟨t, ht⟩ := hpb
  rw [ht, smul_smul] at hs
  exact (Φ.fr (z k)).inj _ _ ⟨(Φ.fr (z k)).ne _, _, hs⟩ i

theorem surj (hΦ : AddClosed Φ) {N : ℕ} (hN : N ≠ 0) (T : Torsion Φ N) (hz : Tendsto z U (𝓝 y)) (c : HomologyBasisIndex g → ℤ) :
    ∃ a : HomologyBasisIndex g → ℤ, R Φ U z y (fun i => a i / N) fun i => c i / N := by
  have : NeZero N := ⟨hN⟩
  choose f hf using exists_tors hΦ hz hN
  choose σ hσ using ZMod.intCast_surjective (n := N)
  let φ : (HomologyBasisIndex g → ZMod N) → HomologyBasisIndex g → ZMod N := fun β i => f (σ ∘ β) i
  have hφ : Function.Injective φ := fun β β' h => funext fun i => by
    have := (int_iff hN _ _).1 (inj T hz (hf (σ ∘ β))
      ((hf (σ ∘ β')).right fun j => (int_iff hN _ _).2 (congrFun h j)) i)
    simpa only [Function.comp_apply, hσ] using this
  obtain ⟨β, hβ⟩ := Finite.surjective_of_injective hφ fun i => c i
  exact ⟨σ ∘ β, (hf _).right fun j => (int_iff hN _ _).2 (congrFun hβ j).symm⟩

end TorsionPointContinuity

theorem torsion : AppellHumbertInputs → StTorsion := by
  intro _ ℓ hℓ g d X M z y j a hz
  obtain ⟨b, hb⟩ := TorsionPointContinuity.select (fun k (q : (HomologyBasisIndex g → ℤ) × ℂ) => q.2 • (M.fr (z k)).tors (ℓ ^ j) q.1)
    ((M.fr y).tors (ℓ ^ j) a) fun U hU => by
      obtain ⟨b, s, hs⟩ := TorsionPointContinuity.surj M.add (pow_ne_zero j hℓ.out.ne_zero) (M.tor j) (hz.mono_left hU) a
      exact ⟨fun k => (b, s k), hs⟩
  exact ⟨fun k => (b k).1, (M.fr y).ne _, fun k => (b k).2, hb⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily
