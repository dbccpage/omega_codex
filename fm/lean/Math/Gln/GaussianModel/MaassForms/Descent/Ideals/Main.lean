import Gln.GaussianModel.MaassForms.Descent.Ideals.CompactParts

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places MeasureTheory Filter Topology Set

namespace Ideals
variable {G : HaarGroup} {k₀ R : Lin} [Tensor k₀] [Complete k₀] [Tensor R] {𝒯 : Tame G k₀ R} {α : Type} [Finite α] {K : Set G} {l : ℝ}

namespace Rational
variable {V : α → View 𝒯} {J : ∀ i, (V i).Ω.Place → ℝ} (r : Rational V J) (c : IsCompact K)
include r c

theorem restrict : Rational V fun i => ((V i).above K).indicator (J i) := (cuts_above c).2 r

theorem onOrbit (i) : (V i).OnOrbit (((V i).above K).indicator (J i)) :=
  (V i).onOrbit_of_rational ((r.restrict c).isRational i) c fun _ n => indicator_of_notMem n _

theorem setIntegral_eq {i j} (s : Scales (V i) (V j) l) : ∫ p in (V j).above K, J j p = l * ∫ p in (V i).above K, J i p := by
  simpa only [integral_indicator (View.isClosed_above _ c).measurableSet] using (r.restrict c).integral_eq s

end Rational

namespace View
variable (V : View 𝒯)

def frob (n : ℤ) : View 𝒯 := ⟨V.toScene, V.e, _, V.realises.frob n⟩

noncomputable def meet (A B : R.Sub Unit) : ℝ → V.Ω.Place → ℝ := quantile (sheaf (V.ρ A) ⊔ sheaf (V.ρ B))

theorem rational_meet (V : α → View 𝒯) {A B t} (h : 1 - rk (A ⊔ B) < t) : Rational V fun i => (V i).meet A B t :=
  .quantile ((tameSheaf V A).sup (tameSheaf V B)) fun i => ((V i).corank_sup₂ A B).trans_lt h

theorem meet_frob {n A B t} (s : Scales V (V.frob n) l) (q : 0 < l) (h : 1 - rk (A ⊔ B) < t) (c : IsCompact K) :
    (V.above K).indicator (V.meet (𝒯.frob.pow n A) (𝒯.frob.pow n B) t) =ᵐ[volume] l • (V.above K).indicator (V.meet A B t) :=
  have r := rational_meet (cond · V (V.frob n)) h
  OnOrbit.ae_eq (V := V) ((rational_meet (fun _ : Unit => V) (by rwa [← Hom.map_sup, Emb.rk_eq])).onOrbit c ()) ((r.onOrbit c true).mul q)
    fun _ k => ((r.restrict c).setIntegral_eq k (i := true) (j := false) s).trans (integral_const_mul ..).symm

theorem exists_meet_pos (h : G) : ∃ A B t, 1 - rk (A ⊔ B) < t ∧ ∃ U ∈ 𝓝 h, ∀ᵐ p, p ∈ V.above U → 0 < V.meet A B t p := by
  obtain ⟨B, n⟩ := V.realises.exists_moving
  obtain ⟨c, q, far⟩ := exists_le_dist V.W (mt V.W.neutral_iff.2 n)
  obtain ⟨A, b, l, u⟩ : ∃ (A : R.Sub Unit) (b : k₀.Sub Unit), dist (V.v.val (V.pt h) (V.ρ A)) (V.ρ (𝒯.const b)) < c / 2 ∧ c ≤ dist (V.ρ A) (V.ρ (𝒯.const b)) := by
    have := V.neBot
    obtain ⟨g, l⟩ := ((V.tendsto_value B).eventually_lt_const (half_pos q)).exists
    refine ⟨𝒯.tr (g * h⁻¹) B, 𝒯.value B g, by simpa [val_tr], (far _ (V.neutral (𝒯.value B g))).trans_eq ?_⟩
    rw [← (V.v.tr (V.e.symm (g * h⁻¹))).dist_eq (V.W.field _) (V.W.field _), tr_eq]
    exact congrArg _ (V.v.val_const _ (V.W.neutral_iff.1 (V.neutral _)))
  refine ⟨A, 𝒯.const b, 1 - rk (A ⊔ 𝒯.const b) + c / 4, by linarith, _, V.eventually_dist_lt l, ?_⟩
  filter_upwards [ae_lt_quantile_iff (sheaf (V.ρ A) ⊔ sheaf (V.ρ (𝒯.const b))), ae_tail_zero (sheaf (V.ρ A) ⊔ sheaf (V.ρ (𝒯.const b)))] with p e z m
  obtain ⟨g, m, k⟩ := V.mem_above.1 m
  have := V.corank_sup₂ A (𝒯.const b)
  exact (e _ (by linarith) 0 le_rfl).2 (by linarith [m p k, share_sub_cork_eq_dist_sub_dist_val (V.finiteHeight_rho A) (V.finiteHeight_rho (𝒯.const b)) p])

theorem exists_scales [Counting] [IsRich k₀] : ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 0) ∧ ∀ n : ℕ, 0 < l n ∧ Scales V (V.frob (-n)) (l n) := by
  choose l q s using fun n : ℕ => Counting.scale V.realises.tame (V.realises.frob (-n)).tame
  obtain ⟨A, m⟩ := V.realises.exists_moving
  obtain ⟨C, h⟩ := V.realises.tame.ht_le A
  have o := (ht_nonneg (V.finiteHeight_rho A)).lt_of_ne' fun z => m ⟨V.finiteHeight_rho A, z⟩
  refine ⟨l, squeeze_zero (fun n => (q n).le) (fun n => (le_div_iff₀ o).2 ((s n _ A).ge.trans (h _))) ?_, fun n => ⟨q n, s n⟩⟩
  simpa using ((tendsto_pow_atTop_atTop_of_one_lt 𝒯.frob.one_lt).inv_tendsto_atTop.const_mul C).div_const _

end View

variable {V : α → View 𝒯} {J : ∀ i, (V i).Ω.Place → ℝ} {ψ : Profile G} {ε : ℝ}

theorem exists_divisible {l : ℕ → ℝ} (q : ∀ n, 0 < l n) (s : ∀ i (n : ℕ), Scales (V i) ((V i).frob (-n)) (l n)) (c : IsCompact K) (o) :
    ∃ J, Rational V J ∧ (∀ n, Rational V (l n • J)) ∧ ∀ᵐ p, p ∈ (V o).above K → 0 < J o p := by
  simp only [View.mem_above, forall_exists_index, and_imp]
  refine c.induction_on ⟨0, .zero, by simp [Rational.zero]⟩ (fun _ _ l ⟨J, a, b, c⟩ => ⟨J, a, b, c.mono fun _ c g m => c g (l m)⟩)
    (fun _ _ ⟨J, a, b, c⟩ ⟨J', a', b', c'⟩ => ⟨_, a.add a', fun n => smul_add (l n) J J' ▸ (b n).add (b' n), ?_⟩) fun h _ => ?_
  · filter_upwards [c, c', (a.isIdeal o).2, (a'.isIdeal o).2] with p c c' n n' g m k
    exact m.elim (fun m => add_pos_of_pos_of_nonneg (c g m k) n') fun m => add_pos_of_nonneg_of_pos n (c' g m k)
  obtain ⟨A, B, t, u, U, m, pos⟩ := (V o).exists_meet_pos h
  refine ⟨_, inter_mem_nhdsWithin K m, _, (View.rational_meet V u).restrict c, fun n => ?_, pos.mono fun p pos g m k => ?_⟩
  · exact ((View.rational_meet V (by rwa [← Hom.map_sup, Emb.rk_eq])).restrict c).congr fun i => (V i).meet_frob (s i n) (q n) u c
  · rw [indicator_of_mem ((V o).mem_above.2 ⟨g, m.1, k⟩)]; exact pos ((V o).mem_above.2 ⟨g, m.2, k⟩)

theorem exists_fill {o} (h : (V o).OnOrbit (J o)) (thin : ∃ᶠ l : ℝ in 𝓝 0, 0 < l ∧ Rational V (l • J)) (pos : ∀ᵐ p, (V o).ord ψ p = 0 ∨ 0 < J o p)
    (q : 0 < ε) : ∃ I, Rational V I ∧ ∫ p, |(V o).ord ψ p - I o p| ≤ 3 * ε := by
  obtain ⟨K, c, s⟩ := (V o).exists_support ψ
  obtain ⟨M, h₁⟩ := exists_multiple ((V o).isIdeal ψ).1 ((V o).isIdeal ψ).2 h.integrable h.nonneg pos q
  obtain ⟨φ, h₂⟩ := h.near (ε / (M + 2)) (by positivity)
  obtain ⟨l, ⟨pl, r⟩, l1, h₃⟩ := (thin.and_eventually ((eventually_le_nhds one_pos).and
    (((continuous_mul_const (∫ p, J o p)).tendsto' 0 0 (by simp)).eventually_le_const q))).exists
  have (N : ℕ) : ∃ I, Rational V I ∧ ∀ᵐ p, ∃ t ∈ Icc 0 (N * l), I o p = t * J o p ∧ t * (V o).ord φ p ≤ (V o).ord ψ p ∧
      (t = N * l ∨ (V o).ord ψ p ≤ (t + l) * (V o).ord φ p) := by
    induction N with
    | zero => exact ⟨0, .zero, ((V o).isIdeal ψ).2.mono fun p n => ⟨0, by simpa using n⟩⟩
    | succ N ih =>
      obtain ⟨I, a, b⟩ := ih
      obtain ⟨K', c', e⟩ := (V o).exists_part c (((N + 1) * l) • φ) ψ
      refine ⟨_, a.add (r.restrict c'), ?_⟩
      filter_upwards [b, e, s, (V o).ord_smul (c := (N + 1) * l) (by positivity) φ, ((V o).isIdeal φ).2] with p ⟨t, ⟨t0, t1⟩, b, u, v⟩ e s m (n : 0 ≤ (V o).ord φ p)
      rw [m] at e; push_cast
      by_cases k : p ∈ (V o).above K'
      · exact ⟨t + l, ⟨by linarith, by linarith⟩, by simp [k, b, add_mul], by nlinarith [(e.1 k).2], v.imp (fun _ => by linarith) fun _ => by nlinarith⟩
      · refine ⟨t, ⟨t0, by linarith⟩, by simp [k, b], u, .inr (v.elim (fun v => s.elim (fun z => z ▸ by positivity) fun m => ?_) id)⟩
        exact le_of_not_ge fun l => k (e.2 ⟨m, by rwa [add_one_mul, ← v]⟩)
  obtain ⟨I, a, b⟩ := this ⌈M / l⌉₊
  have low := (div_le_iff₀ pl).1 (Nat.le_ceil (M / l))
  have high : ⌈M / l⌉₊ * l ≤ M + l := by grw [(Nat.ceil_lt_add_one (by positivity)).le, add_one_mul, div_mul_cancel₀ _ pl.ne']
  have i₁ := (((V o).isIdeal ψ).1.sub (h.integrable.const_mul M)).pos_part
  have i₂ := (h.integrable.sub ((V o).isIdeal φ).1).abs.const_mul (M + 2)
  have i₃ := h.integrable.const_mul l
  refine ⟨I, a, (integral_mono_ae (((V o).isIdeal ψ).1.sub (a.isIdeal o).1).abs ((i₁.add i₂).add i₃) ?_).trans ?_⟩
  · filter_upwards [b, h.nonneg] with p ⟨t, ⟨t0, t1⟩, b, u, v⟩ (n : 0 ≤ J o p)
    have k {t : ℝ} (a : 0 ≤ t) (b : t ≤ M + 2) : |t * (J o p - (V o).ord φ p)| ≤ (M + 2) * |J o p - (V o).ord φ p| := by rw [abs_mul, abs_of_nonneg a]; gcongr
    have k₁ := abs_le.1 (k t0 (by linarith))
    have k₂ := abs_le.1 (k (add_nonneg t0 pl.le) (by linarith))
    have := le_max_left ((V o).ord ψ p - M * J o p) 0; have := le_max_right ((V o).ord ψ p - M * J o p) 0; have := mul_nonneg pl.le n
    simp only [Pi.add_apply, Pi.sub_apply, b, abs_sub_le_iff]
    exact ⟨v.elim (fun v => by linarith [mul_le_mul_of_nonneg_right (low.trans v.ge) n]) fun _ => by linarith, by linarith⟩
  · rw [integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂, integral_const_mul, integral_const_mul]
    rw [le_div_iff₀' (by positivity)] at h₂
    simp only [Pi.sub_apply]; linarith

theorem rational_ord [Counting] [IsRich k₀] {ψ : α → Profile G} {l : α → ℝ} (o) (s : ∀ i, Scales (V o) (V i) (l i))
    (e : ∀ i K, IsCompact K → ∫ p in (V i).above K, (V i).ord (ψ i) p = l i * ∫ p in (V o).above K, (V o).ord (ψ o) p) :
    Rational V fun i => (V i).ord (ψ i) := by
  obtain ⟨K, c, z⟩ := (V o).exists_support (ψ o)
  obtain ⟨u, t, f⟩ := (V o).exists_scales
  obtain ⟨J, r, d, pos⟩ := exists_divisible (V := V) (fun n => (f n).1)
    (fun i n ι _ A => (s i ι _).trans (by rw [s i ι A, mul_left_comm]; exact congrArg _ ((f n).2 ι A))) c o
  refine .of_near (fun i => (V i).isIdeal _) fun ε q => ?_
  obtain ⟨δ, pδ, small⟩ := (eventually_all.2 fun i =>
    (Continuous.tendsto' (f := fun δ : ℝ => 2 * (|l i| * (3 * δ))) (by fun_prop) 0 0 (by simp)).eventually_le_const q).exists_gt
  obtain ⟨I, a, b⟩ := exists_fill (J := fun i => ((V i).above K).indicator (J i)) (ψ := ψ o) (r.onOrbit c o)
    (t.frequently (.of_forall fun n => ⟨(f n).1, ((d n).restrict c).congr fun i => .of_forall (indicator_const_smul_apply _ (u n) (J i))⟩))
    (by filter_upwards [z, pos] with p z pos using z.imp_right fun m => by simpa [m] using pos) pδ
  refine ⟨_, a.restrict c, fun i => (((V i).onOrbit_ord _).integral_abs_le (a.onOrbit c i) fun K' k => ?_).trans (small i)⟩
  have i₁ := ((V o).isIdeal (ψ o)).1; have i₂ := ((a.restrict c).isIdeal o).1
  rw [e i K' k, (a.restrict c).setIntegral_eq k (s i), ← mul_sub, abs_mul, ← integral_sub i₁.restrict i₂.restrict]
  gcongr
  refine abs_integral_le_integral_abs.trans ((setIntegral_le_integral (i₁.sub i₂).abs (.of_forall fun _ => abs_nonneg _)).trans
    ((integral_mono_ae (i₁.sub i₂).abs (i₁.sub (a.isIdeal o).1).abs (z.mono fun p z => ?_)).trans b))
  by_cases m : p ∈ (V o).above K
  · simp [m]
  · simp [m, z.resolve_right m]

theorem setIntegral_profile (e : G ≃ₜ* G) {t : ℝ} (p : 0 < t) (ψ : Profile G) (s : Set G) :
    ∫ g in e ⁻¹' s, (HaarGroup.Level.ofEquiv e t p).profile ψ g = (HaarGroup.Level.ofEquiv e t p).scale * ∫ g in s, ψ g := by
  have (ψ : Profile G) (s : Set G) : ∫ g in e ⁻¹' s, (HaarGroup.Level.ofEquiv e t p).profile ψ g = t * (volume.map e).haarScalarFactor volume * ∫ g in s, ψ g := by
    have := MeasurableEmbedding.setIntegral_map (μ := volume) (f := e) e.toHomeomorph.measurableEmbedding ψ s
    rw [(volume.map e).isMulLeftInvariant_eq_smul volume] at this
    simp [integral_const_mul, ← this, mul_assoc, NNReal.smul_def]
  obtain ⟨φ, m⟩ := exists_profile_mass G zero_le_one
  rw [this]; congr
  simpa only [preimage_univ, Measure.restrict_univ, ← Divisor.mass_eq_integral, HaarGroup.Level.mass_profile, m, mul_one] using (this φ univ).symm

end Ideals
open Maass.Descent.Ideals

instance [Counting] : RationalDivisors where
  rational h ψ := (rational_ord (V := fun _ : Unit => ⟨_, _, _, h⟩) (ψ := fun _ => ψ) (l := 1) () (by simp [Scales]) (by simp)).isRational ()
  agree {G _ _ _ _ _ _ 𝒯 S S' e ρ ρ' t} p h h' s ψ := by
    let V : View 𝒯 := ⟨_, _, _, h⟩; let V' : View 𝒯 := ⟨_, _, _, h'⟩; let L := HaarGroup.Level.ofEquiv e t p
    refine Rational.matches' (V := (cond · V V')) (i := true) (j := false) (J := fun b => (cond b V V').ord (cond b ψ (L.profile ψ))) s
      (rational_ord (l := (cond · 1 L.scale)) true (Bool.rec s fun _ _ _ => (one_mul _).symm) (Bool.rec (fun K c => ?_) fun _ _ => (one_mul _).symm))
    refine (V'.setIntegral_above _ c).trans ((setIntegral_profile e p ψ _).trans (congrArg _ (.trans ?_ (V.setIntegral_above ψ c).symm)))
    congr 2
    exact Set.ext fun g => exists_congr fun k => and_congr_right' ⟨V'.pt_eq V, V.pt_eq V'⟩

end Maass.Descent
