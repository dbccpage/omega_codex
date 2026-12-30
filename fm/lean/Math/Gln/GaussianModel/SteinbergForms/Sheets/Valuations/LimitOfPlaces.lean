import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.SoundPlace
import Gln.GaussianModel.MaassForms.Reduction.Valuation.Scale
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Main

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (Numbers Sound ord likely_sound)
variable {L Ω : Lin} [World L] [Tensor Ω] [ValuedField Ω] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  {I ι κ : Type} [Finite ι] [Finite κ] {x : PartialFieldEmb N.field Ω} {φ : Z} {X : L.Sub ι}

variable (x) in
def Valuations.scaled (g : Z) (θ : ℝ) (f : Mat ι κ) (X : L.Sub ι) : ℝ := test (θ * Z.exp g) f (x (N.act g X))
open Valuations

theorem Valuations.tendsto_scaled {l : Filter I} {u : I → Z} {t : I → ℝ} {g θ} (h : Tendsto u l (𝓝 g)) (k : Tendsto t l (𝓝 θ)) (p : 0 < θ) (f : Mat ι κ)
    (a : N.field X) : Tendsto (fun i => scaled x (u i) (t i) f X) l (𝓝 (scaled x g θ f X)) := by
  replace k := k.mul ((Z.continuous_exp.tendsto g).comp h)
  replace p := mul_pos p (Z.exp_pos g)
  refine ((continuousAt_test f (x (N.act g X)) p).tendsto.comp k).congr_dist (squeeze_zero' (by simp) ((k.eventually_const_lt p).mono fun i z => ?_)
    (tendsto_iff_dist_tendsto_zero.1 (((x.continuous (fun _ => N.act.mem _ a) (N.act.continuous a)).tendsto g).comp h)))
  simpa [scaled] using (lipschitz_test f z).dist_le_mul (x (N.act g X)) (x (N.act (u i) X)) |>.trans_eq (congrArg _ (dist_comm ..))

theorem ScalesOrdersByNorm.exists_limit (d : ScalesOrdersByNorm N x φ) (pos : 0 < Z.pos φ) (𝒰 : Ultrafilter I) (g : I → Z) : ∃ (u : I → Z) (z : Z), Tendsto u 𝒰 (𝓝 z) ∧
    ∀ i, u i * φ * (u i)⁻¹ = g i * φ * (g i)⁻¹ ∧ ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, N.field X →
      scaled x (u i) θ f X = scaled x (g i) θ f X := by
  choose n m using fun i => (existsUnique_add_zsmul_mem_Ico pos (Z.pos (g i)) 0).exists
  obtain ⟨z, -, h⟩ := (((isCompact_Icc (a := 0) (b := 0 + Z.pos φ)).image Z.continuous_real).mul Z.isCompact_ker).ultrafilter_le_nhds (𝒰.map fun i => g i * φ ^ n i)
    (tendsto_principal.2 (.of_forall fun i => ⟨_, ⟨_, by simpa [Z.pos_mul] using Set.Ico_subset_Icc_self (m i), rfl⟩, _, Z.pos_phase _, Z.real_mul_phase _⟩))
  refine ⟨fun i => g i * φ ^ n i, z, h, fun i => ⟨by group, fun θ p _ _ _ _ f X a => ?_⟩⟩
  rw [scaled, Z.exp_mul, ← mul_assoc, N.act.mul_apply _ _ a]
  exact d.zpow _ (mul_pos p (Z.exp_pos _)) f (N.act.mem _ a)

variable [Sheaves L] [Places L] [GaussianFoundations.Integers.Large L]

variable (N) in
def Valuations.GoodLimits (p : Nat.Primes) (bad : Set L.Place) : Prop :=
  ∀ {I : Type} {𝒰 : Ultrafilter I} {v : I → L.Place} (s : I → ℝ) {r : ℝ} {K : Lin} [Tensor K] [ValuedField K] (e : Maass.PPoint N.field K), 0 < r →
    (∀ᶠ i in 𝒰, v i ∉ bad) → (∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, N.field X →
      Tendsto (fun i => testAt (Θ.primes.div p) (v i) (θ * r * Real.exp (s i)) f (N.act (Z.real (s i)) X)) 𝒰 (𝓝 (test θ f (e X)))) →
    (∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, N.field X → rk ((e X).map f) = rk (X.map f)) ∧ ∃ (φ : Z) (u : I → Z), HasFrobenius N e φ ∧
      Z.pos φ = Real.log p ∧ Tendsto u 𝒰 (𝓝 φ) ∧ ∀ᶠ i in 𝒰, u i ∈ N.act.periods (v i) ∧ Z.pos (u i) = Real.log p

theorem Valuations.exists_bad {p : Nat.Primes} (h : HasFrobenius N x.toPPoint φ) (d : ScalesOrdersByNorm N x φ) (pos : Z.pos φ = Real.log p)
    (n : Numbers (Θ.primes.div p)) {μ : Measure L.Place} [IsFiniteMeasure μ] {δ} (small : μ {v | ¬∃ o : 0 < ord _ v, Sound Θ p (n.powers o)} < δ) :
    ∃ bad, μ bad ≤ δ + δ ∧ GoodLimits N p bad := by
  have (v : L.Place) : ∃ g c, 0 < c ∧ ((∃ o : 0 < ord _ v, Sound Θ p (n.powers o)) → g * φ * g⁻¹ ∈ N.act.periods v ∧ ∀ ⦃θ : ℝ⦄, 0 < θ →
      ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, N.field X → testAt (Θ.primes.div p) v θ f X = scaled x g (θ * c) f X) := by
    obtain ⟨o, s⟩ | k := em (∃ o : 0 < ord _ v, Sound Θ p (n.powers o)); swap; exact ⟨1, 1, one_pos, fun s => (k s).elim⟩
    obtain ⟨_, _, _, x', k, -, -, -, l, sub, -, e⟩ := exists_of_sound N s
    obtain ⟨g, c, t⟩ := h.exists_translates k (pos ▸ l)
    refine ⟨g, _, div_pos t.pos (Z.exp_pos g), fun _ => ⟨sub _ (t.hasFrobenius h).period, fun θ z _ _ _ _ f X a => ?_⟩⟩
    rw [← e z, scaled, mul_assoc, div_mul_cancel₀ _ (Z.exp_pos g).ne']; exact t.test_eq f a z
  choose g c c0 good using this
  obtain ⟨A, f, m, a, ends⟩ : ∃ (A : L.Sub (Unit ⊕ Unit)) (f : Mat _ Unit) (m : ℝ), N.field A ∧ ∀ z, (∃ θ > 0, scaled x z θ f A < m) ∧ ∃ θ > 0, m < scaled x z θ f A := by
    obtain ⟨b, b0, e⟩ := Reduction.Valuation.exists_excess_theta_shift_eq_const N.toAbove h.length.pos
    have mem (t) := N.le (Θ.mem t)
    refine ⟨_, .fst + .snd, rk (Θ.A 0) + b / 2, N.field.prod (mem (Z.pos φ)) (mem 0), fun z => ?_⟩
    have r : rk (Θ.A (Z.pos z)) = rk (Θ.A 0) := by simpa [N.act_theta] using (N.act z).rk_eq (mem 0)
    have per : red (x (Θ.A (Z.pos z + Z.pos φ))) = red (x (Θ.A (Z.pos z))) := by simpa [N.act_theta] using h.period _ _ (mem (Z.pos z))
    have {P : ℝ → Prop} : (∃ θ, P θ ∧ 0 < θ) → ∃ θ > 0, P (θ * Z.exp z) := fun ⟨θ, k, l⟩ =>
      ⟨_, div_pos l (Z.exp_pos z), by rwa [div_mul_cancel₀ _ (Z.exp_pos z).ne']⟩
    simp only [scaled, (N.act z).map_prod (mem _) (mem _), N.act_theta, x.map_prod (mem _) (mem _), zero_add, add_comm (Z.pos φ)]
    refine ⟨this (((tendsto_test_zero ..).eventually_lt_const ?_).and self_mem_nhdsWithin).exists,
      this (((tendsto_test_atTop ..).eventually_const_lt ?_).and (eventually_gt_atTop 0)).exists⟩
    · simpa [← Lin.Sub.sup_eq_map, per, mem, r]
    · rw [← Lin.Sub.sup_eq_map, ← x.map_sup (mem _) (mem _), x.rk_eq (N.field.sup (mem _) (mem _))]
      have := e (Z.pos z); rw [exc] at this; linarith
  let B (k : ℕ) := {v | m < testAt (Θ.primes.div p) v (k + 1)⁻¹ f A} ∪ {v | testAt (Θ.primes.div p) v (k + 1) f A < m}
  have mono {z θ θ'} (p : 0 < θ) (l : θ ≤ θ') : scaled x z θ f A ≤ scaled x z θ' f A := by have := Z.exp_pos z; unfold scaled; gcongr
  obtain ⟨k, rare⟩ := ((tendsto_measure_iInter_atTop (μ := μ) (s := B)
    (fun k => ((measurableSet_lt (by fun_prop) (by fun_prop)).union (measurableSet_lt (by fun_prop) (by fun_prop))).nullMeasurableSet)
    (fun i j l v => Or.imp (fun h => h.out.trans_le (monotone_testAt _ _ _ _ (by gcongr))) fun h => h.out.trans_le' (monotone_testAt _ _ _ _ (by gcongr))) ⟨0, measure_ne_top _ _⟩).eventually_lt_const <|
      small.trans_le' <| measure_mono fun v bad s => by
        obtain ⟨⟨θ, y, l⟩, θ', y', l'⟩ := ends (g v)
        obtain ⟨k, big⟩ := exists_nat_gt (max (c v / θ) (θ' / c v))
        have := c0 v
        rw [max_lt_iff, div_lt_iff₀ y, div_lt_iff₀ this] at big
        obtain b | b := Set.mem_iInter.1 bad k <;> rw [Set.mem_ofPred, (good v s).2 (by positivity) f a] at b
        exacts [(l.trans b).not_ge (mono (by positivity) ((inv_mul_le_iff₀ (by positivity)).2 (by linarith))), (b.trans l').not_ge (mono y' (by linarith))]).exists
  refine ⟨_, (measure_union_le ..).trans (add_le_add small.le rare.le), fun {I 𝒰 v} s r K _ _ e r0 off lim => ?_⟩
  have sound := off.mono fun i h => good _ (not_not.1 (not_or.1 h).1)
  obtain ⟨b, b0, factor⟩ : ∃ b > 0, Tendsto (fun i => c (v i)) 𝒰 (𝓝 b) := by
    obtain ⟨u, z, t, same⟩ := d.exists_limit h.length.pos 𝒰 fun i => g (v i)
    obtain ⟨⟨θ, y, l⟩, θ', y', l'⟩ := ends z
    refine ((isCompact_Icc (a := θ / (k + 1)) (b := (k + 1) * θ')).ultrafilter_le_nhds (𝒰.map fun i => c (v i)) (tendsto_principal.2 ?_)).imp fun b h =>
      ⟨lt_of_lt_of_le (by positivity) h.1.1, h.2⟩
    filter_upwards [off, sound, (tendsto_scaled t tendsto_const_nhds y f a).eventually_lt_const l, (tendsto_scaled t tendsto_const_nhds y' f a).eventually_const_lt l']
      with i off good l l'
    have := c0 (v i)
    have e {θ : ℝ} (p : 0 < θ) := (good.2 p f a).trans ((same i).2 (by positivity) f a).symm
    exact ⟨not_lt.1 fun n => off (.inr (.inr ((e (by positivity)).trans_lt ((mono (by positivity) ((le_div_iff₀' (by positivity)).1 n.le)).trans_lt l)))),
      not_lt.1 fun n => off (.inr (.inl ((l'.trans_le (mono y' ((le_inv_mul_iff₀ (by positivity)).2 n.le))).trans_eq (e (by positivity)).symm)))⟩
  obtain ⟨u, z, t, same⟩ := d.exists_limit h.length.pos 𝒰 fun i => Z.real (s i) * g (v i)
  have := Z.exp_pos z
  have T : Translates x e z (r * b * Z.exp z) := ⟨by positivity, fun {θ} _ _ _ _ f X a y => by
    rw [← mul_assoc, ← mul_assoc]
    refine tendsto_nhds_unique_of_eventuallyEq (lim y f a) (tendsto_scaled t (factor.const_mul (θ * r)) (by positivity) f a) (sound.mono fun i good => ?_)
    have := c0 (v i)
    beta_reduce
    rw [good.2 (by positivity) f (N.act.mem _ a), (same i).2 (by positivity) f a, scaled, scaled, N.act.mul_apply _ _ a]
    congr 1; simp; ring⟩
  refine ⟨fun _ _ _ _ f _ => T.rk_map f, _, _, T.hasFrobenius h, by simpa [Z.pos_mul], (t.mul_const φ).mul t.inv, sound.mono fun i good => ⟨?_, by simpa [Z.pos_mul]⟩⟩
  rw [(same i).1, mul_assoc _ _ φ, Z.real_comm, Z.real_comm]
  simpa [mul_assoc] using good.1

theorem Valuations.eventually_goodLimits (N : GaussianFoundations.Integers.Cover Θ Z) (lie : Z.Lie) (n : ∀ p, Numbers (Θ.primes.div p)) {δ : ENNReal} (z : δ ≠ 0) :
    ∀ᶠ p in cofinite, ∃ bad, GaussianFoundations.Integers.placesOver Θ.primes p bad ≤ δ ∧ GoodLimits N p bad := by
  filter_upwards [GaussianFoundations.Integers.exists_of_likely ((likely_sound n).and (LanglandsGroupTheory.likely_period_unique N (.id Z) lie)),
    (GaussianFoundations.Integers.likely_iff.1 (likely_sound n)).eventually_lt_const (ENNReal.half_pos z)] with p ⟨v, ⟨o, s⟩, one⟩ small
  obtain ⟨_, _, _, x, k, φ, e, m, l, sub, d, -⟩ := exists_of_sound N s
  simpa using exists_bad ⟨k, m, e ▸ l, fun u m z => one u (sub u m) 1 (sub 1 (one_mem _)) (by simpa)⟩ d e (n p) small

end SteinbergForms.Sheets
