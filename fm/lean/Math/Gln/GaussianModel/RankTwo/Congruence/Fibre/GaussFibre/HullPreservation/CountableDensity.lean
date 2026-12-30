import Gln.GaussianModel.RankTwo.Points.Skew.Defs
import Gln.GaussianModel.RankTwo.Points.Values.CountableTests
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Keeps
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Points TopologicalSpace
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] {e e' σ t : ℝ}

def Below {P : Type} (w : Weight P) (e : ℝ) (V W : Samp K P) : Prop :=
  ∀ (Z : Samp K P) (x Λ : ℝ), (∀ z, Z.rank z ≤ x) → 0 ≤ x → 0 ≤ Λ → (Z * V).hull w Λ ≤ (Z * W).hull w Λ + Λ * x * e

theorem Below.mul {P : Type} {w : Weight P} {V W V' W' : Samp K P} (h : Below w (e / 2) V W) (k : Below w (e / 2) V' W') : Below w e (V * V') (W * W') := by
  intro Z x Λ r p l
  have r (U : Samp K P) (z) : (Z * U).rank z ≤ x := by simpa using (mul_le_of_le_one_right (Z.rank_nonneg z) (U.rank_le_one z)).trans (r z)
  have h := h _ x Λ (r V') p l; have k := k _ x Λ (r W) p l
  simp only [mul_right_comm Z V', ← mul_assoc] at h ⊢; linarith

theorem of_mul_of (p : 0 < t) (q : 0 < σ) : Member.of 1 t * .of 1 σ = .of 1 (t * σ) := by
  ext : 1 <;> simp [funext_iff, Leg.real_mul p q]

variable [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f) {w : Weight Q.P}

def pad (σ : ℝ) (s : Multiset Member) : Samp K.Res Q.P := ((Q.near σ).plain s).map red

theorem pad_eq (s) : pad Q σ s = (Q.plain (s.map (· * .of 1 σ))).map red := congrArg (Samp.map · red) (Q.plain_twist ..)

@[simp] theorem pad_zero : pad Q σ 0 = 1 := by simp [pad_eq]

theorem pad_add (s u) : pad Q σ (s + u) = pad Q σ s * pad Q σ u := by simp [pad_eq]

@[simp] theorem rank_pad (s z) : (pad Q σ s).rank z = (1 / 2) ^ s.card := by simp [pad_eq]

variable {Q} (g : Q.IsGeneric w)
include g

theorem below_member {m u} (l : dist (S.member u) (S.member m) ≤ e) (σ) : Below w e (pad Q σ {m}) (pad Q σ {u}) := fun Z x Λ r p q => by
  have := g.isMean
  obtain ⟨N, A, T, c, d, n, a, i, rfl⟩ := Z.exists_off S.countable
  have := HasLim.of_on c a
  have on (z m) : On Tᶜ (red (Q.value z m)) := red.on (On.compl (Q.on_value z m) d.symm)
  have lim (m) := HasLim.of_on S.countable (Q.on_value · m)
  have eq (m) : (sampledSystem₂ N A * pad Q σ {m}).hull w Λ = w.hull Λ N fun z => A z ⊔ red (Q.value z (m * .of 1 σ)) := by
    have e (m) := sampledSystem_mul n a (Class.top _) (on · m)
    simp [pad_eq, Sample.member, Samp.map_sampled, e, q]
  have mean (u m) : (w fun z => dist (Q.value z u) (Q.value z m)) = w.mass * dist (S.member u) (S.member m) :=
    w.eq_of_tendsto (g.type_const.tendsto_dist (.gen u) (.gen m))
  replace mean := mean (u * .of 1 σ) (m * .of 1 σ)
  rw [← S.act_member, ← S.act_member, Weight.IsMean.mass_eq, one_mul, Emb.dist_eq] at mean
  grw [eq, eq, ← l, ← mean, mul_assoc, ← w.const_mul]
  refine (w.hull_le_add_inf N _ fun z => A z ⊔ red (Q.value z (u * .of 1 σ))).trans ?_
  gcongr _ + _ * ?_
  refine w.mono fun z => ?_
  generalize u * .of 1 σ = u', m * .of 1 σ = m'
  have := RankLattice.isModular (α := K.Res.Sub Unit)
  rw [sup_comm (A z) (red (Q.value z u')), ← inf_sup_assoc_of_le _ (i z), exc, sup_assoc, sup_left_idem, ← exc, excess_inf_sup_of_on_compl₂ n (a z) (on z u') (on z m')]
  exact mul_le_mul (by simpa using r z) ((red.excess_spec_le ..).trans (excess_le_dist₂ ..)) (exc_nonneg ..) p

theorem exists_below (s : Multiset Member) (p : 0 < e) : ∃ u : Multiset ℕ, (∀ σ, Below w e (pad Q σ (u.map (denseSeq _))) (pad Q σ s)) ∧
    ∀ᶠ t in 𝓝 1, ∀ σ > 0, Below w e (pad Q (t * σ) s) (pad Q σ (u.map (denseSeq _))) := by
  induction s using Multiset.induction generalizing e with
  | empty =>
    have : Below w e (1 : Samp K.Res Q.P) 1 := fun _ _ _ _ _ _ => le_add_of_nonneg_right (by positivity)
    exact ⟨0, by simp [this]⟩
  | cons m s h =>
    obtain ⟨u, a, b⟩ := h (half_pos p)
    obtain ⟨n, l⟩ := (denseRange_denseSeq Member).mem_nhds (Metric.tendsto_nhds.1 (S.continuous_member.tendsto m) _ (half_pos p))
    have c : Tendsto (fun t => m * .of 1 t) (𝓝 1) (𝓝 m) := by
      rw [nhds_induced (fun m : Member => (m.g, m.leg))]
      refine tendsto_comap_iff.2 (.prodMk_nhds (by simp) (tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨by simp, ?_⟩)))
      simpa [Leg.real, Prod.mk_zero_zero] using ((Leg.continuous_exp.tendsto _).comp ((tendsto_id.log one_ne_zero).prodMk_nhds (tendsto_const_nhds (x := 0)))).const_mul (m.leg 1)
    use {n} + u
    simp only [← Multiset.singleton_add, Multiset.map_add, pad_add, Multiset.map_singleton]
    refine ⟨fun σ => (below_member g ((dist_comm ..).trans_le (le_of_lt l)) σ).mul (a σ), ?_⟩
    filter_upwards [b, (tendsto_const_nhds.dist ((S.continuous_member.tendsto m).comp c)).eventually_le_const l, eventually_gt_nhds one_pos] with t b l t0 σ σ0
    refine .mul ?_ (b σ σ0)
    simpa only [pad_eq, Multiset.map_singleton, mul_assoc, of_mul_of t0 σ0] using below_member g l σ

end RankTwoForms.Congruence.Fibre.Keeps
