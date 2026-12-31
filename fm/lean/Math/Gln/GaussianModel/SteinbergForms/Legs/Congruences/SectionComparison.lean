import Gln.GaussianModel.SteinbergForms.Legs.Congruences.SectionRatios
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.MatchingFamilies
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.PartialFrobeniusNorms

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Filter Topology
open scoped NNReal

variable {V W ι α : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [DecidableEq ι] (P : QPlace) (q : ι → ℕ+) (ε ρ : ι → ℝ≥0)

def Multiplier (C k : ℕ) (U : MvPowerSeries ι Qbar) : Prop :=
  ∀ ρ r, Radii q ε ρ → (∀ i, r ≤ ρ i ^ (q i : ℕ)) → r < 1 → P.v P.p < r ^ C → Cancels P.v ρ ((r ^ C) ^ k) U

structure Matches (B z₀ : ℝ≥0) (g : MvPowerSeries ι Qbar) (f : Box q → MvPowerSeries ι Qbar) : Prop where
  up {z : ℝ≥0} : z₀ ≤ z → IsBoundedOnPolydisc P.v ρ z g → ∀ β, IsBoundedOnPolydisc P.v (fun i => ρ i ^ (q i : ℕ)) (z / B) (f β)
  down {z : ℝ≥0} : z₀ ≤ z → (∀ β, IsBoundedOnPolydisc P.v (fun i => ρ i ^ (q i : ℕ)) z (f β)) → IsBoundedOnPolydisc P.v ρ z g
  iso {z : ℝ≥0} : z₀ ≤ z → IsBoundedOnPolydisc P.v 1 z g → ∀ β, IsBoundedOnPolydisc P.v 1 z (f β)

variable {P q ε ρ} {σ : Qbar →+* Qbar} {r : ℝ≥0} {C : ℕ}

theorem exists_matches (hσ : ∀ z, P.v (σ z) = P.v z) (R : Radii q ε ρ) (l : ∀ i, r ≤ ρ i ^ (q i : ℕ)) (r1 : r < 1) (lt : P.v P.p < r ^ C) :
    ∃ M : ℕ, ∀ {ψ U g k z₀} {e f : Box q → MvPowerSeries ι Qbar}, Shape P.v q ε ψ → Multiplier P q ε C k U → (∀ β, IsBoundedOnPolydisc P.v 1 1 (e β)) →
      (∀ β, e β - monomial β.exp 1 ∈ deep ι Qbar M) → (∀ β, IsBoundedOnPolydisc P.v 1 1 (f β)) → IsBoundedOnPolydisc P.v 1 z₀ (g - U * comb ψ e fun β => (f β).map σ) →
      Matches P q ρ ((r ^ C) ^ k * P.v P.p ^ M) z₀ g f := by
  obtain ⟨θ, a, t⟩ := (R.eventually.and self_mem_nhdsWithin).exists
  have E {θ : ℝ≥0} (t : θ < 1) (β : Box q) := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one t).eventually_lt_const (rad_pos R.pos β.exp)
  obtain ⟨M, ⟨hM, hq⟩, M0⟩ := (((eventually_all.2 fun β => (E t β).and ((E P.v_lt β).and (eventually_gt_atTop β.exp.degree))).and
    (eventually_all.2 fun i => eventually_ge_atTop (q i : ℕ))).and (eventually_gt_atTop 0)).exists
  have ε1 (i) : ε i < 1 := (R.lt i).trans_le (pow_le_one' (R.le i) _)
  refine ⟨M, fun {ψ U g k z₀ e f} sh mu ie de i n => ?_⟩
  replace i (β) := (IsBoundedOnPolydisc.map_iff hσ).2 (i β)
  have ic : IsBoundedOnPolydisc P.v 1 1 (comb ψ e fun β => (f β).map σ) := .sum fun β _ => (ie β).one_mul ((sh.integral ε1).pull (i β))
  have can := mu ρ r R l r1 lt
  refine ⟨fun z h β => (IsBoundedOnPolydisc.map_iff hσ).1 ?_, fun z h => ((n.mono z).anti R.le).of_sub ((can.le.anti R.le).one_mul (sh.le_comb R ie fun β => (IsBoundedOnPolydisc.map_iff hσ).2 (h β))),
    fun z h β => (IsBoundedOnPolydisc.map_iff hσ).1 (.of_lt_one (n := M * C * k + M) ?_)⟩
  · refine (sh.of_comb R (fun β => near_of_deep (ie β) (de β) a (le_of_lt t) (hM β).1) i (can.cancel ic (((n.mono z).anti R.le).symm.of_sub h)) β).mono ?_
    rw [← div_div]; exact div_le_div_of_nonneg_left bot_le (pow_pos P.v_p_pos _) (hM β).2.1.le
  filter_upwards [self_mem_nhdsWithin, eventually_lt continuous_id one_pos, eventually_all.2 fun i => eventually_lt (continuous_pow (q i)) (a := ε i) (by simpa using ε1 i),
    eventually_lt ((continuous_pow M).pow C) (a := P.v P.p) (by simpa using P.v_lt)] with s (s1 : s < 1) (s0 : 0 < s) a b
  have R : Radii q ε fun _ => s := ⟨fun _ => s1, a⟩
  refine ⟨_, fun i => pow_le_pow_right_of_le_one' s1.le (le_add_left (hq i)), (sh.of_comb R (fun β => near_of_deep (ie β) (de β) (fun _ => le_rfl) s1.le ?_) i
    ((mu _ _ R (fun i => pow_le_pow_right_of_le_one' s1.le (hq i)) (pow_lt_one₀ bot_le s1 M0.ne') b).cancel ic (((n.mono z).symm.of_sub h).anti R.le)) β).mono ?_⟩
  · rw [rad_const]; exact pow_lt_pow_right_of_lt_one₀ s0 s1 (hM β).2.2
  · rw [rad_const, pow_add, ← div_div, pow_mul, pow_mul]
    exact div_le_div_of_nonneg_left bot_le (pow_pos s0 _) (pow_le_pow_right_of_le_one' s1.le (hM β).2.2.le)

variable {x : Problem V ι α} {y : Problem W ι α}

def Lifts (Y : Chart P y) (X : Chart P x) (σ : Qbar →+* Qbar) (q : ι → ℕ+) (ε : ι → ℝ≥0) (s : ℝ) (C : ℕ) : Prop :=
  ∃ (ψ : α → Germ ι ι Qbar) (K : Finset Qbar) (c : ℝ), (∀ a, Shape P.v q ε (ψ a)) ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    ∃ (m : ℕ) (U : α → MvPowerSeries ι Qbar), 0 < m ∧ m ≤ s * (n + C * k) + c ∧ (∀ a, Multiplier P q ε C k (U a)) ∧
      integralSections₂ P x n ≤ .span _ {F | F ∈ good P x K n ∧ ∃ G ∈ good P y K m, ∀ a, IsBoundedOnPolydisc P.v 1 (P.v P.p ^ k) (Y.jet m a G - U a * (ψ a).pull ((X.jet n a F).map σ))}

theorem Lifts.link [Finite α] {Y : Chart P y} {X : Chart P x} {s} (h : Lifts Y X σ q ε s C) (hσ : ∀ z, P.v (σ z) = P.v z)
    (tx : ∀ a, x.Λ.mkQ (x.site a) ∈ tame x.Λ P.p) (ty : ∀ a, y.Λ.mkQ (y.site a) ∈ tame y.Λ P.p) (R : Radii q ε ρ) (l : ∀ i, r ≤ ρ i ^ (q i : ℕ))
    (r1 : r < 1) (lt : P.v P.p < r ^ C) : ∃ (K : Finset Qbar) (c : ℝ) (M : ℕ), ∀ᶠ n : ℕ in atTop, ∀ k n' : ℕ, s * (n + C * k) + c ≤ n' →
      ∃ (J : Type) (_ : Fintype J) (u : Box q → J → V → MvPowerSeries ι Qbar) (w : J → W → MvPowerSeries ι Qbar),
        Fintype.card J = Fintype.card (Box q) * x.dim n ∧ (∀ β j, u β j ∈ good P x K n) ∧ (∀ j, w j ∈ good P y K n') ∧
        (∀ l : J → Qbar, (∀ β, Val P x 1 (∑ j, l j • u β j)) → ∀ j, P.v (l j) ≤ 1) ∧ ∀ l : J → Qbar, (∀ j, P.v (l j) ≤ 1) → ∀ a,
          Matches P q ρ ((r ^ C) ^ k * P.v P.p ^ M) (P.v P.p ^ k) (Y.jet n' a (∑ j, σ (l j) • w j)) fun β => X.jet n a (∑ j, l j • u β j) := by
  obtain ⟨ψ, K, c, sh, h⟩ := h
  obtain ⟨M, mat⟩ := exists_matches hσ R l r1 lt
  obtain ⟨G₀, m₀, w, hw, H⟩ := Y.exists_jets ty
  obtain ⟨d, d0, H⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun β : Box q => H M (monomial β.exp 1) (by simpa using IsBoundedOnPolydisc.monomial (v := P.v) (ρ := 1) β.exp 1))).exists
  choose E mE dE using H
  obtain ⟨K', kk, g₀, gE⟩ := ((eventually_ge_atTop K).and ((eventually_good one_pos m₀).and (eventually_all.2 fun β => eventually_good d0 (mE β)))).exists
  refine ⟨K', c + d, M, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n h p k n' big
  obtain ⟨m, U, m0, le, mu, sp⟩ := h k
  obtain ⟨t, rfl⟩ := exists_add_of_le (show m + d ≤ n' by rify; linarith)
  obtain ⟨J, _, b, mb, o⟩ := exists_orthonormal X.X p (fun _ f => f.1.1) sp
  choose mb G mG near using mb
  have S (l : Box q × J → Qbar) (β) : ∑ j, l j • (if j.1 = β then (b j.2).1 else 0) = ∑ j, l (β, j) • (b j).1 := by simp [Fintype.sum_prod_type]
  refine ⟨Box q × J, inferInstance, fun β j => if j.1 = β then (b j.2).1 else 0, fun j => G j.2 * E j.1 * G₀ ^ t, by rw [Fintype.card_prod, Nat.cast_mul, card_eq p b],
    fun β j => ite_mem.2 ⟨fun _ => good_mono kk (mb _), fun _ => zero_mem _⟩, fun j => good_mul_pow (good_mul (good_mono kk (mG _)) (gE _)) g₀ t, fun l v ⟨β, j⟩ => ?_, fun l i a => ?_⟩
  · simpa only [b.repr_sum_self] using o (∑ j, l (β, j) • b j) (by simpa only [S, Submodule.coe_sum, Submodule.coe_smul] using v β) j
  simp only [S]
  have i₀ := Y.le_jet one_pos m₀.1 m₀.2 (ty a)
  have iE (β) := Y.le_jet d0 (mE β).1 (mE β).2 (ty a)
  have pw {f : MvPowerSeries ι Qbar} (h : IsBoundedOnPolydisc P.v 1 1 f) (k : ℕ) : IsBoundedOnPolydisc P.v 1 1 (f ^ k) := by simpa using h.pow k
  refine mat (U := U a * Y.jet 1 a G₀ ^ (d + t)) (sh a) (fun ρ r R l o k => by simpa using (mu a ρ r R l o k).mul ((Cancels.unit R.le i₀ (hw a).1 (hw a).2).pow (d + t)))
    (fun β => (pw (hw a).1 d).one_mul (iE β)) (dE · a) (fun β => let s := sum_smul_mem_integralSections (fun j => (mb j).1) fun j => i (β, j); X.le_jet p s.1 s.2 (tx a)) ?_
  refine (IsBoundedOnPolydisc.sum (s := .univ) fun (j : Box q × J) _ => (((near j.2 a).mul_one (iE j.1)).mul_one (pw i₀ t)).one_smul ((hσ _).trans_le (i j))).congr ?_
  simp only [comb, map_sum, map_smul, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib, Y.jet_mul_pow (Nat.add_pos_left m0 d), Y.jet_mul m0 d0]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_C_mul, map_mul, map_C, Germ.pull_C]
  have : w a ^ d * Y.jet 1 a G₀ ^ d = 1 := by rw [← mul_pow, (hw a).2, one_pow]
  linear_combination U a * Y.jet 1 a G₀ ^ t * Y.jet d a (E β) * .C (σ (l (β, j))) * (ψ a).pull ((X.jet n a (b j)).map σ) * this

end SteinbergForms.Legs.Congr
