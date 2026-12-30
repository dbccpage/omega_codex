import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.SlopeLowerBound

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Filter Topology
variable {Z : Flow} {L : Lin} [World L] {ψ φ : Test Z}

theorem exists_test_le_near_and_two_mul_le_far (p : 0 ≤ φ) (z : Z) {δ : ℝ} (h : 0 < δ) :
    ∃ g : Test Z, 0 ≤ g ∧ (∀ σ, δ < dist σ z → 2 * φ σ ≤ g σ) ∧ ∀ᶠ σ in 𝓝 z, g σ ≤ φ σ := by
  obtain ⟨k, one, -, c, r⟩ := exists_continuous_one_zero_of_isCompact φ.bdd.compact isClosed_empty (by simp)
  obtain ⟨B, m, -, b⟩ := flowTestFunctions.dense (A := fun σ => 2 * (dist σ z / δ) * k σ) (by fun_prop) c.mul_left isOpen_univ (by simp) one_half_pos
  refine ⟨.mk _ (flowTestFunctions.mul m φ.mem), fun σ => mul_nonneg ((mul_nonneg (by positivity) (r σ).1).trans (b σ).1) (p σ), fun σ l => ?_, ?_⟩
  · by_cases e : φ σ = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_right (le_trans (by simpa [one (subset_tsupport _ e), one_le_div h] using l.le) (b σ).1) (p σ)
  · filter_upwards [(flowTestFunctions.continuous m).continuousAt.eventually_lt (continuousAt_const (y := 1)) ((b z).2.trans_lt (by norm_num))] with σ l
    exact mul_le_of_le_one_left (p σ) l.le

namespace PointEnsembleRules
variable {T : Tr Z} (P : PointEnsembleRules L T) {y : ℕ} {w c a b a' b' : ℝ}

structure Good (y : ℕ) (w c : ℝ) (χ : Z → ℝ) : Prop where
  prof : IsBoundedProfile χ
  bdl : Bdl (P.K y w χ)
  ge : SlopesGe 0 ⊥ (P.K y w χ) (-c)

theorem good (y) (p : 0 ≤ ψ) (h : T.Fits ψ a b) (l : a < w) (l' : b < c) : P.Good y w c ψ := ⟨isBoundedProfile_of_nonneg p, P.bdl_K _ _ p, P.slopesGe_K y p h l l'⟩

theorem spiral (p : 0 ≤ ψ) (q : 0 ≤ φ) (hψ : T.Fits ψ a b) (hφ : T.Fits φ a' b') (lw : a + a' < w) (lc : b + b' < c) (R : (Z → ℝ) → ℝ)
    (H : ∀ z ∈ tsupport φ, ∃ δ > 0, ∀ χ χ', Layer δ z χ χ' → P.Good y w c χ → P.Good y w c χ' → χ' ≤ ⇑(ψ + φ) → R χ ≤ R χ') :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ χ, P.Good y w c χ ∧ ⇑ψ ≤ χ ∧ χ ≤ ⇑(ψ + h • φ) ∧ R χ ≤ R ⇑(ψ + φ) := by
  classical
  choose! δ pδ H using H
  choose! g pg far near using fun z hz => exists_test_le_near_and_two_mul_le_far q z (pδ z hz)
  choose m fit using fun z => T.exists_fits (lt_add_one (μ (g z)))
  obtain ⟨t, ht, cover⟩ := φ.bdd.compact.elim_nhds_subcover _ near
  obtain ⟨C, hC⟩ := φ.bdd.bdd
  have pa := (μ_nonneg q).trans hφ.le.1; have pb := (ν_nonneg q).trans hφ.le.2
  have pw : 0 < w := by linarith [μ_nonneg p, hψ.le.1]
  have q' (σ) : 0 ≤ φ σ := q σ
  filter_upwards [eventually_mem_nhdsWithin, t.eventually_all.2 fun z hz => (eventually_add_mul_lt (pδ z (ht z hz)) (2 * C)).and
    ((eventually_add_mul_lt lw (μ (g z) + 1)).and (eventually_add_mul_lt lc (m z)))] with h (ph : 0 < h) small
  let Reach (x : ℝ) (χ : Z → ℝ) := (P.Good y w c χ ∧ ⇑ψ ≤ χ ∧ χ ≤ ⇑(ψ + φ) ∧ R χ ≤ R ⇑(ψ + φ)) ∧ ∀ σ, χ σ ≤ ψ σ + x * φ σ
  have top {x : ℝ} (l : 1 ≤ x) : ∃ χ, Reach x χ := ⟨_, ⟨P.good y (add_nonneg p q) (hψ.add hφ) lw lc, le_add_of_nonneg_right (a := ψ) q, le_rfl, le_rfl⟩,
    fun σ => by simpa using le_mul_of_one_le_left (q' σ) l⟩
  have round {x : ℝ} (px : 0 ≤ x) (k : ∃ χ, Reach (x + h + h) χ) : ∃ χ, Reach (x + h) χ := by
    obtain l | l := le_total 1 x
    · exact top (by linarith)
    suffices ∀ s ⊆ t, ∃ χ, Reach (x + h + h) χ ∧ ∀ z ∈ s, ∀ σ, χ σ ≤ ψ σ + x * φ σ + h * g z σ by
      obtain ⟨χ, r, k⟩ := this t subset_rfl
      refine ⟨χ, r.1, fun σ => ?_⟩
      by_cases e : φ σ = 0
      · simpa [e] using r.2 σ
      obtain ⟨z, hz, (i : g z σ ≤ φ σ)⟩ := Set.mem_iUnion₂.1 (cover (subset_tsupport _ e))
      nlinarith [k z hz σ]
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using k
    | insert z s _ ih =>
      intro i
      obtain ⟨hz, i⟩ := Finset.insert_subset_iff.1 i
      obtain ⟨χ, ⟨⟨G, lo, hi, r⟩, up⟩, k⟩ := ih i
      obtain ⟨s₁, s₂, s₃⟩ := small z hz
      have pg (σ) : 0 ≤ h * g z σ := mul_nonneg ph.le (pg z (ht z hz) σ)
      have lo' : ψ ≤ ψ + x • φ + h • g z := fun σ => by simp; nlinarith [pg σ, q' σ]
      have G' := P.good (w := w) (c := c) y (p.trans lo') ((hψ.add (hφ.smul px)).add ((fit z).smul ph.le)) (by nlinarith) (by nlinarith)
      have e := P.K_inf y pw G.1 G'.1 ((mass_mono (G.1.sup G'.1).1 (ψ + φ + h • g z).bdd (sup_le (fun σ => (hi σ).trans (le_add_of_nonneg_right (pg σ)))
        fun σ => by simp; nlinarith [q' σ])).trans (((hψ.add hφ).add ((fit z).smul ph.le)).le.1.trans s₂.le))
      have G'' : P.Good y w c (χ ⊓ ⇑(ψ + x • φ + h • g z)) :=
        ⟨G.1.inf G'.1, e ▸ Bdl.sup G.2 G'.2, by simpa only [e, sup_idem] using G.3.sup G'.3 (isSubbundlePair_bot G.2) (isSubbundlePair_bot G'.2)⟩
      refine ⟨_, ⟨⟨G'', le_inf lo lo', inf_le_of_left_le hi, (H z (ht z hz) _ _ ⟨G''.1, G.1, inf_le_left, fun σ => ?_, fun {σ} i => ?_⟩ G'' G hi).trans r⟩,
        fun σ => inf_le_of_left_le (up σ)⟩, (Finset.forall_mem_insert ..).2 ⟨fun σ => inf_le_right, fun z hz σ => inf_le_of_left_le (k z hz σ)⟩⟩
      · refine sub_le_iff_le_add.1 (le_inf (by linarith [pδ z (ht z hz)]) ?_)
        simp; nlinarith [up σ, pg σ, le_of_abs_le (hC σ)]
      · by_contra! n
        simp at i; nlinarith [up σ, far z (ht z hz) σ n]
  have down (n : ℕ) : (∃ χ, Reach (n * h + h) χ) → ∃ χ, Reach h χ := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, zero_add]; exact id
    | succ n ih => rw [Nat.cast_succ, add_one_mul]; exact fun k => ih (round (by positivity) k)
  obtain ⟨n, l⟩ := exists_nat_ge (1 / h)
  obtain ⟨χ, ⟨G, lo, -, r⟩, up⟩ := down n (top (by linarith [(div_le_iff₀ ph).1 l]))
  exact ⟨χ, G, lo, up, r⟩

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
