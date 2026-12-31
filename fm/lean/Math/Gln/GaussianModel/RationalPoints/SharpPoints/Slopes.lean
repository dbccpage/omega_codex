import Gln.GaussianModel.RationalPoints.SharpPoints.ProductOfCopies

noncomputable section
namespace GaussianFoundations.Points.Point
open Filter Topology
variable {k : Type} [Field k] [Ground k] {L : Lin} [World L] [Module k L.M] [Scalars k L] {ι σ : Type} [Finite ι] [Fintype σ] {I : Type*} {l : Filter I}

namespace SharpSeq
variable {P : I → σ → Point k L} (h : ∀ j, SharpSeq l (P · j)) (d : ∀ i, OnDistinctSites (P i)) {A : QuotientVectorBundle (σ → M k)} {N : Herm σ}
include h d

theorem tendsto_slopes (e : A.cls = .L k N) : Tendsto (fun i => h0 (pi (P i) A.bot) (pi (P i) A.top) (-degree (P i) N)) l (𝓝 0) ∧
    Tendsto (fun i => h1 (pi (P i) A.bot) (pi (P i) A.top) (-degree (P i) N)) l (𝓝 0) := by
  have o i := ((d i).joint.pi_in fun j => (h j).1 i).rankOne e
  have t := ((tendsto_iff_ultrafilter ..).2 fun _ le => tendsto_spread (P := P) (fun j => (h j).comp (tendsto_id.mono_left le)) d e).add
    (Tight.tendsto_degree (fun j => (h j).tight) d e).abs
  rw [abs_zero, add_zero] at t
  have s : Tendsto (fun i => h0 (pi (P i) A.bot) (pi (P i) A.top) (-degree (P i) N)) l (𝓝 0) := by
    refine squeeze_zero (fun i => h0_nonneg (o i).1 _) (fun i => ?_) t
    have p := (abs_le.1 (abs_h0_sub_le (o i).1 (-degree (P i) N) (ht (pi (P i) A.top) - ht (pi (P i) A.bot)))).2
    rw [(o i).2, one_mul, neg_sub_comm, neg_sub] at p
    linarith [(o i).le_spread, h1_nonneg (o i).1 (ht (pi (P i) A.top) - ht (pi (P i) A.bot))]
  exact ⟨s, (sub_zero (0 : ℝ) ▸ s.sub (Tight.tendsto_degree (fun j => (h j).tight) d e)).congr fun i => by
    linarith [(o i).2 ▸ h0_sub_h1 (pi (P i) A.bot) (pi (P i) A.top) (-degree (P i) N)]⟩

theorem tame_line (e : A.cls = .L k N) : ∀ᶠ w in atTop, Tendsto (fun i => h0 (pi (P i) A.bot) (pi (P i) A.top) (-w)) l (𝓝 0) ∧
    Tendsto (fun i => h1 (pi (P i) A.bot) (pi (P i) A.top) w) l (𝓝 0) := by
  have t j := (h j).tight
  have s i := ((d i).joint.pi_in fun j => (h j).1 i).isSubbundlePair_bot_top₃ A
  obtain ⟨B, b⟩ := Tight.ht_le t d A.bot; obtain ⟨C, c⟩ := Tight.ht_le t d A.top
  filter_upwards [eventually_ge_atTop (B + 1), eventually_ge_atTop (C + 1)] with w p q
  have r : ∀ᶠ i in l, -w ≤ -degree (P i) N ∧ -degree (P i) N ≤ w := by
    filter_upwards [b, c, (Tight.tendsto_degree t d e).eventually (Icc_mem_nhds neg_one_lt_zero one_pos)] with i b c m
    constructor <;> linarith [m.1, m.2, ht_nonneg (s i).1, ht_nonneg (s i).2]
  exact (tendsto_slopes h d e).imp (squeeze_zero' (.of_forall fun i => h0_nonneg (s i) _) (r.mono fun i r => h0_mono (s i) r.1))
    (squeeze_zero' (.of_forall fun i => h1_nonneg (s i) _) (r.mono fun i r => h1_anti (s i) r.2))

theorem tame (A : QuotientVectorBundle (σ → M k)) : ∀ᶠ w in atTop, Tendsto (fun i => h0 (pi (P i) A.bot) (pi (P i) A.top) (-w)) l (𝓝 0) ∧
    Tendsto (fun i => h1 (pi (P i) A.bot) (pi (P i) A.top) w) l (𝓝 0) := by
  obtain ⟨n, m, y, p⟩ := Vect.exists_into_diag A.cls; obtain ⟨n', m', y', q⟩ := Vect.exists_diag_onto A.cls
  have g {𝒰 : Ultrafilter I} (le : ↑𝒰 ≤ l) w : Counts 𝒰 (fun i => pi (P i)) w :=
    have t j : Tight 𝒰 (P · j) := (h j).tight.comp (tendsto_id.mono_left le)
    ((nearExact_pi (fun i j => (h j).1 i) d).counts (Tight.tendsto_sum t) (Tight.ht_le t d) w).some
  filter_upwards [tame_line h d (Vect.cls_out (.L k (m • 1))), tame_line h d (Vect.cls_out (.L k (-(m' • 1))))] with w s t
  constructor <;> refine (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => ?_
  · have g := g le (-w); have z := tendsto_nhds_unique (g.tendsto₀ _) (s.1.mono_left le); rw [Vect.cls_out] at z
    exact le_antisymm (by simpa only [g.mul₀, z, mul_zero] using (g.exact p).1.1) (g.nonneg A.cls).1 ▸ g.tendsto₀ A
  · have g := g le w; have z := tendsto_nhds_unique (g.tendsto₁ _) (t.2.mono_left le); rw [Vect.cls_out] at z
    exact le_antisymm (by simpa only [g.mul₁, z, mul_zero] using (g.exact q).2.1) (g.nonneg A.cls).2 ▸ g.tendsto₁ A

end SharpSeq

namespace Sharp
variable {P : σ → Point k L} (h : ∀ j, (P j).Sharp) (d : OnDistinctSites P) {A : QuotientVectorBundle (σ → M k)} {N : Herm σ} {E : (σ → M k) → Submodule k (ι → k)}
include h d

theorem isSubbundlePair_pi_bot_top (A : QuotientVectorBundle (σ → M k)) : IsSubbundlePair (pi P A.bot) (pi P A.top) :=
  ⟨(exact_pi h d).1.mem _, (exact_pi h d).1.mem _, (pi P).mono A.bot_bundle A.top_bundle A.le⟩

theorem single (e : A.cls = .L k N) : SlopesLe 0 (pi P A.bot) (pi P A.top) (degree P N) ∧ SlopesGe 0 (pi P A.bot) (pi P A.top) (degree P N) :=
  (SharpSeq.tendsto_slopes (fun j => (h j).seq (⊤ : Filter Unit)) (fun _ => d) e).imp
    (fun t => (slopesLe_iff (isSubbundlePair_pi_bot_top h d A)).2 (tendsto_const_nhds_iff.1 t).le) fun t => (slopesGe_iff (isSubbundlePair_pi_bot_top h d A)).2 (tendsto_const_nhds_iff.1 t).le

theorem bounded (A : QuotientVectorBundle (σ → M k)) : ∀ᶠ w in atTop, SlopesLe 0 (pi P A.bot) (pi P A.top) w ∧ SlopesGe 0 (pi P A.bot) (pi P A.top) (-w) :=
  (SharpSeq.tame (fun j => (h j).seq (⊤ : Filter Unit)) (fun _ => d) A).mono fun _ => .imp
    (fun t => (slopesLe_iff (isSubbundlePair_pi_bot_top h d A)).2 (tendsto_const_nhds_iff.1 t).le) fun t => (slopesGe_iff (isSubbundlePair_pi_bot_top h d A)).2 (by simp [tendsto_const_nhds_iff.1 t])

theorem slopesGe (E : (σ → M k) → Submodule k (ι → k)) : ∀ᶠ w in atTop, SlopesGe 0 ⊥ (pi P E) (-w) := by
  by_cases b : Subbundle E
  · exact (bounded h d (.sub b)).mono fun _ h => by simpa using h.2
  · exact .of_forall fun w => by simp [(pi P).junk b, slopesGe_iff (isSubbundlePair_bot Bdl.bot)]

theorem single_sub (b : Subbundle E) (e : Vect.of E = .L k (-N)) : SlopesLe 0 ⊥ (pi P E) (-degree P N) ∧ SlopesGe 0 ⊥ (pi P E) (-degree P N) := by
  simpa using single h d ((Vect.of_eq b).symm.trans e)

theorem h0_sub (b : Subbundle E) (e : Vect.of E = .L k (-N)) (w : ℝ) : h0 ⊥ (pi P E) w = max (w - degree P N) 0 := by
  have s := isSubbundlePair_bot ((exact_pi h d).1.mem E); have t := single_sub h d b e
  obtain l | l := le_total (w - degree P N) 0
  · rw [t.1.h0_eq s (by linarith), max_eq_right l]
  have r : rk (pi P E) = 1 := by simp [(pi P).rk_eq b 0, ← Vect.rank_of b, e]
  have q : ht (pi P E) = degree P N := by simpa using degree_of_slack (fun j => (h j).1) d (fun j => (h j).slack_eq) ((Vect.of_eq b).symm.trans e)
  rw [t.2.h0_eq s (by linarith), max_eq_left l]; simp [r, q, neg_add_eq_sub]

end Sharp
end GaussianFoundations.Points.Point
