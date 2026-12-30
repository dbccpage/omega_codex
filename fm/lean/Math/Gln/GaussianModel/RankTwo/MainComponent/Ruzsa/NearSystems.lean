import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.GenericCut
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.GenericSurface
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.Main

namespace RankTwoForms.Component.Ruzsa
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Points Filter Topology Member Heights Heights.Complete Heights.Complete.Near

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {P : Type}
  {a b c c' d d' e e' y z ε ρ σ D : ℝ} {n : ℕ}

section
omit [ValuedField K]
variable {X Y : Samp K P}

theorem Constant.mul : Constant X → Constant Y → Constant (X * Y) | ⟨_, p, h⟩, ⟨_, q, k⟩ => ⟨_, mul_pos p q, by simp [h, k]⟩

theorem Constant.of_iso (h : Constant Y) (i : X.Iso Y) : Constant X := by rwa [Constant, i.rank_eq]

theorem constant_samp_of_valid {N : Space K P} (n : N.Valid) : Constant N.toSample₂ := ⟨_, n.rank_pos, congrFun n.rank_toSample⟩

end

variable (Q : Sample S f) (w : Weight Q.P)

theorem constant_plain (s) : Constant (Q.plain s) := ⟨(1 / 2) ^ s.card, by positivity, by simp⟩

def Under (d d' : ℝ) (Y : Samp K Q.P) : Prop :=
  Constant Y ∧ ∃ Z : Sys Ω, Z.Over S.const ⊤ ∧ (∀ i, ∀ Λ ≥ 0, (S.height i).tilt Z Λ ≤ ![d, d'] i) ∧ Q.Evaluates w (sysOver S f Z) Y

theorem under_block (i) (z0 : 0 < z) (r0 : 0 < ρ) (n0 : 0 < n) (s0 : 0 < σ) :
    Under Q w (if 0 = i then z else ρ) ((if 1 = i then z else ρ) * σ) ((Q.near σ).plain (block i z ρ n)) :=
  ⟨constant_plain .., _, S.over_prod ((block i z ρ n).map (· * .of 1 σ)), fun j _ l => (S.tilt_prod _ j l).trans (by fin_cases j <;> simp [degree_block, *]),
    Q.plain_twist _ _ ▸ Q.evaluates_plain w _⟩

variable {Q w} {X Y : Samp K Q.P} {O : Sys Ω}

theorem Under.mul (h : Under Q w d d' X) (k : Under Q w e e' Y) : Under Q w (d + e) (d' + e') (X * Y) := by
  obtain ⟨x, Z, o, t, v⟩ := h; obtain ⟨y, Z', o', t', v'⟩ := k
  obtain ⟨p, a⟩ := Bases.rat_of_tilt (h := S.height) o t; obtain ⟨q, b⟩ := Bases.rat_of_tilt (h := S.height) o' t'
  refine ⟨x.mul y, _, o.mul o', fun i Λ l => ?_, sysOver_mul S f .. ▸ v.mul v'⟩
  grw [(p.mul q).tilt_le i l, p.deg_mul q, a, b]; fin_cases i <;> simp

theorem under_of_small (o : Small S y O) (s0 : 0 < σ) (v : Q.Evaluates w (sysOver S f ((S.act (.of 1 σ)).sysMap O)) Y) (h : Constant Y) : Under Q w y (y * σ) Y :=
  ⟨h, _, S.over_act.2 o.over, fun i Λ l => (o.tilt _ i Λ l).trans (by fin_cases i <;> simp [s0, mul_comm]), v⟩

theorem exists_widens (g : Q.IsGeneric w) (keep : Q.KeepsShares w) {p : ℝ → ℕ → Prop} (h : ∀ᶠ b in 𝓝[>] 0, ∀ᶠ n in atTop, p b n) (e0 : 0 < ε) (e1 : ε ≤ 1 / 4)
    (d0 : 0 < D) (eq : ε * D = 2 * z) (y0 : 0 < y) : ∀ᶠ q in 𝓝[>] 0 ×ˢ atTop, ∃ b n, p b n ∧ ∀ᶠ σ in atTop, ∃ Y t, Under Q w y (y * σ) Y ∧ 0 ≤ t ∧
      (1 - 2 * ε) * z ≤ t * D ∧ Widens w (Y * (Q.near σ).plain (box z q.1 q.2)) ((Q.near σ).plain (block 1 D b n)) t ε := by
  have z0 : 0 < z := by nlinarith
  filter_upwards [exists_cut S h (τ := ε / 2 * (1 - ε)) (z := z) (ε := ε ^ 2 / 4) (by nlinarith) d0 (by linear_combination (1 - ε) / 2 * eq + z * e0)
    (by positivity) y0] with ⟨ρ, m⟩ ⟨b, n, O, C, j, h, o, cut, time, share⟩
  have x := o.over.mul (S.over_prod (box z ρ m))
  refine ⟨b, n, h, ?_⟩
  filter_upwards [widens g keep x cut e0 (by nlinarith) (by linear_combination ε * time + 3 / 4 * ε ^ 2 * e1 + sq_nonneg ε / 16), eventually_gt_atTop 0] with σ h s0
  obtain ⟨Y, v, r⟩ := g.exists_evaluates (over_sysOver S f ((S.over_act (m := .of 1 σ)).2 o.over))
  simp only [rank_sysOver, SitedFieldEmbedding.rank_sysMap] at r
  refine ⟨Y, _, under_of_small o s0 v ⟨_, o.over.pos, r⟩, mul_nonneg j.cast_nonneg (S.over_prod _).pos.le, ?_, h _ ?_ (by simp [r, S.rank_prod, pow_add])⟩
  · linear_combination D * time - (1 / 2 - 3 / 4 * ε) * eq + z / 2 * e0
  · rw [sysOver_mul]; exact ((g.evaluates_twist (.act S (.of 1 σ)) o.over).2 v).mul ((Q.near σ).evaluates_plain w _)

variable {𝓢 : Surface K Q.P} {𝓕 : Complete.Frames 𝓢} (A : 𝓕.Algebraic Q) (g : Q.IsGeneric 𝓢.g)
include A g

theorem exists_atMost (e0 : 0 < ε) : ∃ η > 0,
    (∀ {a b} c c', 0 < a → 0 < b → a ≤ (1 + η) * c' → b ≤ (1 + η) * c → ∀ᶠ X in 𝓕.frames a b, X.toSample₂.AtMost 𝓢.g ε (c' * c * X.κ)) ∧
    ∀ᶠ n in atTop, ∀ {z ρ σ a b d d' Y} c c', Under Q 𝓢.g d d' Y → 0 < z → 0 < ρ → 0 < σ → 0 < a → 0 < b → a + (z + ρ) * σ ≤ (1 + η) * c' →
      b + (z + ρ) ≤ (1 + η) * c → d ≤ η * c → d' ≤ η * c' →
      ∀ᶠ X in 𝓕.frames a b, (X.toSample₂ * (Y * (Q.near σ).plain (box z ρ n))).AtMost 𝓢.g ε (c' * c * X.κ) := by
  obtain ⟨η, h0, H⟩ := Near.hull_le S e0
  have main {s a b d d' Y} (c c') (y : Under Q 𝓢.g d d' Y) (u : Uniform S η s) (a0 : 0 < a) (b0 : 0 < b) (l' : a + degree s 1 ≤ (1 + η) * c')
      (l : b + degree s 0 ≤ (1 + η) * c) (k : d ≤ η * c) (k' : d' ≤ η * c') :
      ∀ᶠ X in 𝓕.frames a b, (X.toSample₂ * (Y * Q.plain s)).AtMost 𝓢.g ε (c' * c * X.κ) := by
    obtain ⟨-, Z, o, t, v⟩ := y
    have c0 : 0 < c := by nlinarith [degree_nonneg s 0]
    have c1 : 0 < c' := by nlinarith [degree_nonneg s 1]
    have lt := H (a := ![b, a]) (c := ![c, c']) u o (by simp [a0, b0]) (by simp [c0, c1]) (Fin.forall_fin_two.2 ⟨l, l'⟩)
      fun i Λ p => (t i Λ p).trans (by fin_cases i <;> assumption)
    replace v := v.mul (Q.evaluates_plain _ s)
    rw [← sysOver_mul] at v
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm c] at lt
    filter_upwards [A.absorbs a0 b0 (show 0 < c' * c / ε by positivity) (sub_pos.2 lt) (o.mul (S.over_prod _)) (by simp) v, eventually_valid] with X h x
    rw [Samp.AtMost, Samp.rank_mul', x.rank_toSample, Weight.const_mul, v.isLattice.mean_rank g, rank_sysOver, mul_div_right_comm]; linarith
  refine ⟨η, h0, fun c c' a0 b0 l' l => ?_, ?_⟩
  · simpa using main c c' (under_of_small (Small.one S) one_pos (by simpa using .one) (constant_plain Q 0)) (uniform_zero S h0.le) a0 b0 (by simpa) (by simpa)
      (by nlinarith) (by nlinarith)
  filter_upwards [uniform_box S h0, eventually_gt_atTop 0] with n u n0 z ρ σ a b d d' Y c c' y z0 r0 s0 a0 b0 l' l
  rw [Sample.plain_twist]
  exact main c c' y (u z ρ (.of 1 σ)) a0 b0 (by simp [degree_block, *]; linarith) (by simp [degree_block, *])

end RankTwoForms.Component.Ruzsa
