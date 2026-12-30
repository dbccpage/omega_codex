import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.SheafMatrices

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Yoneda.Sites
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
local notation "Cvx" => Grand.Limit.IsConvex
variable {F P : Type} [OpField F] [Limit.Divisors P] {d β : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} [Consts Y.C F] [Serves Y.C F]
  {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {o z W V Φ : Deg H} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ} {R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (ν a)}
local notation "𝐡" => Tests.Space.polar H

set_option maxHeartbeats 800000 in
theorem IsSuited.widen (s : IsSuited z W Φ R β) (pos : 0 ≤ V.1) (dom : Transport.Dom (Y.all.rich H) Φ V) {n : ℕ} (n0 : 0 < n)
    (le : ∀ δ > (0 : ℝ), ∃ k ≥ (0 : ℝ), X.Effective (δ • H.1 - (W - n • V - k • z).1⁺)) : IsSuited z V Φ R (β * n) := by
  refine ⟨Nat.mul_pos s.pos n0, s.bed, s.unit, s.rest, dom, s.base, fun c m a₀ p₀ q₀ => Mx.rk_eq_zero.1 ((Mx.rk_nonneg _).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε ε0 => ?_)), pos⟩
  obtain ⟨j, hj, j0⟩ : ∃ j : ℕ, β * (m + 1) = j ∧ (0 : ℝ) < j := ⟨_, rfl, mod_cast Nat.mul_pos s.pos m.succ_pos⟩
  have kills := @s.kills c m
  rw [hj] at kills; rw [mul_right_comm, hj] at q₀ ⊢
  have pole := s.pole c j0.le
  obtain ⟨a, b, x, y⟩ : ∃ a b, a = a₀ + (j : ℝ) • Φ ∧ b = a₀ + (j * n) • V + (j : ℝ) • Φ := ⟨_, _, rfl, rfl⟩
  have p : Cvx a.1 := x ▸ p₀.add pole.cvx; have q : Cvx b.1 := y ▸ q₀.add pole.cvx
  have r : Cvx (a + j • W).1 := by rw [show a + j • W = a₀ + j • (Φ + W) by rw [x]; module]; exact p₀.add ((convex P).Convex.nsmul_mem s.dom.1 j)
  have e : b = a + (j * n) • V := by rw [x, y, add_right_comm]
  have first := joins_one Y p q (e ▸ le_add_of_nonneg_right (nsmul_nonneg pos _))
  rw [← pole.rk_eq c m (joins_one Y p₀ q₀ (le_add_of_nonneg_right (nsmul_nonneg pos _))) first x y]
  obtain ⟨θ, (θ0 : 0 < θ), thick⟩ := (eventually_mem_nhdsWithin.and (s.bed.thick c b ε ε0)).exists
  obtain ⟨k, k0, le⟩ := le _ (div_pos θ0 j0)
  obtain ⟨σ, uσ, broad⟩ := (Model.Effective.sum (s := .range j) fun _ _ => le).mono (w := (θ • 𝐡).1 - (j : ℝ) • (W - n • V - k • z).1⁺)
    (by rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ j, smul_sub, smul_smul, mul_div_cancel₀ _ j0.ne']; rfl) Y
  have cv := (s.bed.big.smul θ0).1
  have second : Joins b (b + θ • 𝐡) fun _ : ℕ × ℕ × ℕ => σ := ⟨q, q.add cv, fun _ => mem_step (u := θ • 𝐡)
    (one_mul σ ▸ broad.mem cv ((zero_add _).trans_le (sub_le_self _ (smul_nonneg j0.le (posPart_nonneg _)))) (Y.all.one le_rfl)) _⟩
  have unit := s.unit.1.smul (mul_nonneg j0.le k0); have third := unit.joins second.2
  obtain ⟨u, -, far⟩ := s.pole c (x := j * (n + 1)) (by positivity)
  obtain ⟨fourth, l₀, -⟩ := pole_le far c m third.2
  obtain ⟨D, eq⟩ : ∃ D, D = θ • 𝐡 + (j * k) • z + (j * n) • (Φ + V) + j • (Φ - W) := ⟨_, rfl⟩
  have rest : Joins (a + j • W) (b + θ • 𝐡 + (j * k) • z + (j * (n + 1) : ℝ) • Φ) fun _ : ℕ × ℕ × ℕ => u.1 * σ := ⟨r, fourth.2, fun _ => by
    rw [show b + θ • 𝐡 + (j * k) • z + (j * (n + 1) : ℝ) • Φ - (a + j • W) = D by rw [eq, e]; module]
    refine broad.mem (eq ▸ ((cv.add unit.1).add ((convex P).Convex.nsmul_mem dom.1 _)).add ((convex P).Convex.nsmul_mem s.dom.2 j)) ?_ far.2.1
    grw [← le_posPart]
    exact (congrArg Subtype.val (show (j * (n + 1) : ℝ) • Φ + (θ • 𝐡 - (j : ℝ) • (W - n • V - k • z)) = D by rw [eq]; module)).le⟩
  replace thick := thick m b _ _ (.inl rfl) rfl second (by rw [← steady_apply]; exact uσ.map _)
  rw [rk_one R q, rk_one R second.2, ← on_one R c m, ← on_one R c m] at thick
  have l₁ := (rk_trans c m R first second).2.2; have l₂ := (rk_trans c m R (second.mul first) third).2.2; have l₃ := (rk_trans c m R second (.one second.2)).2.1
  have l₄ := (rk_trans c m R (joins_one Y p r (le_add_of_nonneg_right (nsmul_nonneg s.nonneg _))) rest).1; have l₅ := (unit.le c m second.2).1
  have l₆ := (rk_trans c m R (third.mul (second.mul first)) fourth).2.2
  beta_reduce at l₄; rw [kills p r, Mx.rk_eq_zero.2 rfl] at l₄
  simp only [mul_one, one_mul, size, show (fun _ : ℕ × ℕ × ℕ => u.1) * (fun _ => σ) = fun _ => u.1 * σ from rfl] at l₀ l₁ l₂ l₃ l₄ l₅ l₆
  linarith only [l₀, l₁, l₂, l₃, l₄, l₅, l₆, thick]

end FormsAsCovers.Summit.Prime.Yoneda.Sites
