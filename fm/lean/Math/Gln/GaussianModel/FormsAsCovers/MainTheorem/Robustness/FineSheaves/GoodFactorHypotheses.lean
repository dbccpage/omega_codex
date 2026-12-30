import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.TranslateDifference
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.RoundBase

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Whole.Data
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Polytopes Fine
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Summit.Transport (cost cost_twist_constant_pos AreSmall IsAmple)
open scoped Pointwise

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n}
  (D : Data X c) {H : (convex P).Convex} {m b : ℝ}

omit [NeZero n] [NeZero (2 * frank n - 2)] in
theorem mem_special (g : Special n) : resGL n g.toGL ∈ Blur.True.special n := ⟨_, by simp, rfl⟩

theorem low_add {Q : Type} [Graph.Meets d Q] {χ : Q → Chain n} {A B} (p : Low χ m A) (q : Low χ b B) : Low χ (m + b) (A + B) :=
  (p.and q).mono fun _ k => (add_le_add k.1 k.2).trans (add_mul ..).ge

structure Leans (j : ℕ) (g : Special n) (b y : ℝ) (h u : Deg H) : Prop where
  nonneg : 0 ≤ u.1
  round : IsConvex (u.1 - y • h.1)
  polytope : IsConvex (u.1 - b • D.π (hull D.χ (c.Θ.γ 0) (resGL n g.toGL • c.Θ.Φ j)))

theorem deep_le {I : Type} {l : Filter I} {p : I → Deg H} {t 𝒵} (k : Transport.Deep X l t 𝒵 p m) (le : m ≤ b) : Transport.Deep X l t 𝒵 p b := fun _ w ε z =>
  let ⟨J, _, b, θ, x, y, k⟩ := k w ε z
  ⟨J, _, b, θ, x, y, k.mono fun _ k => k.mono fun _ _ => add_le_add (mul_le_mul_of_nonneg_right (add_le_add le le_rfl) (Transport.size_nonneg ..)) le_rfl⟩

private theorem vol_pos {X : Summit.Model P d} {h : Deg H} (big : X.IsBig H) : IsAmple (X.self.all.rich H) h → 0 < X.vol h
  | am@⟨t, p, l⟩ => lt_of_lt_of_le (by rw [X.vol_smul H.2 p.le]; exact mul_pos (pow_pos p d) big.pos)
    ((Summit.Model.Effective.of_convex (X := X) l).vol_le (A := t • H.1) (B := h.1) (Divisors.smul_mem p.le H.2) am.nef)

variable [NeZero d]

structure Has (X' : Summit.Model P d) (slack : ℝ) {I : Type} (S : Robustness.Scale I H) (Z u : Deg H) (t : I → Transport.Test H) (a Δ : ℝ) : Prop where
  deep : Transport.Deep X' S.l t S.𝒵 (fun i => u + S.N i • Z) a
  boundary (x) : ∀ y > (0 : ℝ), IsConvex (u.1 - slack • y • D.zeros x) → (∀ᶠ i in S.l, AreSmall X'.self {y • D.zeros x} ((Hecke.supportFrameCostConst d)⁻¹ • (u + S.N i • Z))) →
    Transport.Deep X' S.l t (fun i => insert (y • D.zeros x) (S.𝒵 i)) (fun i => u + S.N i • Z) Δ

set_option maxHeartbeats 800000 in
theorem exists_has {X' : Summit.Model P d} (f : D.total.Hom X' D.π) (F : Factor X') (zs : F.𝓦 = range D.zeros)
    (m0 : 0 < m) (b0 : 0 < b) : ∃ B > 0, ∃ B' : ℝ → ℝ, ∃ β ∈ D.small, ∀ᶠ j in atTop, ∀ g ∈ β, ∀ g' ∈ β, ∀ y > (0 : ℝ),
    ∀ {I : Type} {H} {S : Robustness.Scale I H} {h Z u : Deg H} {t} {a Δ z : ℝ}, F.IsBounded S h Z t a Δ → 0 < a → 0 < Δ → X'.IsBig H →
    (∀ x, D.zeros x ∈ Deg H) → IsAmple (X'.self.all.rich H) h → 0 ≤ z →
    h.1 ∈ Icc 0 (m • (majorant + majorant ∘ D.turn g') + z • Z.1) → Z.1 ∈ D.bases → D.Leans j g b y h u →
    (∀ᶠ i in S.l, (S.𝒵 i).Finite ∧ AreSmall X'.self (S.𝒵 i) ((Hecke.supportFrameCostConst d)⁻¹ • (u + S.N i • Z))) →
      D.Has X' F.slack S Z u t (B * (2 * (cost d 1 * a) + |B' y| * (2 * Δ))) (B * (2 * Δ + |B' y| * (2 * Δ))) := by
  obtain ⟨M, M0, low⟩ := D.low (A := majorant) (IsConvex.isDivisor Divisors.majorant_mem)
  obtain ⟨T, near, close⟩ := D.shtukas.exists_close c.Θ
  obtain ⟨B, B0, B', key⟩ := exists_bounded D.shtukas c.Θ f F (M := m * M + m * M) (by positivity) b0
  refine ⟨B, B0, B', _, inter_mem_inf (preimage_mem_comap (inter_mem near low)) (mem_principal_self _), ?_⟩
  filter_upwards [key, close _ one_half_pos] with j key close g ⟨⟨mg, _⟩, label⟩ g' ⟨⟨_, low'⟩, _⟩ y y0 I H S h Z u t a Δ z good a0 Δ0 big deg am z0 mem base leans small
  have cQ (γ) := (isHull_hull D.shtukas.units (Φ := resGL n g.toGL • c.Θ.Φ j) (c.Θ.finite j).smul_set (c.Θ.nonempty j).smul_set γ).convex
  have cM : IsConvex (majorant : D.P₀ → ℝ) := Divisors.majorant_mem
  have ample : IsAmple (X'.self.all.rich H) u := add_sub_cancel (y • h) u ▸ (am.smul y0).add leans.round
  obtain ⟨deep, edge⟩ := key (nonneg base) (negligible base _ D.comes_legs) (cQ _) (fun k l => (close _ mg (mem_special g) k l j le_rfl).1)
    (A := m • majorant + m • majorant ∘ (g'⁻¹ • ·)) ((cM.const_mul m0.le).add ((D.convex_smul _ cM).const_mul m0.le))
    (fun _ => (add_pos (mul_pos m0 (majorant_pos _)) (mul_pos m0 (majorant_pos _))).le)
    (low_add (by simpa [Function.comp_def] using low.self_of_nhds 1 (by simp) m m0.le) (low' g' rfl m m0.le)) y y0 good a0 Δ0 (fun k => by
      rw [show D.π (c.Θ.div D.χ j (k + 1) + (hull D.χ (c.Θ.γ 0) (resGL n g.toGL • c.Θ.Φ j) - c.Θ.Q D.χ j)) ⊔ 0 = D.zeros (1, ⟨g, label⟩, k + 1, j) from
        congrArg (D.π · ⊔ 0) (funext fun _ => by simp [Thetas.div, Thetas.Q, Polytopes.hull])]
      obtain ⟨K, pos, dom⟩ := ((eventually_ge_atTop (0 : ℝ)).and (ample.eventually ⟨_, deg (1, ⟨g, label⟩, k + 1, j)⟩)).exists
      exact ⟨zs ▸ ⟨_, rfl⟩, K, pos, dom.2⟩) big
    ⟨am.nef, mem.1, fun U large => (eventually_le base D.size_mem.1).exists.elim fun N e =>
      (eventually_ge_atTop (2 * m * N + z)).mono fun N' l => .of_nonneg fun p => by
        have k₁ := D.majorant_le p; have k₂ := D.majorant_le (D.turn g' p); have k₃ := mem.2 p
        have k₄ := congrFun (D.size_mem.1.fixed fun _ => g') p
        simp only [Pi.add_apply, Function.comp_apply, D.pr_action, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃ k₄
        refine sub_nonneg.2 (le_add_of_nonneg_of_le (large.nonneg p) (le_trans (max_le ?_ (add_nonneg (mul_nonneg (mul_pos two_pos m0).le (nonneg D.size_mem p))
          (mul_nonneg z0 (nonneg base p))))
          (by change _ ≤ N' * Z.1 p; linarith only [mul_le_mul_of_nonneg_left (show _ ≤ N * Z.1 p from e p) (mul_pos two_pos m0).le, mul_le_mul_of_nonneg_right l (nonneg base p)])))
        change h.1 p - (m * majorant (D.pr p) + m * majorant (g'⁻¹ • D.pr p)) ≤ 2 * m * D.footed.size p + z * Z.1 p
        grw [k₃, k₁, k₂, k₄]; linarith only⟩ base.1.convex leans.round leans.polytope
    ⟨(S.top.eventually_ge_atTop 0).mono fun _ z => ample.add (Divisors.smul_mem z base.1.convex), u, ⟨ample.nef, leans.nonneg, vol_pos big ample⟩,
      fun N => (S.top.eventually_ge_atTop N).mono fun _ l => add_le_add le_rfl (smul_le_smul_of_nonneg_right l (nonneg base))⟩ small
  exact ⟨deep_le deep (by gcongr; exact le_abs_self _), fun x y p q r => deep_le (edge _ (zs ▸ ⟨x, rfl⟩) y p q r) (by gcongr; exact le_abs_self _)⟩

end FormsAsCovers.Summit.Robustness.Whole.Data
