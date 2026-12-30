import Gln.GaussianModel.RankTwo.GenericSurface.Bases.LayersAreBases

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Bases

namespace Bases.Spanning
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Fin 2 → Height k F} {C : ℕ} (A : Spanning h C) {X : Sys Ω} {ε θ b m : ℝ} {t : Set (Sys Ω)} {a : Fin 2 → ℝ}

structure Late (a : Fin 2 → ℝ) (ε : ℝ) (t : Set (Sys Ω)) (p : Sys Ω × ℝ) : Prop where
  box : ∃ V, Height.IsBox h V a ε ε ∧ ∏ i, V i = p.1
  pad : ∃ c, A.Pad p.1 p.2 c ε ε t ∧ ∀ i, a i ≤ c i ∧ c i ≤ 2 * a i ∧ c i ≤ (1 + ε) * a i
  near : Near k p.1 (p.2 * ∏ i, a i) ε

variable {A} in
theorem Late.mono {p t' δ} (l : A.Late a ε t p) (a0 : ∀ i, 0 < a i) (e : ε ≤ δ) (s : t' ⊆ t) : A.Late a δ t' p :=
  ⟨l.1.imp fun _ v => ⟨v.1.mono e e, v.2⟩, l.2.imp fun _ v => ⟨v.1.mono e e s, fun i => ⟨(v.2 i).1, (v.2 i).2.1, by nlinarith [(v.2 i).2.2, a0 i]⟩⟩, l.3.mono e⟩

def late (a : Fin 2 → ℝ) : Filter (Sys Ω × ℝ) where
  sets := {s | ∃ ε > 0, ∃ t, Set.Finite t ∧ ∀ p, ((∀ i, 0 < a i) → A.Late a ε t p) → p ∈ s}
  univ_sets := ⟨1, one_pos, ∅, by simp⟩
  sets_of_superset := fun ⟨ε, e, t, f, h⟩ s => ⟨ε, e, t, f, fun p l => s (h p l)⟩
  inter_sets := fun ⟨_, e, _, f, h⟩ ⟨_, e', _, f', h'⟩ => ⟨_, lt_min e e', _, f.union f', fun p l =>
    ⟨h p fun a => (l a).mono a (by simp) (by simp), h' p fun a => (l a).mono a (by simp) (by simp)⟩⟩

variable (a0 : ∀ i, 0 < a i)
include a0

theorem eventually_isApproximatePadding (e : 0 < ε) (f : t.Finite) : ∀ᶠ p in A.late a, A.Late a ε t p := ⟨ε, e, t, f, fun _ l => l a0⟩

theorem eventually_alg_and_pos : ∀ᶠ p in A.late a, A.Alg p.1 ∧ 0 < p.2 :=
  (A.eventually_isApproximatePadding a0 one_pos Set.finite_empty).mono fun _ ⟨_, ⟨_, p, _⟩, _⟩ => ⟨p.alg, p.unit_pos⟩

theorem eventually_exists_suits (b0 : 0 < b) (t0 : 0 < θ) (t1 : θ ≤ 1) : ∀ᶠ p in A.late a, ∃ δ, A.Suits p.1 a b θ δ := by
  obtain ⟨ρ, r0, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => (tendsto_id.atTop_mul_const b0).eventually_ge_atTop (a i))).exists
  have e : 0 < (θ ^ 2 / 34) ^ 3 / (9 * ρ) := by positivity
  filter_upwards [A.eventually_isApproximatePadding a0 (lt_min (mul_pos e b0) e) Set.finite_empty, A.eventually_isApproximatePadding a0 (inv_pos.2 r0) Set.finite_empty]
    with p ⟨⟨V, v, e⟩, _, _⟩ ⟨_, ⟨c, P, d⟩, _⟩
  exact ⟨θ ^ 2 / (12 * ρ), P.alg, t0, t1, by positivity, ⟨ρ, θ ^ 2 / 34, ⟨⟨V, v.mono (by simp) (by simp), by simpa using e⟩, b0, by positivity, by nlinarith, l⟩,
    r0.le, le_of_eq (by field)⟩, fun i => by linarith [P.deg_le i, (d i).2.2, (inv_mul_le_iff₀ r0).2 (l i)]⟩

variable [Complete Ω]

theorem exists_isBox_eventually_near (x : X.Over k F) (e : 0 < ε) (m0 : 0 < m) :
    ∃ V, ∃ D > 0, Height.IsBox h V (fun _ => D) m m ∧ ∀ᶠ p in A.late a, Near k (p.1 * X * ∏ i, V i) (p.2 * D ^ 2) ε := by
  obtain ⟨θ, t0, t1, te⟩ : ∃ θ > 0, θ ≤ 1 ∧ θ ≤ ε / 16 := ⟨min 1 (ε / 16), by positivity, by simp⟩
  obtain ⟨V, W, D, D0, δ, d0, v, H⟩ := A.exists_large x t0 t1 (lt_min (a0 0) (a0 1)) m0 (2 * max (a 0) (a 1))
  refine ⟨V, D, D0, v, (A.eventually_isApproximatePadding a0 (lt_min d0 (pow_pos t0 2)) (Set.finite_singleton W)).mono fun p ⟨_, ⟨c, P, d⟩, _⟩ => ?_⟩
  refine (H _ _ c (P.mono (by simp) (by simp) le_rfl) fun i => ⟨le_trans ?_ (d i).1, (d i).2.1.trans ?_⟩).mono (by linarith) <;> fin_cases i <;> simp

omit a0

instance : (A.late a).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, e, _, f, H⟩ => by
  by_cases a0 : ∀ i, 0 < a i
  · obtain ⟨V, κ, c, v, p, d, n⟩ := A.exists_pad a0 e f
    exact ⟨(_, κ), H _ fun _ => ⟨⟨V, v, rfl⟩, ⟨c, p, d⟩, n⟩⟩
  · exact ⟨1, H _ (absurd · a0)⟩

end Bases.Spanning

variable {Ω : Lin} [Tensor Ω]

def Bases.padHull (k : SubField Ω) (p : Sys Ω × ℝ) (X : Sys Ω) (Λ : ℝ) : ℝ := (p.1 * X).hull k (Λ * p.2) / p.2

theorem Presurface.exists_genericSurface [Complete Ω] (P : Presurface Ω) : ∃ S : GenericSurface Ω, S.toPresurface = P := by
  let A := P.spanning
  obtain ⟨H, t⟩ : ∃ H : Sys Ω → (Fin 2 → ℝ) → ℝ → ℝ, ∀ {X a Λ}, X.Over P.const ⊤ → (∀ i, 0 < a i) → 0 ≤ Λ →
      Tendsto (padHull P.const · X Λ) (Ultrafilter.of (A.late a)) (𝓝 (H X a Λ)) := by
    refine ⟨fun X a Λ => limUnder (Ultrafilter.of (A.late a)) (padHull P.const · X Λ), fun {X a Λ} x a0 l => tendsto_nhds_limUnder ?_⟩
    refine ((isCompact_Icc (a := 0) (b := Λ)).ultrafilter_le_nhds' ((Ultrafilter.of (A.late a)).map _) (Ultrafilter.of_le _ ?_)).imp fun _ => And.right
    filter_upwards [A.eventually_alg_and_pos a0] with p ⟨o, z⟩
    exact ⟨div_nonneg (Sys.hull_nonneg (by positivity)) z.le, (div_le_iff₀ z).2 ((o.1.mul x).hull_le (by positivity))⟩
  refine ⟨⟨P, H, fun {a Λ} a0 l => ?_, fun {a ε} s a0 e => ?_, fun {X a Λ ε} x a0 l e => ?_⟩, rfl⟩
  · refine eq_of_abs_sub_nonpos (Degree.le_of_small (· * Λ) fun ε e => le_of_tendsto ((t .one a0 l).sub_const _).abs (Ultrafilter.of_le _ ?_))
    filter_upwards [A.eventually_alg_and_pos a0, A.eventually_isApproximatePadding a0 e Set.finite_empty] with p ⟨_, z⟩ n
    have := n.3 (Λ * p.2) (by positivity)
    rwa [padHull, mul_one, div_sub' z.ne', abs_div, abs_of_pos z, div_le_iff₀ z, mul_min_of_nonneg _ _ z.le, mul_comm _ Λ, mul_assoc]
  · obtain ⟨p, ⟨⟨_, z⟩, ⟨V, v, e⟩, _⟩, b⟩ := ((((A.eventually_alg_and_pos a0).and (A.eventually_isApproximatePadding a0 e Set.finite_empty)).filter_mono (Ultrafilter.of_le _)).and
      (s.eventually_all.2 fun p _ => eventually_imp_distrib_left.2 fun x => eventually_imp_distrib_left.2 fun l =>
        (t (X := p.1) (Λ := p.2) x a0 l).eventually (Metric.closedBall_mem_nhds _ e))).exists
    exact ⟨V, p.2, v, z, e ▸ b⟩
  · obtain ⟨δ, d0, d⟩ := Degree.exists_small (· * Λ) (b := ε) (by simpa)
    obtain ⟨V, D, D0, v, n⟩ := A.exists_isBox_eventually_near a0 x d0 e
    refine ⟨V, _, fun _ => D0, v, le_of_tendsto (t (x.mul (.prod fun i _ => v.over i)) a0 (by positivity)) (Ultrafilter.of_le _ ?_)⟩
    filter_upwards [A.eventually_alg_and_pos a0, n] with p ⟨_, z⟩ n
    grw [padHull, ← mul_assoc p.1, div_le_iff₀ z, n.le (by positivity), Fin.prod_const]
    linear_combination D ^ 2 * p.2 * d.le

end RankTwoForms
