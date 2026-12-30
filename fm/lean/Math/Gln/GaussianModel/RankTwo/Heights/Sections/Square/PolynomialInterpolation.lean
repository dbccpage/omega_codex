import Gln.GaussianModel.RankTwo.Heights.Sections.Square.ZeroEstimate
import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.Basic
import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic
import Gln.GaussianModel.RankTwo.Square.Division.Main

noncomputable section
namespace RankTwoForms.Square.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {F G : Q.Factor} {x y : ℝ × ℝ}
  {η δ ε H H' M : ℝ} {U : L.Sub Unit} {A : Posn → L.Sub Unit} {ψ : Posn → ℝ} [Q.Crossings]

variable (F A ψ) in
structure Marked (η H M : ℝ) (U : L.Sub Unit) : Prop where
  mem : Θ.field U
  bdl : Bdl U
  ht_le : ht U ≤ M * (H + 2 * η)
  marks : ∃ S : Finset ((Posn → ℝ) × L.Sub Unit), F.marked S (·.1) (·.2) F.width = U ∧ ∀ a ∈ S, (Profile a.1 ∧ On F.sitesᶜ a.2) ∧ a.1 ⊓ ψ = 0
  zeros : ∃ s ≤ 0, Zeros F A η s 0 M U

theorem Marked.fills (m : Marked F A ψ η H M U) (w : F.width = 1) (p : Profile ψ) (l : mass ψ ≤ 1) : mass ψ * rk U ≤ exc U (F.K ψ) := by
  obtain ⟨S, e, h⟩ := m.marks
  have a := F.width_mul_excess_marked_kernel (fun a k => (h a k).1) p (fun a k => (h a k).2) le_rfl
  have b := (F.convexOn_count fun a k => (h a k).1).2 (mem_Iic.2 F.width_pos.le) self_mem_Iic p.mass_nonneg (sub_nonneg.2 l) (by simp)
  have c : F.count S (·.1) (·.2) F.width = rk U := by rw [Factor.count, e, w, one_mul]
  rw [c] at a b; rw [e] at a
  simp [F.count_of_nonpos le_rfl, w] at a b; linarith

def sections (B : L.Sub Unit) (t : Posn) (w : ℝ) : ℝ := h0 B ⊤ (w * exp t.1) / exp t.1

variable (f : Q.IsFn Θ.field A) (c : HeightApproxAtBotCost Θ.field H A) (o : ∀ t, On F.sitesᶜ (A t)) (w : F.width = 1) (p : Profile ψ)
include o w

theorem Marked.rate (m : Marked F A ψ η H M U) (e : 0 < η) (n : 0 ≤ M) (d : 0 < δ) : ∀ᶠ y in thinStripFilter, ∀ᶠ t in Posn.atTop, ∀ B, Bdl B → On F.sitesᶜ B →
    dist B (A t) ≤ η → δ * exc U (A t ⊔ probe F y t) ≤ area y * (sections B t (1 + 2 * δ - M) - sections B t (1 + δ - M) + (4 * M + 1 + δ) * η) := by
  obtain ⟨s, -, z⟩ := m.zeros
  filter_upwards [z.count w m.bdl e, fine w e] with y z f
  filter_upwards [z] with t z B b off near
  have q : IsSubbundlePair B ⊤ := ⟨b, Class.top _, le_top⟩
  have slope := h0_add_le q ((1 + δ - M) * exp t.1) ((1 + 2 * δ - M) * exp t.1)
  generalize hu : -((1 + δ - M) * exp t.1) = u at slope
  have o' := on_step q off (Class.top _) u
  specialize z (-(1 + δ - M)) _ (bundle_step q u) o'
  rw [neg_mul, hu, (slopesLe_step q u).h0_eq (subquotient_step_right q u) (by simp)] at z
  have a := f.pos
  grw [excess_mono₃ le_rfl (le_step q u), excess_le_dist₂ (A t), dist_comm, near] at z
  have k : δ * exc (step B ⊤ u) B ≤ sections B t (1 + 2 * δ - M) - sections B t (1 + δ - M) := by
    rw [sections, sections, ← sub_div, le_div_iff₀ (exp_pos _), excess_of_ge₂ (le_step q u)]; linarith
  grw [f.excess_sup_probe_le U o' (o t), excess_triangle₄ _ B (A t), excess_le_dist₂ B, near]
  linear_combination z + area y * k

include f c p

theorem eventually_mark (e : 0 < η) : ∀ᶠ x in thinStripFilter, ∀ M U, Marked F A ψ η H M U → ∀ᶠ s in Posn.atBot,
    ∃ V ≤ U, Marked F A ψ η H (M + area x) V ∧ rk U ≤ rk V + exc U (A s ⊔ probe F x s) + area x * η := by
  classical
  filter_upwards [zeros_mark f w e, fine w e] with x z fx M U ⟨mem, bdl, low, ⟨S, eq, marks⟩, r, neg, zeros⟩
  filter_upwards [Posn.atBot_le_cocompact z, c η e, Posn.atBot_le_cocompact ((fx.profile 0).eventually_disjoint p), Posn.eventually_le_atBot (r - sideOf x.1),
    Posn.tendsto_fst_atBot.eventually ((tendsto_exp_atBot.const_mul (1 + η)).eventually_le_const (u := η) (by simpa))] with s z h apart far tiny
  obtain ⟨C, m, b, off, near, l⟩ := h.exists_off F.countable (o s)
  have k := Bdl.sup b (fx.testElement_mem_class s); have := fx.pos; have := sideOf_pos fx.long
  refine ⟨U ⊓ (C ⊔ probe F x s), inf_le_left, ⟨Class.inf _ mem (Class.sup _ m (F.K_mem _)), Bdl.inf bdl k, ?_,
    ⟨insert (strip s x.1 x.2, C) S, by simp [← eq, Factor.marked, inf_comm], Finset.forall_mem_insert .. |>.2 ⟨⟨⟨fx.profile s, off⟩, by simpa using apart⟩, marks⟩⟩,
    s.1, by linarith, zeros.inf (z C off ((excess_le_dist₂ ..).trans near)) (by linarith) (by linarith) (by linarith)⟩, ?_⟩
  · grw [ht_inf_le bdl k, fx.ht_sup b off, ← rk_nonneg C, sub_zero, tiny, l, low, exp_zero]; linarith
  · have h := fx.excess_sup_probe_le U (o s) off s
    grw [excess_le_dist₂ (A s), dist_comm, near, excess_eq_rank_sub_rank_inf₂] at h; linarith

theorem Marked.add (m : Marked F A ψ η H M U) (e : 0 < η) (n : 0 ≤ M) (d : 0 < δ) : ∃ V, Marked F A ψ η H (M + δ) V ∧ ∀ᶠ t in Posn.atTop, ∀ B, Bdl B →
    On F.sitesᶜ B → dist B (A t) ≤ η → rk U ≤ rk V + sections B t (1 + 2 * δ - M) - sections B t (1 + δ - M) + (4 * (M + δ) + 1) * η := by
  obtain ⟨x, ⟨k, hk⟩, fx, mark, rate⟩ := ((frequently_dvd d).and_eventually ((fine w e).and ((eventually_mark f c o w p e).and (m.rate o w e n d)))).exists
  have a := fx.pos
  obtain ⟨ρ, lim⟩ : ∃ ρ, Tendsto (fun t => exc U (A t ⊔ probe F x t)) (cocompact Posn) (𝓝 (area x * ρ)) :=
    ⟨_, by rw [mul_div_cancel₀ _ a.ne']; exact (IsFn.const m.mem).tendsto_excess₂ (f.sup (.K_strip F x.1 fx.thick.le))⟩
  have all (j : ℕ) : ∃ V ≤ U, Marked F A ψ η H (M + j * area x) V ∧ rk U ≤ rk V + j * area x * (ρ + 2 * η) := by
    induction j with
    | zero => exact ⟨U, by simpa⟩
    | succ j ih =>
      obtain ⟨V, l, v, r⟩ := ih
      obtain ⟨s, ⟨X, l', v', r'⟩, h⟩ := ((mark _ V v).and (Posn.atBot_le_cocompact (lim.eventually_le_const (u := area x * (ρ + η)) (by nlinarith)))).exists
      exact ⟨X, l'.trans l, by simpa [add_mul, add_assoc] using v', by push_cast; linarith [excess_mono₃ l (le_refl (A s ⊔ probe F x s))]⟩
  obtain ⟨V, -, v, r⟩ := hk ▸ all k
  refine ⟨V, v, ?_⟩
  filter_upwards [rate, (lim.mono_left Posn.atTop_le_cocompact).eventually_const_le (u := area x * (ρ - η)) (by nlinarith)] with t rate h B b off near
  exact le_of_mul_le_mul_left (by linear_combination rate B b off near + δ * h + area x * r) a

theorem exists_marked (c' : HeightApproxAtTopCost Θ.field H' A) (n : 0 < M) (e : 0 < ε) : ∃ η ∈ Ioc 0 ε, ∃ U, Marked F A ψ η H M U ∧ grk A - H' - ε ≤ rk U := by
  obtain ⟨N, N₀, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat M).eventually_lt_const (half_pos e))).exists
  obtain ⟨δ, d, l, rfl⟩ : ∃ δ > 0, δ < ε / 2 ∧ N * δ = M := ⟨_, by positivity, big, by field_simp⟩
  obtain ⟨η, e', small⟩ := exists_small (fun η => 2 * δ + N * ((4 * (N * δ) + 1) * η) + 3 * η) ε (by linarith)
  have all k (l : k ≤ N) : ∃ U, Marked F A ψ η H (k * δ) U ∧ ∀ᶠ t in Posn.atTop, ∀ B, Bdl B → On F.sitesᶜ B → dist B (A t) ≤ η →
      1 ≤ rk U + sections B t (1 + 2 * δ) - sections B t (1 + 2 * δ - k * δ) + k * ((4 * (N * δ) + 1) * η) := by
    induction k with
    | zero => exact ⟨⊤, ⟨Class.top _, Class.top _, by simp, ⟨∅, by simp [Factor.marked]⟩, 0, le_rfl, by simpa using .top⟩, by simp⟩
    | succ k ih =>
      obtain ⟨U, u, r⟩ := ih (by omega)
      obtain ⟨V, v, r'⟩ := u.add f c o w p e' (by positivity) d
      refine ⟨V, by simpa [add_mul], ?_⟩
      filter_upwards [r, r'] with t r r' B b off near
      rify at l; rw [Nat.cast_succ, show 1 + 2 * δ - (k + 1) * δ = 1 + δ - k * δ by ring]
      linear_combination r B b off near + r' B b off near + 4 * δ * η * l
  obtain ⟨U, u, r⟩ := all N le_rfl
  obtain ⟨t, r, low, rank⟩ := (r.and ((c' η e').and ((f.tendsto_rk.mono_left Posn.atTop_le_cocompact).eventually_const_le (sub_lt_self _ e')))).exists
  obtain ⟨B, -, b, off, near, low⟩ := low.exists_off F.countable (o t)
  specialize r B b off near
  grw [sections, sections, ← h0_nonneg ⟨b, Class.top _, le_top⟩ ((_ - _) * _), h0_top b (by positivity), low, mul_right_comm, ← add_mul] at r
  have : rk (A t) ≤ rk B + η := by
    grw [← near, dist_comm, ← excess_le_dist₂, exc, ← rk_mono le_sup_left]; simp
  simp at r
  exact ⟨η, ⟨e', by linarith [show 0 ≤ N * ((4 * (N * δ) + 1) * η) by positivity]⟩, U, u, by nlinarith [rk_nonneg B]⟩

theorem exists_polynomials (c' : HeightApproxAtTopCost Θ.field H' A) (n : 1 ≤ M) (l : mass ψ ≤ 1) (e : 0 < ε) : ∃ U, Θ.field U ∧ Bdl U ∧ ht U ≤ 2 * M * (H + ε) ∧
    grk A - H' - ε ≤ rk U ∧ mass ψ * rk U ≤ exc U (F.K ψ) ∧ ∀ᶠ y in thinStripFilter, ∀ᶠ t in Posn.atTop, ∀ B, Bdl B → On F.sitesᶜ B →
      exc U (B ⊔ probe F y t) ≤ area y * (2 * exc (A t) B + ht B / (M * exp t.1) + ε) := by
  obtain ⟨η, ⟨e', small⟩, U, u, r⟩ := exists_marked f c o w p c' (M := M + 1) (ε := ε / 7) (by positivity) (by positivity)
  obtain ⟨s, -, z⟩ := u.zeros
  have := c.nonneg
  refine ⟨U, u.mem, u.bdl, u.ht_le.trans (by gcongr ?_ * ?_ <;> linarith), by linarith, u.fills w p l, ?_⟩
  filter_upwards [z.count w u.bdl e', fine w e] with y z fy
  filter_upwards [z] with t z B b off
  specialize z 0 B b off
  have := fy.pos; have := exc_nonneg (A t) B
  simp [h0_top b le_rfl] at z
  have k : M * (ht B / (M * exp t.1)) = ht B / exp t.1 := by field_simp
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le n)
  linear_combination z + area y * ((exc (A t) B + 4 * η) * n - k + 7 * M * small)

end RankTwoForms.Square.Narrow
