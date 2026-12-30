import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.KernelWords
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Minimisers

noncomputable section

namespace SteinbergRankThree.Hodge.Form
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls Letters

variable {Ω : Lin} [Tensor Ω] (V : Variety Ω) {Q Q' : Sys Ω} {ε : ℝ}

def IsConst (Q : Sys Ω) : Prop := ∃ C, V.const C ∧ C ≠ ⊥ ∧ sys C ⊥ = Q

def SubsystemCodimAtPointsLe (s J ε : ℝ) (r : ℕ) (c : ℝ) (X : Sys Ω) : Prop := ∀ C : Sys Ω, C.IsSub V.const X → ∃ Q K, IsConst V Q ∧
  Vanishes V s J (ε * (X * Q).rank) (C * Q) K ∧
    ∀ᶠ E in lists V.points.generic r, (C * Q).size - (K E).size ≤ c * ((C * Q).rank + ε * (X * Q).rank)

def CodimAtPointsGeCost (s J δ : ℝ) (r : ℕ) (c : ℝ) (X : Sys Ω) : Prop := ∀ Q K, IsConst V Q → Vanishes V s J (δ * (X * Q).rank) (X * Q) K →
  ∀ᶠ E in lists V.points.generic r, c * (X * Q).rank ≤ (X * Q).size - (K E).size

section
variable {V}

theorem IsConst.one : IsConst V 1 := ⟨⊤, Class.top _, fun h => by simpa [Sys.one_def, h] using Sys.rank_one (Ω := Ω), rfl⟩

theorem IsConst.mul (h : IsConst V Q) (h' : IsConst V Q') : IsConst V (Q * Q') := by
  obtain ⟨⟨C, c, z, rfl⟩, C', c', z', rfl⟩ := And.intro h h'
  exact (Sys.exists_const_mul c z c' z').imp fun _ h => ⟨h.1, h.2.1, h.2.2.symm⟩

theorem IsConst.over {F} (h : IsConst V Q) : Q.Over V.const F := let ⟨_, c, z, e⟩ := h; e ▸ Sys.over_const c z

theorem CodimAtPointsGeCost.le {s J δ r c X K} (h : CodimAtPointsGeCost V s J δ r c X) (v : Vanishes V s J (δ * X.rank) X K) :
    ∀ᶠ E in lists V.points.generic r, c * X.rank ≤ X.size - (K E).size := by simpa using h 1 K .one (by simpa)

end

variable [Complete Ω]

def cost : ℝ := V.cost_exists_hasPointCodim.choose
theorem cost_has_pointCodimConstant : V.HasCostPointCodim (cost V) := V.cost_exists_hasPointCodim.choose_spec

def tolerance (j : ℕ+) : ℝ := ((cost_has_pointCodimConstant V).cheap (ε := (j : ℝ)⁻¹ / 2) (by positivity)).choose
theorem tolerance_pos (j) : 0 < tolerance V j := ((cost_has_pointCodimConstant V).cheap (by positivity)).choose_spec.1

structure Wide (j : ℕ+) (w s R J : ℝ) : Prop where
  cheap {X} : V.Narrow X R (tolerance V j) → ∀ᶠ p in V.pads w, ∀ r, SubsystemCodimAtPointsLe V s J (j : ℝ)⁻¹ r (r * (cost V * p.2 * s ^ 2)) (p.1 * X)
  dear : ∀ᶠ p in V.pads w, V.points.VanishingCodimGe p.1 s (cost V * p.2 * s ^ 2) (J * (cost V * p.2 * s ^ 2)) ((1 - (j : ℝ)⁻¹) * (cost V * p.2 * s ^ 2))

theorem eventually_wide (j : ℕ+) : ∀ᶠ ρ in atTop, ∀ R, ∀ᶠ s in atTop, ∀ᶠ J in atTop, Wide V j (ρ * s) s (R * s) J := by
  have e : 0 < (j : ℝ)⁻¹ := by positivity
  have b := (cost_has_pointCodimConstant V).pos
  filter_upwards [((cost_has_pointCodimConstant V).cheap (half_pos e)).choose_spec.2, (cost_has_pointCodimConstant V).dear e, eventually_gt_atTop 0] with ρ c d ρ0 R
  filter_upwards [c R, d, eventually_gt_atTop 0] with s c ⟨Λ, l, d⟩ s0
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Λ / (cost V * s ^ 2))] with J J0 big
  refine ⟨fun {X} x => ?_, ?_⟩
  · filter_upwards [c X x ((j : ℝ)⁻¹ / 2 / J) (by positivity), V.pad_over (mul_pos ρ0 s0)] with p c ⟨o, p0⟩ r
    rintro _ ⟨C, N, A, k, le, rfl, q⟩
    obtain ⟨n, a, -⟩ := Sys.over_sys.1 (q ▸ o.mul x.1)
    obtain ⟨Q, B, Y, kq, z, -, iA, iC, f, -, y, ly, u, v, w⟩ := c N A C q k le
    have m : sys C A * sys Q ⊥ = sys (C ⊓ Q) A := by
      obtain ⟨⟨S, _, _⟩, T, _, _⟩ := And.intro iA iC
      rw [sys_mul (S := S ∪ T), sup_bot_eq] <;> sites
    refine ⟨_, fun E => sys (meet (C ⊓ Q) Y E) A, ⟨Q, kq, z, rfl⟩, ?_⟩
    simp only [m, ← q, Sys.rank_mul, Sys.rank_sys, Sys.size_sys, excess_bot₂]
    refine ⟨Small.vanishes ⟨J0.le, V.const.inf k kq, a, y, ly, B, f, ?_⟩, (eventually_excess_meet_le w r).mono fun E h => ?_⟩
    · grw [positiveOrderDefect_eq_defect s0, u, v]; exact le_of_eq (by field)
    · have := exc_nonneg N A
      have := rk_nonneg Q
      grw [← excess_of_ge₂ meet_le, h, half_le_self e.le, ← Sys.rank_sys (C ⊓ Q), ← m]
      simp only [Sys.rank_mul, Sys.rank_sys, excess_bot₂]; linarith
  · filter_upwards [d, V.pad_over (mul_pos ρ0 s0)] with p d ⟨_, p0⟩
    exact d.mono s0 le_rfl le_rfl (by positivity) (by grw [← big]; exact le_of_eq (by field)) le_rfl

structure Packing where
  r : ℕ → ℕ+
  J : ℕ → ℕ

namespace Packing
variable (P : Packing)

omit [Complete Ω] in
abbrev lists (n : ℕ) := Form.lists V.points.generic (P.r n)

variable {V} (𝓕 : Family V)

abbrev generic := seqs 𝓕.𝒰 fun n => (P.lists V n : Filter (List V.points.Pt))

def order (t : ℝ) (n : ℕ) : ℝ := t * 𝓕.unit n / √(cost V * P.r n)

def Thin : Prop := ∀ (j : ℕ+) (C : ℕ) (η t : {t : ℚ // 0 < t}), ∀ᶠ n in 𝓕.𝒰,
  Wide V j (η * 𝓕.unit n) (P.order 𝓕 t n) (C * 𝓕.unit n) (P.J n)

theorem order_pos {t : ℝ} (p : 0 < t) (n) : 0 < P.order 𝓕 t n := by
  have := (cost_has_pointCodimConstant V).pos; have := 𝓕.unit_pos n; unfold order; positivity

theorem mass (t κ : ℝ) (n) : P.r n * (cost V * κ * P.order 𝓕 t n ^ 2) = t ^ 2 * (κ * 𝓕.unit n ^ 2) := by
  have := (cost_has_pointCodimConstant V).pos
  rw [order, div_pow, Real.sq_sqrt (by positivity)]; field

theorem order_scale {k : ℕ → ℕ} (p : ∀ n, 0 < k n) (t n) : P.order (𝓕.scale k) t n = k n * P.order 𝓕 t n := by
  rw [order, 𝓕.unit_scale p, order]; ring

theorem exists_thin : ∃ P : Packing, P.Thin 𝓕 := by
  have b := (cost_has_pointCodimConstant V).pos
  obtain ⟨a, h⟩ := exists_diagonal (l := (𝓕.𝒰 : Filter ℕ)) (C := ℕ+ × {η : ℚ // 0 < η} × ℕ × {t : ℚ // 0 < t}) (A := fun _ => ℕ+ × ℕ)
    (p := fun c n a => Wide V c.1 (c.2.1 * 𝓕.unit n) (c.2.2.2 * 𝓕.unit n / √(cost V * a.1)) (c.2.2.1 * 𝓕.unit n) a.2) fun s => by
      suffices ∀ c ∈ s, ∀ᶠ r : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ J : ℕ in atTop,
          Wide V c.1 (c.2.1 * 𝓕.unit n) (c.2.2.2 * 𝓕.unit n / √(cost V * r)) (c.2.2.1 * 𝓕.unit n) J by
        simp only [← eventually_all_finset] at this
        obtain ⟨r, h, p⟩ := (this.and (eventually_gt_atTop 0)).exists
        exact h.mono fun n h => let ⟨J, h⟩ := h.exists; ⟨(⟨r, p⟩, J), h⟩
      rintro ⟨j, ⟨η, w⟩, C, t, p⟩ -
      filter_upwards [((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop b)).atTop_div_const
        (show (0 : ℝ) < t / η by positivity)).eventually (eventually_wide V j), eventually_gt_atTop 0] with r h r0
      filter_upwards [(𝓕.large.const_mul_atTop (show 0 < t / √(cost V * r) by positivity)).eventually (h (C * √(cost V * r) / t))] with n h
      filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with J h
      simp only [Function.comp] at h
      convert h using 1 <;> field
  exact ⟨⟨fun n => (a n).1, fun n => (a n).2⟩, fun j C η t => h (j, η, C, t)⟩

variable {P 𝓕}

theorem Thin.slow (h : P.Thin 𝓕) : ∀ᶠ k in 𝓕.slow, P.Thin (𝓕.scale k) := by
  simp only [Thin, eventually_countable_forall]
  intro j C ⟨η, w⟩ ⟨t, p⟩
  filter_upwards [slow_pos, slow_of_eventually (p := fun m n => Wide V j (↑(m * η) * 𝓕.unit n) (P.order 𝓕 ↑(m * t) n) (↑(m * C) * 𝓕.unit n) (P.J n))
    ((eventually_gt_atTop 0).mono fun m z => h j (m * C) ⟨m * η, by positivity⟩ ⟨m * t, by positivity⟩)] with k z h
  refine h.mono fun n h => ?_
  simp only [order, 𝓕.unit_scale z] at h ⊢
  convert h using 1 <;> push_cast <;> ring

end Packing
end SteinbergRankThree.Hodge.Form
