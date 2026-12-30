import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Folner
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.CellPackings

namespace SteinbergRankThree.Separation.SeparatingCoordinate
open Filter Topology

variable {X Y Y' : Type*} [AddCommGroup Y] [TopologicalSpace Y] [AddCommGroup Y'] [TopologicalSpace Y'] {l : Filter X} {c R : ℝ}

def Steady (F : X → Y → ℝ) : Prop := ∀ ε > 0, ∀ᶠ t in 𝓝 0, ∀ x u, |F x (u + t) - F x u| ≤ ε

namespace Steady
variable {F : X → Y → ℝ} {f : Y → ℝ} (h : Steady F)
include h

theorem limit [l.NeBot] (k : ∀ u, Tendsto (F · u) l (𝓝 (f u))) : Steady fun _ : Unit => f := fun ε e =>
  (h ε e).mono fun _ i _ u => le_of_tendsto' ((k _).sub (k u)).abs (i · u)

theorem comp (φ : Y' →+ Y) (c : Continuous φ) : Steady fun x u => F x (φ u) := fun ε e => by
  simpa only [map_add] using ((c.tendsto' 0 0 φ.map_zero).eventually (h ε e)).mono fun _ i x u => i x (φ u)

variable [IsTopologicalAddGroup Y]

theorem eventually_near (u : Y) {ε : ℝ} (e : 0 < ε) : ∀ᶠ v in 𝓝 u, ∀ x, |F x v - F x u| ≤ ε :=
  (((continuous_sub_right u).tendsto' u 0 (sub_self u)).eventually (h ε e)).mono fun _ i x => by simpa using i x u

theorem continuous (x) : Continuous (F x) := Metric.continuous_iff'.2 fun u _ e =>
  (h.eventually_near u (half_pos e)).mono fun _ i => (i x).trans_lt (half_lt_self e)

theorem eventually_le_mean [Datum] [l.NeBot] (k : ∀ u, Tendsto (F · u) l (𝓝 (f u))) {φ : Addr → Y} (a : Continuous φ)
    (lt : c < mean R fun t => f (φ t)) : ∀ᶠ x in l, c ≤ mean R fun t => F x (φ t) := by
  obtain ⟨ε, e, i⟩ : ∃ ε > 0, c + 3 * ε = mean R fun t => f (φ t) := ⟨_ / 3, div_pos (sub_pos.2 lt) three_pos, by ring⟩
  have near : ∀ᶠ y in l ×ˢ 𝓝ˢ ((φ <| re ·) '' Metric.closedBall 0 |R|), f y.2 ≤ F y.1 y.2 + 3 * ε :=
    ((isCompact_closedBall ..).image (by fun_prop)).mem_prod_nhdsSet_of_forall fun u _ =>
      (((k u).eventually_const_lt (sub_lt_self _ e)).prod_mk ((h.eventually_near u e).and ((h.limit k).eventually_near u e))).mono
        fun y ⟨a, b, c⟩ => show _ ≤ _ by linarith [abs_le.1 (b y.1), abs_le.1 (c ())]
  filter_upwards [near.curry] with x n
  linarith [mean_le_add_const (R := R) (f := fun t => f (φ t)) (g := fun t => F x (φ t)) (fun v m => n.self_of_nhdsSet _ ⟨v, by simpa, rfl⟩)
    (((h.limit k).continuous ()).comp a) ((h.continuous x).comp a)]

end Steady

variable [Datum]

def Sees (f : Addr × Addr → ℝ) (v : Addr) : Prop := ∃ r > 0, ∃ R, ∀ u, ∃ t, ‖t‖ ≤ R ∧ r ≤ f (u + re t, u + v + re t)

variable {f : Addr × Addr → ℝ}

theorem Sees.dilate {g : Addrˣ} {v} (h : Sees f (g * v)) : Sees (fun u => f (g * u.1, g * u.2)) v := by
  obtain ⟨r, p, R, h⟩ := h
  refine ⟨r, p, 3 * size g⁻¹.1 * R, fun u => ?_⟩
  obtain ⟨t, b, l⟩ := h (g * u)
  exact ⟨reLeft g⁻¹.1 t, by have := size_nonneg g⁻¹.1; grw [norm_reLeft_le, b], by simpa [mul_add] using l⟩

theorem Sees.exists_le_mean {v} (h : Sees f (re v)) (s : Steady fun _ : Unit => f) (b : ∀ u, f u ∈ Set.Icc 0 1) :
    ∃ O ∈ 𝓝 v, ∃ δ > 0, ∀ᶠ R in atTop, ∀ u, ∀ v' ∈ O, δ ≤ mean R fun t => f (u + t, u + re v' + t) := by
  obtain ⟨r, p, R₀, h⟩ := h
  have cf := s.continuous ()
  have cφ : Continuous fun x : RealAddress × RealAddress => (re x.2, re (x.1 - v) + re x.2) := by fun_prop
  obtain ⟨O, o, T, t, i⟩ := mem_nhds_prod_iff.1 ((cφ.tendsto' (v, 0) 0 (by simp)).eventually (s _ (half_pos p)))
  obtain ⟨ρ, q, t⟩ := Metric.nhds_basis_closedBall.mem_iff.1 t
  have R0 : 0 ≤ R₀ := let ⟨_, a, _⟩ := h 0; (norm_nonneg _).trans a
  obtain ⟨δ, d, e⟩ : ∃ δ > 0, r / 2 / ((R₀ + ρ) / ρ) ^ Module.finrank ℝ RealAddress = δ := ⟨_, by positivity, rfl⟩
  have one (u v') (m : v' ∈ O) : δ ≤ mean (R₀ + ρ) fun t => f (u + t, u + re v' + t) := by
    obtain ⟨w, a, l⟩ := h u
    rw [← e, div_le_iff₀' (by positivity)]
    refine le_trans (le_mean fun x n => ?_) (mean_le_mul_mean q (v := w) (by gcongr) fun _ => (b _).1)
    have := (abs_le.1 (@i (v', x) ⟨m, t (by simpa [abs_of_pos q] using n)⟩ () (u + re w, u + re v + re w))).1
    rw [show (_, _) + (_, _) = (u + (re w + re x), u + re v' + (re w + re x)) by simp only [Prod.mk_add_mk, map_sub]; congr 1 <;> abel] at this
    linarith
  refine ⟨O, o, δ - δ / 2, by linarith, (eventually_le_mean 1 (R₀ + ρ) (half_pos d)).mono fun R k u v' m => ?_⟩
  exact k _ (by fun_prop) (fun _ => (abs_of_nonneg (b _).1).trans_le (b _).2) _ fun w => by
    convert one (u + re w) v' m using 4 <;> abel_nf

end SteinbergRankThree.Separation.SeparatingCoordinate
