import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.TowerFiltration
import Gln.GaussianModel.AllRanks.Variety.Product

noncomputable section
namespace FormsAsCovers.Language
open Grand Grand.Variety Filter Topology FormsAsCovers.Tests

variable {K E : Type} [GaussianFoundations.Laurent.OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d) {D D' : Val E → ℝ} {Q : ℕ → Val E → ℝ}

structure Above (D : Val E → ℝ) (Q : ℕ → Val E → ℝ) : Prop where
  polytope (n) : IsPolytope (Q n)
  lim : ∀ ε > (0 : ℝ), ∀ᶠ n in late, ∀ G, D G ≤ Q n G ∧ Q n G ≤ D G + ε * X.H G

theorem above_self (p : IsPolytope D) : Above X D fun _ => D :=
  ⟨fun _ => p, fun _ o => .of_forall fun _ G => ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg o.le (X.H_nonneg G))⟩⟩

theorem exists_above (h : ∀ ε > (0 : ℝ), ∃ Q, IsPolytope Q ∧ ∀ G, |Q G - D G| ≤ ε * X.H G) : ∃ Q, Above X D Q := by
  choose Q p l using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  refine ⟨fun n => Q n + ((1 / (n + 1) : ℚ) : ℝ) • X.H, fun n => (p n).add (X.polytope.ratCast_smul (by positivity)), fun ε o => ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).eventually_le_const (half_pos o)] with n small G
  have a := abs_le.1 (l n G); have b := mul_le_mul_of_nonneg_right small (X.H_nonneg G)
  push_cast; dsimp; constructor <;> linarith

variable {X} in
theorem Above.smul (h : Above X D Q) {c : ℝ} (p : 0 ≤ c) : ∃ Q, Above X (c • D) Q := exists_above X fun ε o => by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos o) c
  obtain ⟨n, l⟩ := (h.lim δ δ0).exists
  obtain ⟨s, b⟩ := (h.polytope n).toric.exists_abs_le
  choose m _ le using X.absorbs
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (half_pos o) (2 * ∑ φ ∈ s, max (m φ) (m (-φ)))
  obtain ⟨q, u, v⟩ := exists_rat_btwn (lt_add_of_pos_right c η0)
  refine ⟨(q : ℝ) • Q n, (h.polytope n).ratCast_smul (mod_cast p.trans u.le), fun G => ?_⟩
  have H := X.H_nonneg G
  have b : |Q n G| ≤ 2 * ((∑ φ ∈ s, max (m φ) (m (-φ))) * X.H G) := (b G).trans <| by
    rw [Finset.sum_mul]; gcongr with φ
    rw [max_mul_of_nonneg _ _ H]; exact max_le_max (le φ G) (by simpa using le (-φ) G)
  calc |q * Q n G - c * D G| = |(q - c) * Q n G + c * (Q n G - D G)| := by ring_nf
    _ ≤ η * |Q n G| + c * (δ * X.H G) := by
      grw [abs_add_le, abs_mul, abs_mul, abs_of_nonneg p, abs_of_pos (sub_pos.2 u), abs_of_nonneg (sub_nonneg.2 (l G).1)]
      gcongr <;> linarith [l G]
    _ ≤ _ := by grw [b]; nlinarith

theorem vol_mono (l : D ≤ D') : X.vol D ≤ X.vol D' := ENNReal.toReal_mono (by simp [X.Rk_Γ]) (QuaternionForms.Rk.mono_left (X.Γ_mono l))

def tower : Tower K d (Val E) where
  E _ := E
  X _ := X
  Near := Above X
  polytope := Above.polytope
  zero := above_self X .zero
  add h k := ⟨fun n => (h.1 n).add (k.1 n), fun ε o => by
    filter_upwards [h.2 _ (half_pos o), k.2 _ (half_pos o)] with n a b G
    dsimp; constructor <;> linarith [a G, b G]⟩
  sup h k := ⟨fun n => (h.1 n).sup (k.1 n), fun ε o => by
    filter_upwards [h.2 _ o, k.2 _ o] with n a b G
    exact ⟨max_le_max (a G).1 (b G).1, (max_le_max (a G).2 (b G).2).trans (max_add_add_right ..).le⟩⟩
  smul h := h.smul
  vol := X.vol
  tendsto {D _} h := tendsto_order.2 ⟨fun _ l => (h.2 1 one_pos).mono fun _ k => l.trans_le (vol_mono X fun G => (k G).1), fun _ l =>
    let ⟨t, l, o⟩ := (((X.axioms.tendsto_vol D).eventually_lt_const l).and self_mem_nhdsWithin).exists
    (h.2 t o).mono fun _ k => (vol_mono X fun G => (k G).2).trans_lt l⟩
  narrow := by
    refine ⟨fun j => ((1 / (j + 1) : ℚ) : ℝ) • X.H, fun j _ => ((1 / (j + 1) : ℚ) : ℝ) • X.H, fun i j l _ G => mul_le_mul_of_nonneg_right (by gcongr) (X.H_nonneg G),
      fun j => ⟨above_self X (X.polytope.ratCast_smul (by positivity)), fun _ G => mul_nonneg (by positivity) (X.H_nonneg G), ?_⟩, fun D _ _ => ?_⟩
    · rw [X.vol_smul X.polytope (by positivity)]; exact mul_pos (by positivity) X.vol_pos
    · push_cast; simp only [add_comm _ D]
      exact (X.axioms.tendsto_vol D).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)

theorem mem_tower (p : IsPolytope D) : D ∈ (tower X).space.Convex := ⟨_, above_self X p⟩

def polarisation : (tower X).space.Convex := ⟨X.H, mem_tower X X.polytope⟩

end FormsAsCovers.Language
