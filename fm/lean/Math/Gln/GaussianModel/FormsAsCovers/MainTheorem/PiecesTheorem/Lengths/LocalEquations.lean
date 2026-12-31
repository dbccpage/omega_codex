import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.BandRing
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] {R : Residues k Z} {ν : Measure Z} [IsFiniteMeasure ν] {f g : Z → ℝ} {ε η : ℝ}

namespace Residues

@[scoped fun_prop] theorem integrable (h : Continuous f) : Integrable f ν := h.integrable_of_hasCompactSupport (.of_compactSpace f)

@[scoped fun_prop] theorem integrable_norm {E : Type} [NormedAddCommGroup E] {f : Z → E} (h : Continuous f) : Integrable (‖f ·‖) ν := integrable h.norm

theorem integral_le (l : ∀ σ, f σ ≤ g σ) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : integral ν f ≤ integral ν g :=
  integral_mono (integrable a) (integrable b) l

variable (ν) in
def lack (x : R.ring) : ℝ := integral ν (1 - ‖R.res · x‖)

theorem lack_eq (x : R.ring) : lack ν x = ν.real .univ - integral ν (‖R.res · x‖) := by rw [lack, integral_sub (by fun_prop) (by fun_prop)]; simp

namespace Box
variable {m s t : ℝ} (J : R.Box m) {x y : R.ring} {n : ℕ}

theorem K_zero (p : 0 ≤ m) : J.K 0 = ⊤ := eq_of_le_of_rk_le le_top (by simp [J.rk_K ⟨le_rfl, p⟩])

theorem corank_le (p : 0 < m) (x) : 1 - ‖J.ρ x‖ ≤ lack R.μ x := by
  have := (J.layer x le_rfl p.le le_rfl).trans ((excess_le_rk₂ ..).trans (rk_mono img_le_range))
  rw [lack_eq, probReal_univ]; gcongr; simpa [p.ne'] using this

variable {J}

theorem Generates.mono (h : J.Generates t ε n x) (l : ε ≤ η) : J.Generates t η n x := ⟨fun p => (h.into p).trans l, by linarith [h.onto]⟩

theorem generates_one : J.Generates t ε 1 x ↔ (∀ s ≥ 0, exc (img (J.ρ x) (J.K s)) (J.K (s + t)) ≤ ε) ∧ 1 - t / m - ε ≤ ‖J.ρ x‖ :=
  ⟨fun h => ⟨fun _ p => by simpa using h.into p, by simpa using h.onto⟩, fun h => ⟨fun p => by simpa using h.1 _ p, by simpa using h.2⟩⟩

theorem Generates.square {v} (h : J.Generates t ε n x) (q : Squares n x v) : J.Generates t ε 1 v :=
  generates_one.2 ⟨fun _ p => (q.excess_img_le_mul_of_squares (J.keeps · _) (J.keeps · _)).trans (h.into p), q.norm J.ρ ▸ h.onto⟩

theorem Generates.add (h : J.Generates t ε 1 x) (l : ‖y.1‖ ≤ η) : J.Generates t (ε + η) 1 (x + y) := by
  replace l := (J.norm_le y).trans l
  rw [generates_one, map_add] at *
  exact ⟨fun s p => by grw [img_add_le, excess_sup_le₂, h.1 s p, excess_le_rk₂, rk_mono img_le_range, Op.rk_range, l], by linarith [norm_le_add_norm_add (J.ρ x) (J.ρ y)]⟩

theorem Generates.mul (h : J.Generates s ε 1 x) (j : J.Generates t η 1 y) (p : 0 ≤ t) : J.Generates (s + t) (ε + η) 1 (x * y) := by
  rw [generates_one] at *
  rw [map_mul, add_div]
  refine ⟨fun r q => ?_, by linarith [rank_sylvester (J.ρ x) (J.ρ y)]⟩
  grw [img_mul, excess_triangle₄ _ (img (J.ρ x) (J.K (r + t))), Stable.exc_img_img_le, j.1 r q, add_comm s, ← add_assoc, h.1 _ (add_nonneg q p), add_comm]

theorem Generates.smul (h : J.Generates t ε n x) (g : Laurent.Sym) : J.Generates t ε n (g • x) := by
  have fix (t) := (on_even_iff Set.countable_empty).1 (by simpa using J.lies t) g (by simp)
  exact ⟨fun {s} p => by rw [J.smul g rfl, ← fix s, ← fix (s + t), img_smul]; simpa using h.into p, by rw [J.smul g rfl, rank_smul]; exact h.onto⟩

end Box
end Residues

namespace Banded
variable (B : Banded k Z G) {α : Type} {l : Filter α} {s t δ : ℝ≥0}

abbrev depth (m : ℕ) (x : B.ring) : ℝ := ‖(B.box m).ρ x‖

def conj (g : G) : B.ring →+* B.ring := (B.act g).toRingHom.restrict _ _ fun x m => B.act_mem g ⟨x, m⟩

def eqs (t : ℝ≥0) : Filter B.ring := 𝓟 {u | IsUnit u.1} ⊓ ⨅ (m) (ε > 0), 𝓟 {u | (B.box m).Generates t ε 1 u}

variable {B} {u v : α → B.ring}

theorem tendsto_localEquations_iff : Tendsto u l (B.eqs t) ↔ (∀ᶠ i in l, IsUnit (u i).1) ∧ ∀ m, ∀ ε > 0, ∀ᶠ i in l, (B.box m).Generates t ε 1 (u i) := by
  simp only [eqs, tendsto_inf, tendsto_iInf, tendsto_principal]; rfl

theorem eventually_unit : ∀ᶠ u in B.eqs t, IsUnit u.1 := (tendsto_localEquations_iff.1 tendsto_id).1

theorem eventually_generates (m) (p : 0 < ε) : ∀ᶠ u in B.eqs t, (B.box m).Generates t ε 1 u := (tendsto_localEquations_iff.1 tendsto_id).2 m ε p

theorem tendsto_localEquations_mul (a : Tendsto u l (B.eqs s)) (b : Tendsto v l (B.eqs t)) : Tendsto (fun i => u i * v i) l (B.eqs (s + t)) := by
  rw [tendsto_localEquations_iff] at *
  exact ⟨(a.1.and b.1).mono fun _ h => h.1.mul h.2, fun m ε p => ((a.2 m _ (half_pos p)).and (b.2 m _ (half_pos p))).mono fun _ h => add_halves ε ▸ h.1.mul h.2 t.2⟩

variable (B) in
theorem exists_seq_tendsto_localEquations (g t) : ∃ u : ℕ → _, Tendsto u atTop (B.eqs t) ∧ Tendsto (B.conj g <| u ·) atTop (B.eqs t) := by
  obtain rfl | pos := eq_zero_or_pos t
  · have : Tendsto (fun _ : ℕ => 1) atTop (B.eqs 0) := tendsto_localEquations_iff.2 ⟨by simp, fun m ε p => .of_forall fun _ => Box.generates_one.2 (by simp [p.le])⟩
    exact ⟨_, this, by simpa⟩
  have (M : ℕ) : ∃ u : B.ring, IsUnit u.1 ∧ ∀ m ≤ M, ∀ v ∈ [u, B.conj g u], (B.box m).Generates t (1 / (M + 1) + (t + 1) / (M + 1)) 1 v := by
    obtain ⟨n, x, row, h⟩ := B.equation g M pos M.one_div_pos_of_nat
    obtain ⟨v, q⟩ := row.exists_square
    obtain ⟨y, unit, small⟩ := exists_invertible v
    replace small : ‖y.1‖ ≤ (t + 1) / (M + 1) := by
      rw [add_div]; linarith [show 1 - t / (M + 1 : ℝ) - _ ≤ _ from (h M le_rfl).1.onto, q.norm (B.box M).ρ, (B.box M).norm_le v]
    have q' : Squares n (B.conj g x) (B.conj g v) :=
      ⟨let ⟨a, b, e⟩ := q.eq; ⟨(B.conj g <| a ·), (B.conj g <| b ·), by simp [e]⟩, fun φ => q.norm (φ.comp _)⟩
    exact ⟨_, unit, fun m l => by simpa using And.intro (((h m l).1.square q).add small) (((h m l).2.square q').add (y := B.conj g y) ((OpHom.rank_map ..).trans_le small))⟩
  choose u unit h using this
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have key (m ε) (p : 0 < ε) : ∀ᶠ M in atTop, ∀ v ∈ [u M, B.conj g (u M)], (B.box m).Generates t ε 1 v := by
    filter_upwards [eventually_ge_atTop m, (lim.add (lim.const_mul (t + 1 : ℝ))).eventually_le_const (u := ε) (by simpa)] with M a b v c
    exact (h M m a v c).mono (by rwa [mul_one_div] at b)
  exact ⟨u, tendsto_localEquations_iff.2 ⟨.of_forall unit, fun m ε p => (key m ε p).mono (by simp +contextual)⟩,
    tendsto_localEquations_iff.2 ⟨.of_forall fun M => (unit M).map (B.act g), fun m ε p => (key m ε p).mono (by simp +contextual)⟩⟩

instance : (B.eqs t).NeBot := (B.exists_seq_tendsto_localEquations 1 t).elim fun _ h => h.1.neBot

theorem tendsto_smul_localEquations (g : B.ring → Laurent.Sym) : Tendsto (fun u => g u • u) (B.eqs t) (B.eqs t) :=
  tendsto_localEquations_iff.2 ⟨eventually_unit.mono fun _ u => u.map (MulSemiringAction.toRingHom ..), fun m _ p => (eventually_generates m p).mono fun _ h => h.smul _⟩

theorem frequently_commute (x) : ∃ᶠ u in B.eqs t, Commute u x := by
  choose g h using fun u : B.ring => exists_apart_copy u x
  exact (tendsto_smul_localEquations g).frequently (.of_forall fun u => commute (h u))

theorem eventually_miss (t) (pos : 0 < δ) (p : 0 < ε) : ∀ᶠ u in B.eqs (t + δ) ×ˢ B.eqs t, ∀ a, integral B.μ (B.miss (a * u.1) u.2) ≤ ε := by
  obtain ⟨m, le⟩ := exists_nat_ge (t + δ : ℝ)
  have q : 0 < δ / (m + 1) * ε / 3 := by positivity
  filter_upwards [(eventually_generates m q).prod_mk (eventually_unit.and (eventually_generates m q))] with ⟨u, v⟩ ⟨x, unit, y⟩ a
  obtain ⟨h, e, l⟩ := exists_solution (a * u) unit
  set J := B.box m
  have ⟨t0, δ0⟩ := And.intro t.coe_nonneg δ.coe_nonneg
  rw [Box.generates_one] at x y
  replace x := x.1 0 le_rfl
  have layer := J.layer h le_rfl δ0 (by linarith)
  rw [J.K_zero (by positivity), img_top] at layer x
  have deep : exc (img (J.ρ v) (J.ρ h).range) (J.K (δ + t)) ≤ exc (J.ρ u).range (J.K (0 + ↑(t + δ))) := by
    grw [img_range, ← map_mul, ← e, map_mul, Op.range_mul_le, map_mul, ← img_range, zero_add, add_comm t]
    exact (excess_mono₃ le_rfl (J.keeps ..)).trans (Stable.exc_img_img_le ..)
  have all := Stable.exc_img_img_le (J.ρ v) ⊤ ((J.ρ h).range ⊔ J.K δ)
  rw [img_top, img_sup, excess_of_ge₂ (a := ⊤) le_top] at all
  have rank := rk_le_rk_add_excess (J.ρ v).range (J.K (δ + t))
  grw [excess_triangle₄ _ (_ ⊔ _), all, excess_sup_le₂, deep, x, y.1 _ δ0, J.rk_K ⟨by positivity, by linarith⟩, rk_le_one ⊤, Op.rk_range, add_div] at rank
  refine (integral_le l).trans (le_of_mul_le_mul_left ?_ (show 0 < δ / (m + 1 : ℝ) by positivity))
  rw [sub_zero, excess_eq_rank_sub_rank_inf₂] at layer
  linarith [y.2, rk_sup_add_inf (J.ρ h).range (J.K δ), J.rk_K (t := δ) ⟨δ0, by linarith⟩]

end Banded
end FormsAsCovers.Summit.Prime
