import Gln.GaussianModel.RankTwo.Leaf.Columns.KernelSystems

noncomputable section
namespace RankTwoForms.Leaf.Column.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Congruence Rows
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (T : Setting K 𝓛) {A A' : G × Pt → K.Sub Unit}
  {L M N : K.Mod Unit} {r n η : ℝ} {t t' : ℚ} {j : ℕ} {α : Type} [Fintype α] {φ : G → ℝ}

theorem κ_pos : 0 < T.κ := sub_pos.2 T.inside

structure Level (t : ℚ) (j : ℕ) : Prop where
  lt : (t : ℝ) < T.ρ
  pos : 0 < t - T.S.critical + j
  cases : j = 0 ∨ j = 1 ∧ t < T.S.critical

structure Ordered (A : G × Pt → K.Sub Unit) (L : K.Mod Unit) (o : G → ℝ) (η : ℝ) : Prop where
  lattice : L ≋ ball 0
  tame : Tame o
  order : ∃ Y m ζ, 0 ≤ m ∧ (mean T.𝒰 fun g => max 0 (o g - T.orderOf A (T.V.emb Y) m g)) + m * ζ ≤ η ∧
    ∀ s ≥ 0, mean T.𝒰 (tubeLen (T.S.point T.ρ) A L (L ⊓ sub (T.V.emb Y) ⊔ twist s L)) ≤ s * ζ

def rise (t : ℚ) (A : G × Pt → K.Sub Unit) (L M : K.Mod Unit) (g : G) : ℝ :=
  (tubeExp (T.S.point t) A L M g - tubeExp (T.S.point T.ρ) A L M g) / (T.ρ - t)

abbrev Δ (t : ℚ) (j : ℕ) : (G → ℝ) → G → ℝ := lap T.V.p j (t - T.S.critical + j)

variable {T}

@[simp] theorem rise_self : T.rise t A L L = fun _ => 0 := by ext; simp [rise]

theorem rise_swap : T.rise t A L M = fun g => -T.rise t A M L g := by ext; simp only [rise, exp_swap L M]; ring

theorem Ordered.zero (w : L ≋ ball 0) : T.Ordered A L (fun _ => 0) 0 :=
  ⟨w, .const 0, ⊤, 0, 0, le_rfl, by simp [orderOf, tubeLen, len_of_le], by unfold tubeLen; simp [len_of_le, sup_assoc]⟩

theorem fold_lower {u : Angle → ℝ} {g} (e : ∀ x : Adele, u x = φ (g * slide x)) (p : RayPrime) (k) (x : Adele) : Leaf.fold p k u x = avg (p ^ k) φ (g * slide x) := by
  simp only [Leaf.fold, ← Angle.coe_add, e, avg, expect_eq_sum_div_card, card_range, Spin.pow_card, Spin.pow_step, slide_add, mul_assoc]

theorem laplace_lower {u : Angle → ℝ} {g} (e : ∀ x : Adele, u x = φ (g * slide x)) (p j r) (x : Adele) :
    laplace p j r u x = lap p j (r + j) φ (g * slide x) :=
  tsum_congr fun i => by rw [e, fold_lower e, step, add_right_comm r, div_eq_inv_mul]

theorem Sized.mean_le {X ν} (s : T.Sized X r ν) (a : Tame ν) (b : Tame φ) (c : ℝ) {u : G → Angle → ℝ}
    (h : ∀ η > 0, ∀ᶠ g in long, ∫ θ, u g θ ≤ c * (X.r g * ν g) + η) (e : ∀ g (x : Adele), u g x = φ (g * slide x)) :
    mean T.𝒰 φ ≤ c * (r * mean T.𝒰 ν) := by
  rw [← s.mean_mul a.2, ← Weight.const_mul]
  exact Tube.mean_le_of_long T.le b.3 (by simpa only [Tube.integral_circle, e] using h)

theorem lattice_mul (w : L ≋ ball 0) (w' : M ≋ ball 0) (h : Apart L M := by sites) : L * M ≋ ball 0 :=
  ⟨(smul_within w.1 h).trans w'.1, w'.2.trans (within_smul w.2 h)⟩

theorem lattice_move (w : L ≋ ball 0) (σ) : move σ L ≋ ball 0 := ⟨by simpa using w.1.move σ, by simpa using w.2.move σ⟩

namespace System
variable (h : T.System A r n)
include h

theorem tame_rise (t) (L M : K.Mod Unit) (w : L ≋ M := by within) : Tame (T.rise t A L M) := ((h.tame_exp t L M).sub (h.tame_exp _ L M)).div_const _

theorem periodic (l : t < T.S.critical) (w : L ≋ ball 0) (w' : M ≋ ball 0) (g) :
    avg T.V.p (tubeExp (T.S.point t) A L M) g = tubeExp (T.S.point t) A L M g := by
  obtain ⟨X, σ, _, -, -, -, rfl⟩ := h
  have e {L M : K.Mod Unit} (w : L ≋ ball 0) (w' : M ≋ ball 0) (g : G) :
      tubeLen (T.S.point t) (T.V.tube X) L M (g * slide T.V.p.inv) = tubeLen (T.S.point t) (T.V.tube X) L M (g * slide 0) := by
    simp only [← Tube.length_lower]
    refine (T.S.periodic (X.fn_fn g) ?_ ?_ l).eq <;> within
  refine avg_invariant (fun g => ?_) g
  simp [tubeExp, len_perm', e (lattice_move w _) (lattice_move w' _), e (lattice_move w' _) (lattice_move w _)]

theorem lipschitz (l : T.S.critical - 1 < t) (l' : t ≤ t') (w : L ≋ ball 0) (w' : M ≋ ball 0) :
    (mean T.𝒰 fun g => |tubeExp (T.S.point t') A L M g - tubeExp (T.S.point t) A L M g|) ≤ 2 * (r * n) * (t' - t) := by
  have a := ((h.tame_exp t' L M).sub (h.tame_exp t L M)).abs
  obtain ⟨X, σ, ν, s, b, k, rfl⟩ := h
  have : (0 : ℝ) ≤ t' - t := by simpa
  have := s.pos
  refine (s.mean_le b a (2 * (t' - t)) (fun η e => (T.S.lipschitz_long s.sharp (lattice_move w σ⁻¹) (lattice_move w' σ⁻¹) l l' e).mono
    fun g h => h.trans_eq (by ring)) fun g x => by simp only [Tube.exponent_lower, exp_perm]).trans ?_
  rw [mul_right_comm]; gcongr

theorem green (l : T.Level t j) (M L : α → K.Mod Unit) (o : α → G → ℝ) (w : N ≋ ball 0) (w' : ∀ i, M i ≋ ball 0) (k : ∀ i, T.Ordered A (L i) (o i) η)
    (b : Bdd φ) (le : ∀ g, ∃ i, φ g ≤ avg (T.V.p ^ j) (o i) g + avg (T.V.p ^ j) (T.rise t A (L i) (M i)) g - T.Δ t j (tubeExp (T.S.point t) A (M i) N) g) :
    mean T.𝒰 φ ≤ r * n + Fintype.card α * η := by
  have : Nonempty α := (le 1).nonempty
  have d := sub_pos.2 l.lt
  choose Y m ζ m₀ err tight using fun i => (k i).order
  let I i := L i ⊓ sub (T.V.emb (Y i)) ⊔ twist (m i * (T.ρ - t)) (L i)
  have hI i : I i ≤ L i := sup_le inf_le_left (twist_le _ (mul_nonneg (m₀ i) d.le))
  have wI i : I i ≋ L i := ⟨(hI i).within, _, le_sup_right⟩
  have wL i : L i ≋ M i := Comm.trans (k i).lattice (Comm.symm (w' i))
  let ψ i g := T.orderOf A (T.V.emb (Y i)) (m i) g + (tubeExp (T.S.point t) A (L i) (M i) g - tubeExp (T.S.point T.ρ) A (I i) (M i) g) / (T.ρ - t)
  let Φ i g := avg (T.V.p ^ j) (ψ i) g - T.Δ t j (tubeExp (T.S.point t) A (M i) (ball 0)) g
  let E i g := max 0 (o i g - T.orderOf A (T.V.emb (Y i)) (m i) g) + tubeLen (T.S.point T.ρ) A (L i) (I i) g / (T.ρ - t)
  have tΦ : Tame fun g => ⨆ i, Φ i g := .iSup fun i => (((h.tame_order _ (m₀ i)).add (((h.tame_exp _ _ _ (wL i)).sub
    (h.tame_exp _ _ _ (Comm.trans (wI i) (wL i)))).div_const _)).avg _).sub ((h.tame_exp _ _ _ (w' i)).lap l.pos _ _)
  have tE i : Tame (E i) := ((Tame.const 0).max ((k i).tame.sub (h.tame_order _ (m₀ i)))).add ((h.tame_len _ _ _ (wI i).2).div_const _)
  have key : (mean T.𝒰 fun g => ⨆ i, Φ i g) ≤ r * n := by
    obtain ⟨X, σ, ν, s, b, c, rfl⟩ := h
    let U i : Term F K Unit := ⟨move σ⁻¹ (M i), move σ⁻¹ (L i), perm σ⁻¹ (Y i), m i, m₀ i, lattice_move (w' i) _, lattice_move (k i).lattice _⟩
    obtain ⟨D, deep⟩ := (eventually_all.2 fun i => Tube.eventually_deep (U i)).exists
    have e (i g) (x : Adele) : (U i).order T.O (X.fn g) x + (U i).rise (X.fn g) T.V (T.S.point t) (T.S.point T.ρ) (T.ρ - t) x / (T.ρ - t) = ψ i (g * slide x) := by
      have : T.V.emb (Y i) = perm σ (T.V.emb (perm σ⁻¹ (Y i))) := by simp [← perm_mul]
      refine congrArg₂ _ ?_ ?_
      · rw [this, orderOf_tube, Term.order, Tube.short_lower]; simp [order, U]
      · simp [Term.rise, Term.inner, Tube.exponent_lower, exp_perm, U, I]
    refine le_trans ?_ ((one_mul _).trans_le (mul_le_mul_of_nonneg_left c s.pos.le))
    have p := l.pos
    obtain rfl | ⟨rfl, u⟩ := l.cases
    · refine s.mean_le b tΦ 1 (fun η z => (T.S.inside_long s.sharp D (by simpa using p) (Rat.cast_lt.1 l.lt) z).mono
        fun g h => (h U deep).trans_eq (by ring)) fun g x => ?_
      simp [e, laplace_lower (Tube.exponent_lower T.V X _ _ _ g), Φ, avg, Δ]
      simp [exp_perm, U]
    · refine s.mean_le b tΦ 1 (fun η z => (T.S.outside_long s.sharp D (by push_cast at p; linarith) u (Rat.cast_lt.1 l.lt) z).mono
        fun g h => (h U deep).trans_eq (by ring)) fun g x => ?_
      refine iSup_congr fun i => ?_
      rw [fold_lower (φ := ψ i) (g := g) fun x => e i g x]
      simp [laplace_lower (Tube.exponent_lower T.V X _ _ _ g), Φ, Δ, exp_perm, U]
  have tN := h.tame_exp t N (ball 0)
  refine (Weight.mono _ (fun g => ?_) b ((tΦ.add (tN.lap l.pos T.V.p j)).add ((Tame.sum univ tE).avg (T.V.p ^ j))).2).trans ?_
  · obtain ⟨i, le⟩ := le g
    have h₁ := le_ciSup (Set.finite_range (Φ · g)).bddAbove i
    have h₂ := lap_linear l.pos (h.tame_exp t (M i) N (Comm.trans (w' i) (Comm.symm w))).2 tN.2 1 1 T.V.p j g
    simp only [one_mul, exp_add _ _ _ _ (Comm.trans (w' i) (Comm.symm w)) w] at h₂
    have h₃ := avg_mono (f := fun g => o i g + T.rise t A (L i) (M i) g) (h := fun g => ψ i g + ∑ i, E i g) (fun g => by
      grw [← single_le_sum (f := (E · g)) (fun i _ => add_nonneg (le_max_left ..) (div_nonneg (tubeLen_mem _ _ _ (wI i).2).1 d.le)) (mem_univ i)]
      simp only [ψ, E, rise, ← exp_add _ _ _ _ (wI i) (wL i), exp_of_le (hI i), sub_div, add_div]
      linarith [le_max_right 0 (o i g - T.orderOf A (T.V.emb (Y i)) (m i) g)]) (T.V.p ^ j) g
    rw [avg_add, avg_add] at h₃
    linarith
  · rw [Weight.map_add, Weight.map_add, mean_lap l.pos tN, mean_avg _ (.sum _ tE), Weight.map_sum, add_zero]
    refine add_le_add key ((sum_le_card_nsmul _ _ η fun i _ => le_trans ?_ (err i)).trans (by simp))
    simp only [E, Weight.map_add, Weight.div_const]
    exact add_le_add le_rfl ((div_le_iff₀ d).2 ((tight i _ (mul_nonneg (m₀ i) d.le)).trans_eq (by ring)))

end System
end RankTwoForms.Leaf.Column.Setting
