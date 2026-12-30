import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.Sheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.DegreeClasses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SpanLengths

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Sizes

open Grand Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Products.First

variable {P ι : Type} [Divisors P] {d e : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {C C₀ c δ : ℝ} (S : Sizes X F.𝒰.toFilter e C)

structure Fits (c : ℝ) : Prop where
  large : 1 ≤ c
  nonneg (i : Dir) (n : ι) : 0 ≤ (F.dir i n).1
  one : S.AsymptoticallyLe (F.one.deg ·) ![0, c, c, 0]
  fast : S.AsymptoticallyLe (F.fast.deg ·) ![0, 0, c, 0]
  slow : S.AsymptoticallyLe (F.slow.deg ·) ![0, 0, 0, c]
  along : S.AsymptoticallyLe (F.deg ray ·) ![c, 0, c, 0]

structure Layer (c δ : ℝ) (h g R : ι → Deg H) : Prop where
  depth : δ ∈ Set.Ioc 0 1
  positive (n : ι) : (IsConvex (h n).1 ∧ 0 ≤ (h n).1) ∧ IsConvex (g n).1 ∧ 0 ≤ (g n).1
  polar : S.AsymptoticallyLe (h ·) ![0, c, c, 0]
  twist : S.AsymptoticallyLe (g ·) (δ • ![c, c, c, 0])
  band : ∃ B : ι → Deg H, S.AsymptoticallyLe (B ·) ![0, 0, c, 0] ∧ ∀ n, IsConvex (B n).1 ∧ 0 ≤ (B n).1 ∧ (R n).1 ≤ δ • B n

variable {S} (fits : S.Fits c)
include fits

theorem Fits.deg_le {p q : Point} (l : p ≤ q) (n) : (F.deg p n).1 ≤ F.deg q n := by
  simp only [Products.Lat.Frame.deg, Submodule.coe_sum]; exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (NNRat.cast_le.2 (l i)) (fits.nonneg i n)

theorem Fits.deg_nonneg (p n) : 0 ≤ (F.deg p n).1 := le_of_eq_of_le (by simp [Products.Lat.Frame.deg]) (fits.deg_le (p := 0) (fun _ => zero_le) n)

theorem Fits.le_apex (a s b : ℚ≥0) : S.AsymptoticallyLe (F.deg (apex a s + b • ray) ·) ![b * c, a * c, (a + b + 1) * c, s * c] :=
  (((((fits.one.smul a.cast_nonneg).add fits.fast).add (fits.slow.smul s.cast_nonneg)).add (fits.along.smul b.cast_nonneg)).of_le (.of_forall fun n => le_of_eq <| by
    simp [Products.Lat.Frame.deg, apex, ray, Finset.univ, Fintype.elems, Products.Lat.Frame.dir, add_assoc, add_left_comm])).mono (le_of_eq (by simp; ring))

theorem Fits.le_one : S.AsymptoticallyLe (F.deg 1 ·) fun _ => 3 * c := by
  rw [show (1 : Point) = apex 1 1 + (1 : ℚ≥0) • ray from funext fun i => by cases i <;> simp [apex, ray]]
  exact (fits.le_apex 1 1 1).mono fun i => by fin_cases i <;> simp <;> linarith [fits.large]

theorem Fits.le_deg {p : Point} {k : ℚ≥0} (l : ∀ i, p i ≤ k) : S.AsymptoticallyLe (F.deg p ·) fun _ => k * (3 * c) :=
  (fits.le_one.smul k.cast_nonneg).of_le (.of_forall fun n => (fits.deg_le l n).trans_eq (by simp [Products.Lat.Frame.deg, Finset.smul_sum]))

variable [NeZero d] {h g R : ι → Deg H} {Y : ι → X.Over} {E : ∀ n, (Y n).Sheaf H} {ν : ι → _} (layer : S.Layer c δ h g R) (p₀ : 0 < C₀) (near : ∀ n, IsNear C₀ (ν n) (h n) (g n) (R n) (E n))
include layer p₀ near

theorem Fits.size_le {p v} (le : S.AsymptoticallyLe (F.deg p ·) v) (pos : 0 ≤ v) {x} (lt : C₀ * C * (v 1 + c + δ * c) ^ e * (v 0 + δ * c) ^ e * (4 * c) * v 3 < x) :
    ∀ᶠ n in F.𝒰, (E n).size (F.deg p n) / (δ * S.unit n) ≤ x := by
  obtain ⟨B, base, k⟩ := layer.band
  have pc := one_pos.trans_le fits.large; have := layer.depth.1; have z : ∀ i, 0 ≤ v i := pos
  have := z 0; have := z 1; have := z 2; have := z 3
  have cv (n) : IsConvex (F.deg p n + g n + h n + (v 2 + 1) • B n).1 :=
    Divisors.add_mem (Divisors.add_mem (Divisors.add_mem (F.convex_deg ..) (layer.positive n).2.1) (layer.positive n).1.1) (Divisors.smul_mem (by positivity) (k n).1)
  refine ((((le.add layer.twist).add layer.polar).add (base.smul (c := v 2 + 1) (by positivity))).mono (v' := ![v 0 + δ * c, v 1 + c + δ * c, 4 * c * (v 2 + 1), v 3])
    (fun i => by fin_cases i <;> simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> nlinarith [layer.depth.2, fits.large])
    |>.vol (fun i => by fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val, Pi.zero_apply] <;> positivity)
    cv (x := x * (v 2 + 1) / C₀) (by rw [lt_div_iff₀ p₀]; exact lt_of_eq_of_lt (by simp; ring) (mul_lt_mul_of_pos_right lt (by positivity)))).mono fun n vol => ?_
  have := S.pos n
  have a := add_nonneg (fits.deg_nonneg p n) (layer.positive n).2.2; have b : 0 ≤ (v 2 + 1) • (B n).1 := smul_nonneg (by positivity) (k n).2.1
  grw [(near n).size (θ := δ / (v 2 + 1)) (F.convex_deg p n) (cv n) (le_add_of_le_of_nonneg (le_add_of_nonneg_left a) b) (le_add_of_le_of_nonneg (le_add_of_nonneg_right (layer.positive n).1.2) b)
    ⟨by positivity, div_le_one_of_le₀ (by linarith [layer.depth.2]) (by positivity)⟩ ((k n).2.2.trans (le_of_eq_of_le (by rw [smul_smul, div_mul_cancel₀ _ (by positivity)])
      (smul_le_smul_of_nonneg_left (le_add_of_nonneg_left (a := (v 2 + 1) • (B n).1) (add_nonneg a (layer.positive n).1.2)) (by positivity)))),
    show X.vol ↑(F.deg p n + g n + h n + (v 2 + 1) • B n) ≤ _ from vol]
  exact le_of_eq (by field_simp)

theorem Fits.isTame : F.IsTame (δ * S.unit ·) (E · |>.M) := by
  have pc := one_pos.trans_le fits.large; have z := layer.depth.1
  have pos : (0 : Fin 4 → ℝ) ≤ fun _ => 3 * c := fun _ => by positivity
  refine ⟨(E · |>.plain), (E · |>.regular), fun n ε p => (eventually_mem_nhdsWithin.and ((E n).eventually_kernels (a := (convex P).polar H) (v := (convex P).polar H) H.2 H.2 p)).exists,
    ⟨_, (fits.size_le layer p₀ near fits.le_one pos (lt_add_one _)).mono fun n => (div_le_iff₀ (mul_pos z (S.pos n))).1⟩, ?_, ?_⟩
  · have cv (n) : IsConvex (F.deg 1 n + g n + h n).1 := Divisors.add_mem (Divisors.add_mem (F.convex_deg ..) (layer.positive n).2.1) (layer.positive n).1.1
    obtain ⟨m, vol⟩ : ∃ m, ∀ᶠ n in F.𝒰, X.vol ↑(F.deg 1 n + g n + h n) ≤ m * S.unit n :=
      ⟨_, (((fits.le_one.add layer.twist).add layer.polar).mono le_sup_left).vol le_sup_right cv (lt_add_one _)⟩
    refine ⟨C₀ * m / δ, 1, one_pos, vol.mono fun n vol θ k => ?_⟩
    obtain ⟨⟨-, a⟩, -, b⟩ := layer.positive n
    have := k.1
    exact ((near n).kernels (v := θ • F.deg 1 n) (F.convex_deg 1 n) (cv n) (le_add_of_nonneg_left (add_nonneg (fits.deg_nonneg 1 n) b)) (le_add_of_nonneg_right a) k
      (Divisors.smul_mem k.1.le (F.convex_deg ..)) ⟨smul_nonneg k.1.le (fits.deg_nonneg 1 n), smul_le_smul_of_nonneg_left (le_add_of_le_of_nonneg (le_add_of_nonneg_right b) a) k.1.le⟩).mono
      (by grw [vol, Real.rpow_one]; exact le_of_eq (by field_simp))
  rw [show Function.update (1 : Point) .slow 0 = apex 1 0 + (1 : ℚ≥0) • ray from funext fun i => by cases i <;> simp [apex, ray]]
  exact tendsto_order.2 ⟨fun _ l => .of_forall fun n => l.trans_le (div_nonneg ENNReal.toReal_nonneg (mul_pos z (S.pos n)).le),
    fun ε p => (fits.size_le layer p₀ near (fits.le_apex 1 0 1) (fun i => by fin_cases i <;> simp <;> positivity) (x := ε / 2) (by simpa)).mono fun _ l => l.trans_lt (by simpa)⟩

abbrev Fits.stage : Stage F := ⟨Y, _, _, (mul_pos layer.depth.1 <| S.pos ·), fits.isTame layer p₀ near⟩

variable (pC : 0 ≤ C)
include pC

theorem Fits.size_stage {p v} (le : S.AsymptoticallyLe (F.deg p ·) v) (pos : 0 ≤ v) :
    Sub.size (⊤ : (fits.stage layer p₀ near).Sub) p ≤ C₀ * C * (v 1 + 2 * c) ^ e * (v 0 + δ * c) ^ e * (4 * c) * v 3 := by
  have pc := one_pos.trans_le fits.large; have := layer.depth.1; have z : ∀ i, 0 ≤ v i := pos
  have := z 0; have := z 1; have := z 3
  exact le_of_forall_gt_imp_ge_of_dense fun x lt => le_of_tendsto ((Sub.tendsto_size ..).congr (term_top _))
    (fits.size_le layer p₀ near le pos (lt_of_le_of_lt (by gcongr _ * ?_ ^ e * _ * _ * _; nlinarith [layer.depth.2]) lt))

theorem Fits.isCone (ne : e ≠ 0) : IsCone (fits.stage layer p₀ near) e (fun a => C₀ * C * (a * c + 2 * c) ^ e * (2 * c) ^ e * (4 * c) * c) δ := fun a b => by
  have pc := one_pos.trans_le fits.large; have o := layer.depth; have := o.1
  have l : (b * c + δ * c) ^ e ≤ (2 * c) ^ e * (b ^ e + δ) := by
    obtain l | l := le_total (b : ℝ) δ
    · grw [show b * c + δ * c ≤ 2 * c * δ by nlinarith, mul_pow, pow_le_of_le_one o.1.le o.2 ne]; gcongr; exact le_add_of_nonneg_left (by positivity)
    · grw [show b * c + δ * c ≤ 2 * c * b by nlinarith, mul_pow]; gcongr; linarith
  refine (fits.size_stage layer p₀ near pC (fits.le_apex a 1 b) fun i => by fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val, Pi.zero_apply] <;> positivity).trans ?_
  simp only [Matrix.cons_val]; grw [l]; exact le_of_eq (by push_cast; ring)

end FormsAsCovers.Summit.Near.Sizes
