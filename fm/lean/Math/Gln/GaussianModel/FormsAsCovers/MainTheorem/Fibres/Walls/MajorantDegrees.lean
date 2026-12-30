import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.NarrowSection
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.PairSymmetries
import Gln.GaussianModel.FormsAsCovers.Cover.EulerCharacteristics.FibreClasses

noncomputable section
namespace FormsAsCovers.Summit.Cover
open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Graph Filter Topology
open Limit.Build (HasOrder maj)

variable {P : Type} {d n : ℕ} [Meets d P] {A B u : P → ℝ} {x y y' : Graph.Cycle P}

theorem deg_eq_of_poly {r : ℝ} (a : IsConvex A) (b : IsConvex B) (m : Nef y) (m' : Nef y')
    (h : ∀ x, Made IsPoly x → deg (cl A * (y * x)) = r * deg (cl B * (y' * x))) (x) : deg (cl A * (y * x)) = r * deg (cl B * (y' * x)) := by
  let Λ : Graph.Cycle P →ₗ[ℝ] ℝ := deg ∘ₗ .mulLeft ℝ (cl A) ∘ₗ .mulLeft ℝ y - r • deg ∘ₗ .mulLeft ℝ (cl B) ∘ₗ .mulLeft ℝ y'
  refine sub_eq_zero.1 (eq_zero_of_poly Λ (fun x k => sub_eq_zero.2 (h x k)) (fun x H k c => ?_) x)
  obtain ⟨⟨C, _, p⟩, C', _, q⟩ := And.intro (exists_bound_two (m.mul k)) (exists_bound_two (m'.mul k))
  obtain ⟨⟨M, z, i⟩, M', z', j⟩ := And.intro a.isDivisor.le_weak b.isDivisor.le_weak
  refine ⟨C * M + |r| * (C' * M'), fun ε e one K c' l => ?_⟩
  replace p := p (sq_pos_of_pos e) z (c.isDivisor.sub c'.isDivisor) a l i
  replace q := q (sq_pos_of_pos e) z' (c.isDivisor.sub c'.isDivisor) b l j
  generalize cl (fun p => H p - K p) = D at p q
  change |deg (cl A * (y * (D * x))) - r * deg (cl B * (y' * (D * x)))| ≤ _
  simp only [mul_left_comm _ D]
  grw [abs_sub, abs_mul, p, q, pow_le_of_le_one e.le one two_ne_zero]; linarith

theorem tendsto_square {f : ℕ → P → ℝ} (h : Tests.Weakly atTop f u) (c : ∀ i, IsConvex (f i)) (k : IsConvex u) (m : Nef x) :
    Tendsto (fun i => deg (cl (f i) * (cl (f i) * x))) atTop (𝓝 (deg (cl u * (cl u * x)))) := by
  obtain ⟨⟨C, _, l⟩, M, z, -, b⟩ := And.intro (exists_bound_two m) ((h.add (.of_eq (u := u) (.of_forall fun _ => rfl))).bound (k.add k))
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (C * M)
  filter_upwards [b, h δ p] with i b near
  refine lt_of_le_of_lt (le_of_eq_of_le ?_ (l p z ((c i).isDivisor.sub k.isDivisor) ((c i).add k) near b)) lt
  rw [Real.dist_eq, ← map_sub, cl_sub, cl_add]; ring_nf

variable [HasField n] {c : P → Chain n}

theorem mirror_z_smul {c : Chain n} (f : c.IsFixed) (g : linearGL n) : (g.1 • c).mirror.z = (absDet g.1)⁻¹ * c.mirror.z := by
  refine mul_left_cancel₀ (Real.log_pos one_lt_two).ne' ?_
  rw [mul_left_comm, ← Chain.fieldMirror_z, ← Chain.fieldMirror_z, ← FormsAsCovers.Cover.Thick.poles_two (f.smul g.2).isFixed_fieldMirror, ← FormsAsCovers.Cover.Thick.poles_two f.isFixed_fieldMirror,
    (fieldAnomaly_smul f g _).2, mul_max_of_nonneg _ _ (inv_pos.2 (absDet_pos _)).le, mul_neg, mul_zero]

theorem convex_polytope (k : IsChains c) (g : GL (Fin n) 𝔸) {Δ} : IsPolytope Δ → IsConvex fun p => Δ (g • c p).val := by
  rintro ⟨s, h, rfl⟩
  exact .sup' h (f := fun φ p => (g • c p).val φ) fun φ _ => .of_unit (by simp only [Chain.smul_val]; exact k.unit _)

variable (c) in
structure IsSurface : Prop where
  chains : IsChains c
  pencils : ArePencils (c · |>.z) (c · |>.mirror.z)
  square {Δ} : IsPolytope Δ → ∃ r : ℝ, ∀ (g : linearGL n) x, letI u p := Δ (g.1 • c p).val
    deg (cl u * (cl u * x)) = r / absDet g.1 * deg (cl (c · |>.z) * (cl (c · |>.mirror.z) * x))

namespace IsSurface
variable (h : IsSurface c)
include h

theorem exists_square : ∃ l, ∃ r : ℝ, ∀ g : linearGL n, letI m p := maj l (g.1 • c p)
    (∀ p, HasOrder l (g.1 • c p)) ∧ IsConvex m ∧ ∀ {x}, Nef x → deg (cl m * (cl m * x)) = r / absDet g.1 * deg (cl (c · |>.z) * (cl (c · |>.mirror.z) * x)) := by
  obtain ⟨j, C, bound⟩ := h.chains.bound
  have order p : HasOrder j (c p) ∧ maj j (c p) ≤ |C| * majorant p := Build.hasOrder_and_majorant_le fun φ s => (le_of_abs_le (bound φ.val p)).trans <|
    mul_le_mul_of_nonneg_right ((mul_le_mul (le_abs_self C) ((Build.gauge_le_size j φ).trans s) (Test.gauge_nonneg ..) (abs_nonneg _)).trans_eq (mul_one _)) (majorant_pos p).le
  obtain ⟨l, le, approx⟩ := Build.exists_approx n j
  choose Δ poly near using fun i : ℕ => approx (1 / (i + 1)) (by positivity)
  choose r eq using fun i => h.square (poly i)
  have key (g : linearGL n) : letI m p := maj l (g.1 • c p); (∀ p, HasOrder l (g.1 • c p)) ∧ IsConvex m ∧ ∀ {x}, Nef x →
      Tendsto (fun i => r i / absDet g.1 * deg (cl (c · |>.z) * (cl (c · |>.mirror.z) * x))) atTop (𝓝 (deg (cl m * (cl m * x)))) := by
    obtain ⟨B, move⟩ := Build.exists_majorant_smul g.1 j
    replace move p := move _ (order p).1
    have lim {ε : ℝ} (e : 0 < ε) : ∀ᶠ i in atTop, ∀ p, |maj l (g.1 • c p) - Δ i (g.1 • c p).val| ≤ ε * majorant p := by
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (|B| * |C|)).eventually_le_const (by simpa using e)] with i k p
      have := majorant_pos p; have := (order p).1.nonneg
      grw [near i _ (move p).1, (move p).2, le_abs_self B, (order p).2, ← k]; linarith
    have cv i := convex_polytope h.chains g.1 (poly i)
    have m : IsConvex fun p => maj l (g.1 • c p) := Divisors.limit_mem fun ε e => (lim e).exists.elim fun i k => ⟨_, cv i, k⟩
    exact ⟨fun p => ((move p).1.mono le).1, m, fun k => (tendsto_square (fun ε e => (lim e).mono fun i k p => by grw [abs_sub_comm, k, le_weak]) cv m k).congr (eq · g _)⟩
  obtain ⟨G, cG, pos⟩ := h.pencils.pos
  rw [mul_assoc] at pos
  have lim : Tendsto r atTop _ := (((key 1).2.2 (.pow cG (d - 1))).div_const _).congr fun i => (mul_div_cancel_right₀ _ pos.ne').trans (by simp)
  exact ⟨l, _, fun g => (key g).imp_right <| .imp_right fun k _ m => tendsto_nhds_unique (k m) ((lim.div_const _).mul_const _)⟩

theorem exists_majorant : ∃ o, ∃ C > (0 : ℝ), ∀ g : linearGL n, ∃ m, HasNumbers (c · |>.z) (c · |>.mirror.z) C (C / absDet g.1) m ∧
    ∀ p (f : Test (Fin n) ℝ), |(g.1 • c p).G f| ≤ f.gauge o * m p := by
  obtain ⟨l, r, key⟩ := h.exists_square
  obtain ⟨o, B, pB, exp⟩ := Build.exists_exponent (HasField.pos n).ne' l
  have bound {c : Chain n} (k : HasOrder l c) (f : Test (Fin n) ℝ) : |c.G f| ≤ f.gauge o * B * maj l c := (exp f).elim fun _ e => e.2 c ▸ k.abs_le e.1
  obtain ⟨K, pK, leg⟩ : ∃ K ≥ 0, ∀ {c : Chain n}, HasOrder l c → c.z ≤ K * maj l c := by
    have : 0 ≤ (Chain.shrink 2 (Chain.origin n)).gauge o := Test.gauge_nonneg ..
    refine ⟨(Chain.shrink 2 (Chain.origin n)).gauge o * B / Real.log 2, by positivity, fun k => ?_⟩
    grw [div_mul_eq_mul_div, ← bound k, Chain.z]; gcongr; exact max_le (neg_le_abs _) (abs_nonneg _)
  obtain ⟨C, one, big, large⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop r).and (eventually_ge_atTop (K * r)))).exists
  refine ⟨o, B * C, by positivity, fun g => ?_⟩
  obtain ⟨order, cv, eq⟩ := key g
  refine ⟨B • fun p => maj l (g.1 • c p), mul_div_assoc B C _ ▸ .smul pB.le ⟨cv, (order · |>.nonneg), fun {x} k => ?_⟩, fun p f => (bound (order p) f).trans_eq (mul_assoc ..)⟩
  have D := absDet_pos g.1
  have pos := (k.cons h.pencils.1.2).nonneg h.pencils.1.1.isDivisor h.pencils.2.1
  have up {u t} (a : IsConvex u) (b : ∀ p, u p ≤ t * maj l (g.1 • c p)) := ((k.cons cv).mono a.isDivisor (cv.isDivisor.const_mul t) b).trans_eq
    (show _ = t * (r / absDet g.1 * _) by rw [cl_mul, smul_mul_assoc, map_smul, eq k]; rfl)
  rw [mul_assoc (cl _)]
  refine ⟨?_, ?_, ?_⟩
  · grw [mul_left_comm, up h.pencils.1.1 fun p => ((c p).smul_z g.1).ge.trans (leg (order p)), ← large]; exact le_of_eq (by ring)
  · grw [mul_left_comm, up (t := absDet g.1 * K) h.pencils.1.2 fun p => ?_, ← large]
    · exact le_of_eq (by field_simp)
    grw [mul_assoc, ← inv_mul_le_iff₀ D, ← mirror_z_smul (h.chains.fixed p), leg (order p).mirror.1, (order p).mirror.2, one_mul]
  · rw [eq k, ← mul_div_assoc]; gcongr; nlinarith

end FormsAsCovers.Summit.Cover.IsSurface
