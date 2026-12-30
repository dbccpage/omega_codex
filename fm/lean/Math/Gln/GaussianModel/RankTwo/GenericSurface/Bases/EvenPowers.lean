import Gln.GaussianModel.MaassForms.Variety.Degree.Main
import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {X : Ω.Sub Unit} {ε η t : ℝ} {i j : Fin 2}

namespace Member
variable {a b : ℝ} {n : ℕ} {m : Member} {s s' : Multiset Member}

def axis (i : Fin 2) (a b : ℝ) : Member := ![of a b, of b a] i

def block (i : Fin 2) (a b : ℝ) (n : ℕ) : Multiset Member := .replicate n (axis i (a / n) (b / n))

@[simp] theorem axis_g : (axis i a b).g = 1 := by fin_cases i <;> rfl
theorem axis_scale (p : 0 < a) (q : 0 < b) : (axis i a b).scale j = if j = i then a else b := by fin_cases i <;> fin_cases j <;> simp [axis, p, q]

theorem skew_axis (p : 0 < a) (q : 0 < b) : (axis i a b).skew = |Real.log (a / b)| := by
  fin_cases i <;> simp [skew, axis, p, q, Real.log_div, p.ne', q.ne', abs_sub_comm]

theorem size_axis (p : 0 < a) (q : 0 < b) : (axis i a b).size = (a + b) * (1 + |Real.log (a / b)|) := by
  rw [size, skew_axis p q]; fin_cases i <;> simp [axis_scale p q, add_comm]

theorem degree_block (p : 0 < a) (q : 0 < b) (z : 0 < n) : degree (block i a b n) j = if j = i then a else b := by
  rw [block, degree_replicate, axis_scale (by positivity) (by positivity)]; split_ifs <;> field_simp

@[simp] theorem total_zero : total 0 = 0 := rfl
@[simp] theorem total_cons : total (m ::ₘ s) = m.size + total s := by simp [total]
@[simp] theorem total_add : total (s + s') = total s + total s' := by simp [total]
@[simp] theorem total_replicate : total (.replicate n m) = n * m.size := by simp [total]
@[simp] theorem total_nsmul : total (n • s) = n * total s := by simp [total, Multiset.map_nsmul, Multiset.sum_nsmul]

theorem total_block (p : 0 < a) (q : 0 < b) (z : 0 < n) : total (block i a b n) = (a + b) * (1 + |Real.log (a / b)|) := by
  rw [block, total_replicate, size_axis (by positivity) (by positivity)]; field_simp

theorem scale_le_size (m : Member) (i) : m.scale i ≤ m.size := by
  fin_cases i <;> dsimp [size] <;> nlinarith [m.pos 0, m.pos 1, m.skew_nonneg]

theorem degree_le_total (s i) : degree s i ≤ total s := Multiset.sum_map_le_sum_map _ _ fun m _ => m.scale_le_size i
theorem total_nonneg (s) : 0 ≤ total s := (degree_nonneg s 0).trans (degree_le_total s 0)

end Member

namespace Bases
variable {k F : SubField Ω} {h : Fin 2 → Height k F} {Y : Member → Sys Ω} (o : ∀ m, (Y m).Over k F)
include o

theorem even_of_tilt {d : ℝ} (hi : ∀ m, ∀ Λ ≥ 0, (h i).tilt (Y m) Λ ≤ m.scale i * d)
    (lo : ∀ δ > 0, ∀ᶠ Λ in atTop, ∀ m, m.scale i * (d - δ) ≤ (h i).tilt (Y m) (Λ * m.scale i)) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m, (h i).Even (Y m ^ n) (n * m.scale i * d) (ε * (n * m.scale i)) ε := by
  obtain ⟨η, η0, η1, ηe⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ ε := ⟨min 1 ε, by positivity, by simp⟩
  obtain ⟨θ, θ0, h⟩ := Degree.exists_small (b := 0) (fun θ => max (θ - ε / 5) (θ * (d + 9 * (θ * η / 8)) - (ε / 5) ^ 2)) (by simp [e])
  simp only [max_lt_iff, sub_neg] at h
  have u : Tendsto (fun n : ℕ => θ * n / 2) atTop atTop := (tendsto_natCast_atTop_atTop.const_mul_atTop θ0).atTop_div_const two_pos
  filter_upwards [u.eventually (lo (θ * η / 8) (by positivity)), eventually_gt_atTop 0] with n lo n0 m
  have p := m.pos i
  rw [mul_assoc]
  exact (Height.even_pow (Λ := θ * n * m.scale i) (δ := θ * η / 8 * m.scale i) (s := ε / 5 * n * m.scale i) (o m) (by positivity)
    ((hi m _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))) (by rw [mul_div_right_comm (θ * n)]; linarith [lo m]) η1
    (by linarith) (by gcongr; exact h.1.le) (by linear_combination (n * m.scale i) ^ 2 * h.2.le)).mono (by linarith) ηe

variable (v : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i m, (h i).Even (Y m ^ n) (n * m.scale i) (ε * (n * m.scale i)) ε)
include v

theorem isBox_pow (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (m : Fin 2 → Member) (t : ℝ), (∀ i, ε * (n * (m i).scale i) ≤ t) →
    (∀ i j, j ≠ i → 3 * (n * (m i).scale j) ≤ t) → Height.IsBox h (fun i => Y (m i) ^ n) (fun i => n * (m i).scale i) t ε := by
  obtain ⟨η, η0, η1, ηe⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ ε := ⟨min 1 ε, by positivity, by simp⟩
  filter_upwards [v η η0] with n h m t a b
  have p (i j) : 0 ≤ n * (m i).scale j := mul_nonneg n.cast_nonneg ((m i).pos j).le
  refine ⟨fun i => (o _).pow n, fun i => (h i _).mono (by nlinarith [a i, p i i]) ηe, fun {i j} d => ?_⟩
  refine (((h j (m i)).block ((o _).pow n)).shift 0).even ?_ ?_ ηe
  · rw [sub_zero, abs_of_nonneg (p i j)]; nlinarith [b i j d, p i j]
  · nlinarith [b i j d, p i j]

theorem isBox_axis (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (a : Fin 2 → ℝ) (b t : ℝ), (∀ i, 0 < a i ∧ ε * a i ≤ t) → 0 < b → 3 * b ≤ t →
    Height.IsBox h (fun i => Y (.axis i (a i / n) (b / n)) ^ n) a t ε := by
  filter_upwards [isBox_pow o v e, eventually_gt_atTop 0] with n h z a b t p q l
  have d (i j) := Member.degree_replicate.symm.trans (Member.degree_block (i := i) (j := j) (p i).1 q z)
  simpa +contextual [d, p, l, -Fin.forall_fin_two] using h (fun i => .axis i (a i / n) (b / n)) t

theorem exists_axis {a : Fin 2 → ℝ} (p : ∀ i, 0 < a i) (t0 : 0 < t) (e : 0 < η) :
    ∃ n : ℕ, Height.IsBox h (fun i => Y (.axis i (a i / n) (t / 3 / n)) ^ n) a t η ∧ 0 < n := by
  obtain ⟨ε, ε0, l⟩ := Degree.exists_small (b := 0) (fun ε => max (ε - η) (max (ε * a 0 - t) (ε * a 1 - t))) (by simp [e, t0])
  simp only [max_lt_iff, sub_neg] at l
  obtain ⟨n, h, z⟩ := ((isBox_axis o v ε0).and (eventually_gt_atTop 0)).exists
  exact ⟨n, (h a _ t (fun i => ⟨p i, by fin_cases i; exacts [l.2.1.le, l.2.2.le]⟩) (by positivity) (by linarith)).mono le_rfl l.1.le, z⟩

end Bases

namespace Presurface
variable (S : Presurface Ω)

theorem le_tilt_formula (f : S.Formula X) (r : rk X < 1) (i) (e : 0 < ε) :
    ∀ᶠ Λ in atTop, ∀ m, m.scale i * (S.degree X i - ε) ≤ (S.height i).tilt (sys ⊤ (S.act m X)) (Λ * m.scale i) := by
  have r0 := sub_pos.2 r
  filter_upwards [S.le_tilt_act f i (mul_pos e r0)] with Λ lo m
  rw [Height.tilt_sys _ trivial trivial, show exc ⊤ (S.act m X) = 1 - rk X by simp [exc], le_div_iff₀ r0]
  convert lo m using 1
  · unfold degree; field_simp
  · simp

theorem even_formula (f : S.Formula X) (r : rk X < 1) (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ i m,
    (S.height i).Even (sys ⊤ (S.act m X) ^ n) (n * m.scale i * S.degree X i) (ε * (n * m.scale i)) ε :=
  have o (m) : (sys ⊤ (S.act m X)).Over S.const ⊤ := by simpa [exc]
  eventually_all.2 fun i => Bases.even_of_tilt o (fun m _ l => S.degree_act f ▸ (S.exactly_formula (S.formula_act m f) (by simpa) i).tilt_le (o m).pos l)
    (fun _ => S.le_tilt_formula f r i) e

theorem even_member (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ i m, (S.height i).Even (S.sys m ^ n) (n * m.scale i) (ε * (n * m.scale i)) ε := by
  simpa [Members.sys, Members.member] using S.even_formula S.formula_coord (by norm_num [S.rk_coord]) e

theorem isBox_members (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (m : Fin 2 → Member) (t : ℝ), (∀ i, ε * (n * (m i).scale i) ≤ t) →
    (∀ i j, j ≠ i → 3 * (n * (m i).scale j) ≤ t) → Height.IsBox S.height (fun i => S.sys (m i) ^ n) (fun i => n * (m i).scale i) t ε :=
  Bases.isBox_pow S.over_sys (fun _ => S.even_member) e

theorem isBox_block (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (a : Fin 2 → ℝ) (b t : ℝ), (∀ i, 0 < a i ∧ ε * a i ≤ t) → 0 < b → 3 * b ≤ t →
    Height.IsBox S.height (fun i => S.prod (Member.block i (a i) b n)) a t ε := by
  simpa only [Member.block, S.prod_replicate] using Bases.isBox_axis S.over_sys (fun _ => S.even_member) e

theorem exists_box {a : Fin 2 → ℝ} (p : ∀ i, 0 < a i) (t0 : 0 < t) (e : 0 < η) : ∃ v : Fin 2 → Multiset Member,
    Height.IsBox S.height (fun i => S.prod (v i)) a t η ∧ ∀ i, (∀ j, Member.degree (v i) j = if j = i then a i else t / 3) ∧
      (∀ m ∈ v i, m.g = 1) ∧ Member.total (v i) = (a i + t / 3) * (1 + |Real.log (a i / (t / 3))|) := by
  obtain ⟨n, h, z⟩ := Bases.exists_axis S.over_sys (fun _ => S.even_member) p t0 e
  have q : 0 < t / 3 := by positivity
  exact ⟨fun i => Member.block i (a i) (t / 3) n, by simpa [Member.block], fun i =>
    ⟨fun j => Member.degree_block (p i) q z, fun m h => by simp [Multiset.eq_of_mem_replicate h], Member.total_block (p i) q z⟩⟩

end Presurface

namespace GenericSurface
variable (S : GenericSurface Ω) {I : Type} {𝓕 : Varieties (fun _ : I => Ω) (Fin 2)} (e : ∀ n, 𝓕.term n = S.variety) {a : Fin 2 → ℝ} {k : I → ℕ}
include e

theorem over_family {Z : I → Sys Ω} : 𝓕.Over Z ↔ ∀ᶠ n in 𝓕.𝒰, (Z n).Over S.const ⊤ := by simp [Varieties.Over, Varieties.const, Varieties.field, e]

theorem even_formulas {m : I → Member} (f : S.Formula X) (r : rk X < 1) (t : Tendsto k 𝓕.𝒰 atTop)
    (d : ∀ i, Tendsto (fun n => k n * (m n).scale i / 𝓕.unit n) 𝓕.𝒰 (𝓝 (a i))) :
    𝓕.Even (fun n => sys ⊤ (S.act (m n) X) ^ k n) fun i => a i * S.degree X i := by
  refine Varieties.Over.even_of_tendsto ((S.over_family e).2 (.of_forall fun n => .pow (by simpa [exc]) _)) (fun i => (d i).mul_const _) fun i ε p => ?_
  obtain ⟨δ, δ0, l⟩ := Degree.exists_small (b := ε) (fun δ => max δ (δ * a i)) (by simpa)
  rw [max_lt_iff] at l
  filter_upwards [t.eventually (S.even_formula f r δ0), ((d i).const_mul δ).eventually_le_const l.2] with n h b
  have u := 𝓕.unit_pos n
  rw [e n, mul_right_comm, div_mul_cancel₀ _ u.ne']
  exact (h i (m n)).mono (by rwa [← mul_div_assoc, div_le_iff₀ u] at b) l.1.le

theorem even_members {m : I → Member} (t : Tendsto k 𝓕.𝒰 atTop) (d : ∀ i, Tendsto (fun n => k n * (m n).scale i / 𝓕.unit n) 𝓕.𝒰 (𝓝 (a i))) :
    𝓕.Even (fun n => S.sys (m n) ^ k n) a := by
  simpa [Members.sys, Members.member] using S.even_formulas e S.formula_coord (by norm_num [S.rk_coord]) t d

theorem box_members {m : Fin 2 → I → Member} {k : Fin 2 → I → ℕ} (t : ∀ i, Tendsto (k i) 𝓕.𝒰 atTop)
    (d : ∀ i j, Tendsto (fun n => k i n * (m i n).scale j / 𝓕.unit n) 𝓕.𝒰 (𝓝 (if j = i then a i else 0))) :
    𝓕.Box (fun n => ∏ i, S.sys (m i n) ^ k i n) a :=
  Varieties.box_of_factors (fun i => S.even_members e (t i) fun j => by simpa [Pi.single_apply] using d i j) (.of_forall fun _ => rfl)

theorem rational_prod {s : I → Multiset Member} (d : ∀ i, ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Member.degree (s n) i ≤ (a i + ε) * 𝓕.unit n) :
    𝓕.Rational (fun n => S.prod (s n)) ∧ ∀ i, 𝓕.deg (fun n => S.prod (s n)) i ≤ a i := by
  have o : 𝓕.Over fun n => S.prod (s n) := (S.over_family e).2 (by simp)
  refine o.rational fun i Λ => le_of_forall_pos_le_add fun ε p => o.tilt_le Λ.cast_nonneg ((d i ε p).mono fun n h => ?_)
  rw [e n]
  exact (S.tilt_prod _ i (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)).trans h

end GenericSurface
end RankTwoForms
