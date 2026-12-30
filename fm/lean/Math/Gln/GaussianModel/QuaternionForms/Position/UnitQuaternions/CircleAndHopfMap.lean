import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Defs

noncomputable section
namespace QuaternionForms.Spin
open Quaternion Set Filter Topology Function
open Subgroup (normalizer)
open GaussianFoundations.Lie.S3 (I J sum_sq inv_eq)
variable {H K : Subgroup S3} {g p q : S3} {a b : ℍ}

def conjBy (g : S3) (H : Subgroup S3) : Subgroup S3 := H.map (MulAut.conj g).toMonoidHom

def ofCircle : Circle →* S3 := .mk' (fun z => ⟨(z : ℂ), GaussianFoundations.Lie.S3.mem.2 (by simpa [Complex.normSq_apply, sq, -Circle.normSq_coe] using z.normSq_coe)⟩)
  fun _ _ => Subtype.ext (coeComplex_mul _ _)

def circle : Subgroup S3 := ofCircle.range

def pin : Subgroup S3 := normalizer circle

def hopf (a : ℍ) : ℍ := a * I.1 * star a

theorem exists_polar (a : ℍ) : ∃ q : S3, a = ‖a‖ • q.1 := by
  obtain rfl | n := eq_or_ne a 0
  · exact ⟨1, by simp⟩
  · exact ⟨⟨‖a‖⁻¹ • a, by simp [norm_smul, n]⟩, by simp [n]⟩

theorem norm_sq (a : ℍ) : ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by rw [sq, ← normSq_eq_norm_mul_self, normSq_def']

theorem norm_sub_sq (s t : ℝ) (p q : S3) : ‖s • p.1 - t • q.1‖ ^ 2 = s ^ 2 - 2 * s * t * (p⁻¹ * q).1.re + t ^ 2 := by
  simp [norm_sq, inv_eq]; linear_combination s ^ 2 * sum_sq p + t ^ 2 * sum_sq q

theorem norm_one_sub_sq (r : ℝ) (q : S3) : ‖1 - r • q.1‖ ^ 2 = 1 - 2 * r * q.1.re + r ^ 2 := by simpa using norm_sub_sq 1 r 1 q

theorem abs_re_le (q : S3) : |q.1.re| ≤ 1 := abs_le.2 ⟨by nlinarith [sum_sq q], GaussianFoundations.Lie.S3.re_le q⟩

@[simp] theorem mem_conjBy : q ∈ conjBy g H ↔ g⁻¹ * q * g ∈ H := Subgroup.mem_map_equiv
@[simp] theorem conjBy_one : conjBy 1 H = H := by ext; simp
@[simp] theorem conjBy_conjBy : conjBy p (conjBy q H) = conjBy (p * q) H := by ext; simp [mul_assoc]
theorem conjBy_eq_self : conjBy g H = H ↔ g ∈ normalizer H := Subgroup.mem_normalizer_iff_map_conj_eq.symm
@[simp] theorem conjBy_normal [H.Normal] : conjBy g H = H := conjBy_eq_self.2 (H.normalizer_eq_top ▸ trivial)
theorem normalizer_conjBy : normalizer (conjBy g H) = conjBy g (normalizer H) := (H.map_equiv_normalizer_eq _).symm

@[simp] theorem coe_ofCircle (z : Circle) : (ofCircle z).1 = ((z : ℂ) : ℍ) := rfl

@[fun_prop] theorem continuous_ofCircle : Continuous ofCircle :=
  (ofComplex.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _

theorem ofCircle_injective : Injective ofCircle := fun _ _ e => Circle.ext (Complex.ext congr($e.1.re) congr($e.1.imI))

theorem mem_circle : q ∈ circle ↔ q.1.imJ = 0 ∧ q.1.imK = 0 := by
  refine ⟨by rintro ⟨z, rfl⟩; simp, fun ⟨j, k⟩ => ⟨⟨⟨q.1.re, q.1.imI⟩, mem_sphere_zero_iff_norm.2 ?_⟩, GaussianFoundations.Lie.S3.ext_iff.2 ⟨rfl, rfl, j.symm, k.symm⟩⟩⟩
  simpa [Complex.norm_def, j, k, sq] using sum_sq q

theorem mem_circle' : q ∈ circle ↔ q * I * q⁻¹ = I := by
  rw [mul_inv_eq_iff_eq_mul, mem_circle]; simp [GaussianFoundations.Lie.S3.ext_iff]; grind

theorem conj_eq_neg : q * I * q⁻¹ = -I ↔ q.1.re = 0 ∧ q.1.imI = 0 := by
  rw [mul_inv_eq_iff_eq_mul]; simp [GaussianFoundations.Lie.S3.ext_iff]; grind

theorem I_mem : I ∈ circle := mem_circle.2 ⟨rfl, rfl⟩

theorem conj_mem_circle : q * I * q⁻¹ ∈ circle ↔ q * I * q⁻¹ = I ∨ q * I * q⁻¹ = -I := by
  have z := GaussianFoundations.Lie.S3.re_conj q I
  generalize q * I * q⁻¹ = u at z
  have := sum_sq u
  simp [mem_circle, GaussianFoundations.Lie.S3.ext_iff] at z ⊢; grind

theorem mem_pin : q ∈ pin ↔ q.1.imJ = 0 ∧ q.1.imK = 0 ∨ q.1.re = 0 ∧ q.1.imI = 0 := by
  refine ⟨fun m => ?_, fun m => Subgroup.mem_normalizer_iff'.2 fun h => ?_⟩
  · rw [← mem_circle, mem_circle', ← conj_eq_neg, ← conj_mem_circle]; exact (Subgroup.mem_normalizer_iff.1 m I).1 I_mem
  · obtain ⟨a, b⟩ | ⟨a, b⟩ := m <;> have := sum_sq q <;> simp [mem_circle, a, b] at this ⊢ <;> grind

theorem mem_pin_iff_conj : q ∈ pin ↔ q * I * q⁻¹ ∈ circle := by rw [conj_mem_circle, conj_eq_neg, ← mem_circle', mem_circle, mem_pin]

theorem mem_pin_iff_or : q ∈ pin ↔ q ∈ circle ∨ J⁻¹ * q ∈ circle := by simp [mem_pin, mem_circle, inv_eq]

theorem mem_pin' : q ∈ pin ↔ ∃ z, q = ofCircle z ∨ q = J * ofCircle z := by
  simp only [mem_pin_iff_or, circle, MonoidHom.mem_range, exists_or, eq_inv_mul_iff_mul_eq, eq_comm (a := q)]

theorem mem_center : q ∈ Subgroup.center S3 ↔ q = 1 ∨ q = -1 := by
  rw [Subgroup.mem_center_iff]
  exact ⟨fun h => GaussianFoundations.Lie.S3.central (h _).symm (h _).symm, by rintro (rfl | rfl) g <;> simp⟩

theorem circle_le_pin : circle ≤ pin := Subgroup.le_normalizer
theorem J_mem : J ∈ pin := mem_pin.2 (.inr ⟨rfl, rfl⟩)

theorem ofCircle_mul_J (z : Circle) : ofCircle z * J = J * ofCircle z⁻¹ := by
  rw [map_inv, GaussianFoundations.Lie.S3.ext_iff]; simp only [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_inv, inv_eq]; simp

theorem normalizer_pin : normalizer pin = pin := by
  refine le_antisymm (fun q m => mem_pin_iff_conj.2 ?_) Subgroup.le_normalizer
  let t : S3 := ⟨⟨3 / 5, 4 / 5, 0, 0⟩, GaussianFoundations.Lie.S3.mem.2 (by norm_num)⟩
  have := (mem_pin.1 ((Subgroup.mem_normalizer_iff.1 m t).1 (mem_pin.2 (.inl ⟨rfl, rfl⟩)))).resolve_right (by rw [GaussianFoundations.Lie.S3.re_conj]; simp [t])
  simp [mem_circle, inv_eq, t] at this ⊢; constructor <;> linarith

theorem span_pin : Submodule.span ℝ (Subtype.val '' (conjBy g pin : Set S3)) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨b, rfl⟩ : ∃ b : ℍ, a = g.1 * b * g.1⁻¹ := ⟨g.1⁻¹ * a * g.1, by simp [mul_assoc, ne_zero_of_mem_unit_sphere g]⟩
  have k {q} (m : q ∈ pin) (r : ℝ) : g.1 * (r • q.1) * g.1⁻¹ ∈ Submodule.span ℝ (Subtype.val '' (conjBy g pin : Set S3)) := by
    rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨q, m, rfl⟩, rfl⟩)
  rw [show b = b.re • (1 : S3).1 + b.imI • I.1 + b.imJ • J.1 + b.imK • (I * J).1 by ext <;> simp]
  simp only [mul_add, add_mul]
  have i := circle_le_pin I_mem
  exact add_mem (add_mem (add_mem (k (one_mem _) _) (k i _)) (k J_mem _)) (k (mul_mem i J_mem) _)

theorem span_top : Submodule.span ℝ (Subtype.val '' ((⊤ : Subgroup S3) : Set S3)) = ⊤ :=
  top_unique ((span_pin (g := 1)).ge.trans (Submodule.span_mono (image_mono (subset_univ _))))

theorem pin_ne_top : pin ≠ ⊤ := fun e => by
  simpa using mem_pin.1 (e.ge (x := ⟨⟨3 / 5, 0, 4 / 5, 0⟩, GaussianFoundations.Lie.S3.mem.2 (by norm_num)⟩) trivial)

instance isClosed_top : IsClosed ((⊤ : Subgroup S3) : Set S3) := isClosed_univ
instance isClosed_bot : IsClosed ((⊥ : Subgroup S3) : Set S3) := isClosed_singleton

instance isClosed_center : IsClosed (Subgroup.center S3 : Set S3) :=
  ((toFinite {1, -1}).subset fun _ => mem_center.1).isClosed

instance isClosed_circle : IsClosed (circle : Set S3) := (isCompact_range continuous_ofCircle).isClosed

instance isClosed_conjBy [c : IsClosed (H : Set S3)] : IsClosed (conjBy g H : Set S3) :=
  (c.isCompact.image (IsTopologicalGroup.continuous_conj g)).isClosed

instance isClosed_normalizer [c : IsClosed (H : Set S3)] : IsClosed (normalizer (H : Set S3) : Set S3) := by
  have k : IsClosed {g : S3 | ∀ h ∈ H, g * h * g⁻¹ ∈ H} := by
    simp only [ofPred_forall]; exact isClosed_biInter fun h _ => c.preimage (IsTopologicalGroup.continuous_conj' h)
  convert k.inter (k.preimage continuous_inv)
  refine Set.ext fun g => ⟨fun m => ⟨fun h => (Subgroup.mem_normalizer_iff.1 m h).1, fun h => (Subgroup.mem_normalizer_iff.1 (inv_mem m) h).1⟩,
    fun m => Subgroup.mem_normalizer_iff.2 fun h => ⟨m.1 h, fun k => by simpa [mul_assoc] using m.2 _ k⟩⟩

instance isClosed_pin : IsClosed (pin : Set S3) := isClosed_normalizer

theorem normal (H : Subgroup S3) [H.Normal] : H = ⊥ ∨ H = Subgroup.center S3 ∨ H = ⊤ := by
  by_cases t : H = ⊤; · simp [t]
  by_cases m : -1 ∈ H
  · exact .inr (.inl (Subgroup.ext fun q => .trans ⟨GaussianFoundations.Lie.S3.normal H t, by rintro (rfl | rfl) <;> simp [m]⟩ mem_center.symm))
  · exact .inl (H.eq_bot_iff_forall.2 fun q k => (GaussianFoundations.Lie.S3.normal H t k).resolve_right fun e => m (e ▸ k))

@[simp] theorem re_hopf (a : ℍ) : (hopf a).re = 0 := by simp [hopf]; ring
@[simp] theorem norm_hopf (a : ℍ) : ‖hopf a‖ = ‖a‖ ^ 2 := by simp [hopf, sq]
theorem hopf_smul (r : ℝ) (a : ℍ) : hopf (r • a) = r ^ 2 • hopf a := by simp [hopf, smul_smul, sq]
theorem hopf_mul (a b : ℍ) : hopf (a * b) = a * hopf b * star a := by simp [hopf, mul_assoc]
theorem hopf_coe (q : S3) : hopf q.1 = (q * I * q⁻¹).1 := by simp [hopf, inv_eq]

theorem hopf_mul_J (a : ℍ) : hopf (a * J.1) = -hopf a := by rw [hopf_mul, hopf_coe, conj_eq_neg.2 ⟨rfl, rfl⟩]; simp [hopf]

@[fun_prop] theorem continuous_hopf : Continuous hopf := by unfold hopf; fun_prop

theorem exists_hopf (h : b.re = 0) : ∃ a, hopf a = b := by
  obtain rfl | n := eq_or_ne b 0; · exact ⟨0, by simp [hopf]⟩
  obtain ⟨u, e⟩ := exists_polar b
  obtain ⟨g, k⟩ := GaussianFoundations.Lie.S3.conj_of_re (a := I) (b := u) (.symm (by rw [e] at h; simpa [n] using h))
  exact ⟨√‖b‖ • g.1, by rw [hopf_smul, hopf_coe, k, Real.sq_sqrt (norm_nonneg _), ← e]⟩

theorem hopf_eq_iff : hopf a = hopf b ↔ ∃ h ∈ circle, a = b * h.1 := by
  refine ⟨fun e => ?_, by rintro ⟨h, m, rfl⟩; rw [hopf_mul, hopf_coe, mem_circle'.1 m, hopf]⟩
  have k : ‖a‖ = ‖b‖ := by simpa using congr(‖$e‖)
  obtain rfl | n := eq_or_ne b 0; · exact ⟨1, one_mem _, by simpa using k⟩
  obtain ⟨h, rfl⟩ : ∃ h : S3, a = b * h.1 := ⟨⟨b⁻¹ * a, by simp [k, n]⟩, by simp [n]⟩
  rw [hopf_mul, hopf_coe, hopf] at e
  exact ⟨h, mem_circle'.2 (Subtype.ext (mul_left_cancel₀ n (mul_right_cancel₀ (star_ne_zero.2 n) e))), rfl⟩

theorem hopf_eq_or_iff : hopf a = hopf b ∨ hopf a = -hopf b ↔ ∃ h ∈ pin, a = b * h.1 := by
  simp only [← hopf_mul_J, hopf_eq_iff, mem_pin_iff_or, or_and_right, exists_or]
  exact or_congr_right ((Equiv.mulLeft J).exists_congr fun h => by simp [mul_assoc])

end QuaternionForms.Spin
