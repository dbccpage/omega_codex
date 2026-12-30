import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Defs
import Gln.GaussianModel.AllRanks.Weight.LatticeColength
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
variable {E E' : Type} [VField E] [VField E'] {η ε r : ℝ} {a b c d e p t z : E} {X Y : (lin E).Sub Unit} {γ : Type*} [MulAction 𝔖 γ] {x x' : γ}

def size (η : ℝ) (a : E) : ℝ := length η ⊥ a

structure IsProj (e : E) : Prop where
  int : 0 ≤ v e
  idem : e * e = e

theorem int_one : 0 ≤ v (1 : E) := (1 : 𝒪 E).2
theorem int_add (h : 0 ≤ v a) (k : 0 ≤ v b) : 0 ≤ v (a + b) := (𝒪.mk a h + 𝒪.mk b k).2
theorem int_smul (g : 𝔖) (h : 0 ≤ v a) : 0 ≤ v (g • a) := by simpa
macro "integral" : tactic => `(tactic| repeat' first | with_reducible assumption | with_reducible apply v_mul_nonneg | with_reducible apply int_add | (simp; done))

theorem IsProj.one : IsProj (1 : E) := ⟨int_one, mul_one 1⟩
theorem IsProj.compl (h : IsProj e) : IsProj (1 - e) := ⟨Valued.Basic.int_one_sub h.int, by simp [mul_sub, sub_mul, h.idem]⟩
theorem IsProj.mul (h : IsProj e) (k : IsProj p) (o : e ⫫ p) : IsProj (e * p) :=
  ⟨v_mul_nonneg h.int k.int, IsIdempotentElem.mul_of_commute o.commute h.idem k.idem⟩

theorem size_eq (a : E) : size η a = (∫ r in Ioc 0 η, rks r a) / η := by simp [size, length, lenQuot]
theorem integrableOn_rks (a : E) : IntegrableOn (rks · a) (Ioc 0 η) := by simpa using integrableOn_rksQuot ⊥ a 0 η
@[simp] theorem size_smul (g : 𝔖) : size η (g • a) = size η a := by simp [size_eq]
@[simp] theorem size_map (φ : E →ᵥ E') : size η (φ a) = size η a := by simp [size_eq]
@[simp] theorem size_zero : size η (0 : E) = 0 := by simp [size_eq]
@[simp] theorem size_neg : size η (-a) = size η a := by simp [size_eq]

variable [P : Fact (0 < η)]

theorem size_eq_lenTo (a : E) : size η a = 1 - lenTo η a / η := by
  have h : ProjAlong ⊥ (1 : E) := ⟨int_one, by simp, by simp⟩
  rw [size, length, h.lenQuot P.out.le, one_mul, sub_div, div_self P.out.ne']
theorem length_eq (h : ProjAlong X p) (a : E) : length η X a = size η (p * a) := by
  rw [size_eq_lenTo, length, h.lenQuot P.out.le, sub_div, div_self P.out.ne']
theorem length_nonneg : 0 ≤ length η X a := div_nonneg (by simp) P.out.le
theorem size_nonneg (a : E) : 0 ≤ size η a := length_nonneg
theorem length_le : length η X a ≤ exc (ran a) X := (div_le_iff₀' P.out).2 (lenQuot_le P.out.le ..)
theorem length_le_length_add_exc (X Y) (a : E) : length η X a ≤ length η Y a + exc Y X := by
  have := P.out
  rw [length, length, div_add' _ _ _ this.ne', mul_comm]; gcongr; exact lenQuot_le_lenQuot_add_mul_exc this.le ..

theorem size_mono (h : ∀ s, rks s a ≤ rks s b) : size η a ≤ size η b := by
  simp only [size_eq]; exact div_le_div_of_nonneg_right (integral_mono (integrableOn_rks a) (integrableOn_rks b) h) P.out.le
theorem size_mul_le_left (h : 0 ≤ v b) (a : E) : size η (a * b) ≤ size η a := size_mono fun _ => rks_mul_int_le h ..
theorem size_mul_le_right (h : 0 ≤ v a) (b : E) : size η (a * b) ≤ size η b := size_mono fun _ => rks_int_mul_le h ..
theorem size_add_le (a b : E) : size η (a + b) ≤ size η a + size η b := by
  simp only [size_eq, ← add_div, ← integral_add (integrableOn_rks a) (integrableOn_rks b)]
  exact div_le_div_of_nonneg_right (integral_mono (integrableOn_rks _) ((integrableOn_rks a).add (integrableOn_rks b)) fun _ => rks_add_le ..) P.out.le
theorem le_size_mul (h : 0 ≤ v a) (k : 0 ≤ v b) : size η a + size η b ≤ 1 + size η (a * b) := by
  have := div_le_div_of_nonneg_right (lenTo_mul_le h k η) P.out.le
  simp only [size_eq_lenTo]; rw [add_div] at this; linarith
@[simp] theorem size_one : size η (1 : E) = 1 := by simp [size_eq_lenTo]
theorem size_le_one (a : E) : size η a ≤ 1 := by simpa [size_eq_lenTo] using div_nonneg (lenTo_nonneg η a) P.out.le
theorem IsProj.size_mul (h : IsProj e) (o : e ⫫ a) : size η (e * a) = ‖e‖ * size η a := by
  have l := lenTo_mix (b := 0) h.idem h.int o (by apart) η
  have := P.out
  simp only [mul_zero, add_zero, lenTo_zero, max_eq_left this.le] at l
  rw [size_eq_lenTo, size_eq_lenTo, l]; field
theorem IsProj.size (h : IsProj e) : size η e = ‖e‖ := by simpa using h.size_mul (η := η) (a := 1) (by apart)
theorem IsProj.size_le (h : IsProj e) (k : 0 ≤ v a) : Curves.size η (e * a) ≤ ‖e‖ := (size_mul_le_left k e).trans h.size.le

theorem size_le_of_congr (h : size η (a - b) ≤ 0) (k : 0 ≤ v c) : size η (c * a) ≤ size η (c * b) := by
  have := size_add_le (η := η) (c * (a - b)) (c * b)
  rw [← mul_add, sub_add_cancel] at this
  linarith [size_mul_le_right (η := η) k (a - b)]

variable (η) in
theorem exists_ore (ha : 0 ≤ v a) (hb : 0 ≤ v b) (q : 0 < ε) : ∃ k y s t : E, 0 ≤ v k ∧ 0 ≤ v y ∧ 0 ≤ v s ∧ 0 ≤ v t ∧
    size η (a * k - b * y) ≤ 0 ∧ 1 - size η k ≤ size η (a * s + b * t) - size η b + ε := by
  have p := P.out
  obtain ⟨w, hw, l⟩ := Valued.LengthLaw.exists_len_le b η (mul_pos q p)
  obtain ⟨u, e⟩ := isUnit_of_len (l.trans_lt ENNReal.ofReal_lt_top).ne
  have iu : 0 ≤ v (u : E) := e ▸ int_add hb (le_trans (by exact_mod_cast p.le) hw)
  obtain ⟨k, -, ik, iy, lk⟩ := exists_fraction_right (u⁻¹ * a : E)
  obtain ⟨d, row⟩ := exists_isRow 1 (u⁻¹ * a : E)
  obtain ⟨ud, id, -, ld⟩ := row.of_one
  obtain ⟨t, s, it, is, ed⟩ := row.span
  have deep {c : E} (h : 0 ≤ v c) : η ≤ v (w * c) := le_v_mul_of_le (s' := 0) hw h (by simp)
  have ed : u * d = a * s + b * t + w * t := by rw [ed, mul_add, ← mul_assoc _ _ s, Units.mul_inv_cancel_left, e]; noncomm_ring
  have m := len_mul (a := u * d) (by rw [ed]; exact int_add (by integral) (le_trans (by exact_mod_cast p.le) (deep it))) id
  rw [Ring.mul_inverse_cancel_right _ _ ud, ld, ← lk] at m
  have key := ((add_le_add (lenTo_le_len η (u * d)) (lenTo_le_len η k)).trans m.ge).trans (e ▸ l)
  rw [← ENNReal.ofReal_add (by simp) (by simp), ENNReal.ofReal_le_ofReal_iff (add_nonneg (by simp) (by positivity)), ed, Valued.LengthLaw.lenTo_add_of_le_v (deep it)] at key
  refine ⟨k, _, s, t, ik, iy, is, it, ?_, ?_⟩
  · rw [show a * k - b * (↑u⁻¹ * a * k) = w * (↑u⁻¹ * a * k) by rw [sub_eq_iff_eq_add', ← add_mul, ← e]; simp [← mul_assoc],
      size_eq_lenTo, lenTo_eq_self p.le (deep iy), div_self p.ne', sub_self]
  replace key := div_le_div_of_nonneg_right key p.le
  simp only [size_eq_lenTo, add_div, mul_div_cancel_right₀ _ p.ne'] at key ⊢; linarith

theorem IsProj.exists_square (h : IsProj e) (a : E) : ∃ w, 0 ≤ v w ∧ 1 - Curves.size η (e * a * w + (1 - e)) = ‖e‖ - Curves.size η (e * a) := by
  obtain ⟨w, iw, sq⟩ := Weight.exists_square h.idem h.int a
  have i : 0 ≤ v w := (within_iff_rks.1 iw).1
  have ea : e * (e * a * w) = e * a * w := by simp [← mul_assoc, h.idem]
  have z : e * (1 - e) = 0 := by simp [mul_sub, h.idem]
  refine ⟨w, i, ?_⟩
  simp only [size_eq (_ + _), rks_add_of_blocks h.int h.int ea z sq (by simp [sub_mul, h.idem]), Weight.rks_mul_isometry iw]
  rw [integral_add (integrableOn_rks _) (integrableOn_rks _), add_div, ← size_eq, ← size_eq, h.compl.size, (projAlong_one_sub h.int h.idem).rank, rk_ran]; ring

theorem IsProj.exists_pad (h : IsProj e) (ha : 0 ≤ v a) : ∃ d, 0 ≤ v d ∧ e * a ∣ᵥ e * d ∧ 1 - Curves.size η d = ‖e‖ - Curves.size η (e * a) :=
  have ⟨w, i, l⟩ := h.exists_square (η := η) a
  ⟨_, int_add (v_mul_nonneg (v_mul_nonneg h.int ha) i) h.compl.int, ⟨w, i, by simp [mul_add, mul_sub, ← mul_assoc, h.idem]⟩, l⟩

theorem exists_nearly_min {ι : Type*} {s : Set ι} {i} (m : i ∈ s) (f : ι → ℝ) (l : ∀ i ∈ s, 0 ≤ f i) (q : 0 < ε) : ∃ i ∈ s, ∀ j ∈ s, f i ≤ f j + ε := by
  obtain ⟨_, ⟨i, m, rfl⟩, h⟩ := Real.lt_sInf_add_pos (s := f '' s) ⟨_, i, m, rfl⟩ q
  exact ⟨i, m, fun j k => by linarith [csInf_le ⟨0, forall_mem_image.2 l⟩ (mem_image_of_mem f k)]⟩

theorem exists_compose (ha : 0 ≤ v a) (hb : 0 ≤ v b) (oa : a ⫫ x') (ob : b ⫫ x) (o : x' ⫫ x) (p : 0 < r) (q : 0 < ε) :
    ∃ t c y y' : E, 0 ≤ v t ∧ 0 ≤ v c ∧ 0 ≤ v y ∧ 0 ≤ v y' ∧ t ⫫ x ∧ t ⫫ x' ∧ size η (t * c - (a * y + b * y')) ≤ 0 ∧
      r * (1 - size η t) ≤ 1 - size η b + ε ∧ 1 - size η c ≤ r * (1 - size η a) + 3 * ε := by
  let S := {s : E × E | 0 ≤ v s.1 ∧ 0 ≤ v s.2 ∧ s.1 ⫫ x' ∧ ∃ y, 0 ≤ v y ∧ size η (s.1 * s.2 - b * y) ≤ 0}
  have one : (1, b) ∈ S := ⟨int_one, hb, oa.of (by simp), 1, int_one, by simp⟩
  obtain ⟨t, l, ⟨it, il, ot', y', iy', e'⟩, ot, min⟩ : ∃ t l, (t, l) ∈ S ∧ t ⫫ x ∧
      ∀ s ∈ S, 1 - size η l + r * (1 - size η t) ≤ 1 - size η s.2 + r * (1 - size η s.1) + ε := by
    obtain ⟨⟨t, l⟩, ⟨it, il, ot, y, iy, e⟩, min⟩ := exists_nearly_min one (fun s => 1 - size η s.2 + r * (1 - size η s.1))
      (fun s _ => add_nonneg (sub_nonneg.2 (size_le_one _)) (mul_nonneg p.le (sub_nonneg.2 (size_le_one _)))) q
    obtain ⟨g, f, h⟩ := (ob.prod o).exists_copy t
    obtain ⟨f, f'⟩ : g • b = b ∧ g • x' = x' := Prod.ext_iff.1 f
    refine ⟨g • t, g • l, ⟨int_smul g it, int_smul g il, f' ▸ ot.smul g, g • y, int_smul g iy, ?_⟩, h, by simpa only [size_smul] using min⟩
    rwa [← size_smul g, smul_sub, smul_mul', smul_mul', f] at e
  dsimp only at it il ot' e'
  obtain ⟨k, y, ik, iy, ok, e, lk⟩ : ∃ k y, 0 ≤ v k ∧ 0 ≤ v y ∧ k ⫫ x' ∧ size η (t * k - a * y) ≤ 0 ∧ 1 - size η k ≤ 1 - size η a + ε / r := by
    obtain ⟨k, y, s, u, ik, iy, -, -, e, lk⟩ := exists_ore η it ha (div_pos q p)
    obtain ⟨g, f, h⟩ := (ot'.prod oa).exists_copy k
    obtain ⟨f, f'⟩ : g • t = t ∧ g • a = a := Prod.ext_iff.1 f
    rw [← size_smul g, smul_sub, smul_mul', smul_mul', f, f'] at e
    exact ⟨_, _, int_smul g ik, int_smul g iy, h, e, by rw [size_smul]; linarith [size_le_one (η := η) (t * s + a * u)]⟩
  obtain ⟨m, w, s, u, im, iw, is, iu, f, lm⟩ := exists_ore η ik il q
  have step := min (t * k, m) ⟨v_mul_nonneg it ik, im, by dsimp only; apart, y' * w, by integral, by
    rw [show t * k * m - b * (y' * w) = t * (k * m - l * w) + (t * l - b * y') * w by noncomm_ring]
    grw [size_add_le, size_mul_le_right it, size_mul_le_left iw (_ - _), f, e', add_zero]⟩
  refine ⟨t, k * s + l * u, y * s, y' * u, it, by integral, by integral, by integral, ot, ot', ?_, ?_, ?_⟩
  · rw [show t * (k * s + l * u) - (a * (y * s) + b * (y' * u)) = (t * k - a * y) * s + (t * l - b * y') * u by noncomm_ring]
    grw [size_add_le, size_mul_le_left is, size_mul_le_left iu, e, e', add_zero]
  · have := min _ one
    simp only [size_one] at this; linarith [size_le_one (η := η) l]
  dsimp only at step
  linear_combination step + lm + r * le_size_mul (η := η) it ik + r * lk + mul_div_cancel₀ ε p.ne'

theorem exists_impose (it : 0 ≤ v t) (ia : 0 ≤ v a) (he : IsProj e) (hp : IsProj p) (o : p ⫫ e) (ot : p ⫫ t) (q : 0 < ε) :
    ∃ k, 0 ≤ v k ∧ 1 - size η k ≤ ‖p * e‖ - size η (p * e * a) + ε ∧ ∀ c, 0 ≤ v c → p ⫫ c → c * e = c →
      size η (c * (t * k)) ≤ size η (c * p * a) + (1 - ‖p‖) * size η (c * t) := by
  obtain ⟨d, id, ⟨w, iw, ew⟩, ld⟩ := (hp.mul he o).exists_pad (η := η) ia
  obtain ⟨k, y, s, u, ik, iy, -, -, f, l⟩ := exists_ore η it id q
  refine ⟨k, ik, by linarith [size_le_one (η := η) (t * s + d * u)], fun c ic oc ce => ?_⟩
  have cp : c * (p * e) = c * p := by rw [o.commute.eq, ← mul_assoc, ce]
  rw [show c * (t * k) = c * p * (t * k) + (1 - p) * (c * t) * k by rw [← oc.commute.eq]; noncomm_ring]
  grw [size_add_le, size_le_of_congr f (v_mul_nonneg ic hp.int), size_mul_le_left ik]
  rw [hp.compl.size_mul (by apart), (projAlong_one_sub hp.int hp.idem).rank, rk_ran,
    show c * p * (d * y) = c * p * a * (w * y) by rw [← cp]; simpa only [mul_assoc] using congrArg (c * · * y) ew]
  grw [size_mul_le_left (v_mul_nonneg iw iy)]

end FormsAsCovers.Blur.Curves
