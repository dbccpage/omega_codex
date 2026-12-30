import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.IdentityPrinciple
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.Defs
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.MaximumPrinciple

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Set Lam
open Real (log log_inv log_pow log_mul)

variable [SteinbergRankThree.Datum] {m : ℕ} {T : Set Cl} {θ : ℝ}

def ray (v : Fin (m + 1) → Cl) : Hs m := pointAt fun i : Fin m => (v (.last m))⁻¹ * v i.castSucc

theorem vec_ray {v : Fin (m + 1) → Cl} (h : LinearIndependent ℚ_[ℓ] v) (i) : (ray v).vec i = (v (.last m))⁻¹ * v i :=
  congr(Hs.vec $(pointAt_coord (Hs.of v h)) i)

theorem form_ray {v : Fin (m + 1) → Cl} (h : LinearIndependent ℚ_[ℓ] v) (a) : (ray v).form a = (v (.last m))⁻¹ * ∑ i, a i • v i := by
  simp [Hs.form_apply, vec_ray h, Finset.mul_sum]

@[simp] theorem ray_vec (z : Hs m) : ray z.vec = z := by simp only [ray, z.vec_last, inv_one, one_mul]; exact pointAt_coord z

theorem ratOn_ray {v : Cl → Fin (m + 1) → Cl} (h : ∀ t ∈ T, LinearIndependent ℚ_[ℓ] (v t)) (r : ∀ i, RatOn T (v · i)) (i) :
    RatOn T fun t => (ray (v t)).vec i := (((r _).inv fun t k => (h t k).ne_zero _).mul (r i)).congr fun t k => (vec_ray (h t k) i).symm

theorem ratOn_smul {c : Cl → Hs m} (r : ∀ v, RatOn T fun t => coord (c t) v) (γ : GL (Fin (m + 1)) ℚ_[ℓ]) (i) : RatOn T fun t => (γ • c t).vec i := by
  have r (i) : RatOn T fun t => (c t).vec i := Fin.lastCases (by simpa using RatOn.const 1) r i
  have r (a) : RatOn T fun t => (c t).form a := by simp only [Hs.form_apply, Algebra.smul_def]; exact .sum fun i => .mul (.const _) (r i)
  simp only [Hs.vec_smul]; exact ((r _).inv fun t _ => Hs.factor_ne_zero γ _).mul (r _)

theorem IsSuper.annulus {P : Type} [Leaf P] {U : Set P} {u c} (h : IsSuper U u) (C : IsCurve T U c) (p : 0 ≤ θ) {x y : Cl} {A b : ℝ} (n : x ≠ 0) (l : ‖x‖ < 1)
    (g : 1 < ‖y‖) (inn : ∀ t, ‖x‖ < ‖t‖ → ‖t‖ < ‖y‖ → t ∈ T) (e : ∀ s, s = x ∨ s = y → ∀ᶠ t in gaussPoint, s * t ∈ T ∧ A + b * log ‖s‖ ≤ u θ (c (s * t))) :
    A ≤ u θ (c 1) := by
  obtain ⟨𝕜, hx, hy⟩ := ((Coef.eventually_mem x).and (Coef.eventually_mem y)).exists
  obtain ⟨⟨π, mπ⟩, k⟩ := exists_param 𝕜
  have lt := (k π mπ).2 le_rfl
  have q : 0 < ‖π‖ := (norm_pos_iff.2 l_ne).trans_le ((k ℓ (natCast_mem ..)).1 norm_l_lt)
  have ne := norm_pos_iff.1 q
  have pow {x} (hx : x ∈ 𝕜) (n : x ≠ 0) (l : ‖x‖ < 1) : ∃ i > 0, ‖x‖ = ‖π‖ ^ (i : ℕ) := by
    obtain ⟨i, a, b⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.2 n) l.le q lt
    have e := b.eq_of_not_lt fun b => by
      have b : ‖x / π ^ i‖ < 1 := by simpa [div_lt_one (pow_pos q i)]
      exact a.not_ge (by simpa [div_le_iff₀ (pow_pos q i), pow_succ'] using (k _ ⟨div_mem hx (pow_mem mπ.1 i), b.le⟩).1 b)
    exact ⟨i, Nat.pos_of_ne_zero (by rintro rfl; simp [e] at l), e⟩
  have ny := norm_pos_iff.1 (one_pos.trans g)
  obtain ⟨⟨i, i₀, ex⟩, j, j₀, ey⟩ := And.intro (pow hx n l) (pow (inv_mem hy) (inv_ne_zero ny) (norm_inv y ▸ inv_lt_one_of_one_lt₀ g))
  rw [norm_inv, inv_eq_iff_eq_inv] at ey
  have := Steps.chain (h.steps C ne lt) (a := 0) (b := y) ne lt (fun s m => h.nonneg _ (C.mem s m)) (M := j + i) (k := j) (A := A + b * log ‖y‖)
    (B := A + b * log ‖x‖) p p (fun t a b => inn _ (by simpa [ex, ey, lt_inv_mul_iff₀ (pow_pos q j), ← pow_add])
      (by simpa [mul_lt_iff_lt_one_right (one_pos.trans g)])) (by simpa using e y (.inr rfl))
    (((tendsto_affine (a := 0) (b := y * π ^ (j + i) / x) (by simp) (by simp [ex, ey, pow_add, ne])).eventually (e x (.inl rfl))).mono fun t h => by
      rwa [show x * (0 + y * π ^ (j + i) / x * t) = 0 + y * (π ^ (j + i) * t) by field_simp; ring] at h) j₀ (by omega)
    (x := (π ^ j)⁻¹ * y⁻¹) (by simp [ey, ne])
  convert this.2 using 1
  · simp only [ex, ey, log_inv, log_pow]; push_cast; field_simp; ring
  · simp [ne, ny]

def slide (r : ℝ) (z : Hs m) (t : Cl) (i : Fin (m + 1)) : Cl := (if ‖z.vec i‖ = r then t else 1) * z.vec i

theorem slide_mem {z : Hs m} (c : z ∈ Lam.chamber) {r : ℝ} (r₁ : 1 ≠ r) {t : Cl} (big : (ℓ : ℝ)⁻¹ ≤ ‖t‖ * r) (lo : ∀ i, ‖z.vec i‖ < r → ‖z.vec i‖ ≤ ‖t‖ * r)
    (hi : ∀ i, r < ‖z.vec i‖ → ‖t‖ * r ≤ ‖z.vec i‖)
    (g : ∀ a b, (∀ i, ‖z.vec i‖ = r → a i = 0) → (∀ i, ‖z.vec i‖ ≠ r → b i = 0) → ‖z.form a + z.form b * t‖ = max ‖z.form a‖ ‖z.form b * t‖) :
    ∃ y ∈ Lam.chamber, y.vec = slide r z t := by
  have n : t ≠ 0 := by rintro rfl; exact (inv_pos.2 l_pos).not_ge (by simpa only [norm_zero, zero_mul] using big)
  have o (a : Fin (m + 1) → ℚ_[ℓ]) (i) : ‖a i‖ * ‖slide r z t i‖ ≤ ‖∑ j, a j • slide r z t j‖ := by
    have o (a i) : ‖a i‖ * ‖z.vec i‖ ≤ ‖z.form a‖ := c.1 a i
    have e : ∑ j, a j • slide r z t j = (z.form fun i => if ‖z.vec i‖ = r then 0 else a i) + (z.form fun i => if ‖z.vec i‖ = r then a i else 0) * t := by
      simp only [Hs.form_apply, Finset.sum_mul, ← Finset.sum_add_distrib, slide]; congr! 1; split <;> simp [mul_comm]
    rw [e, g _ _ (by simp +contextual) (by simp +contextual), norm_mul]; grw [← o _ i, ← o _ i]
    unfold slide; split <;> simp [mul_comm ‖t‖, mul_assoc]
  refine ⟨⟨slide r z t, by simp [slide, r₁], Fintype.linearIndependent_iff.2 fun a e i => ?_⟩, ⟨o, ?_, fun i j l => ?_⟩, rfl⟩
  · have p : 0 < ‖slide r z t i‖ := by unfold slide; split <;> simp [n]
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left (by simpa [e] using o a i) p)
  · have : (ℓ : ℝ)⁻¹ ≤ ‖z.vec 0‖ := c.2.1
    change (ℓ : ℝ)⁻¹ ≤ ‖_ * _‖; split <;> simp_all only [norm_mul, one_mul]
  · have : ‖z.vec i‖ ≤ ‖z.vec j‖ := c.2.2 l
    change ‖_ * _‖ ≤ ‖_ * _‖; clear o g; split_ifs <;> simp only [norm_mul, one_mul] <;> grind

theorem norm_mul_ne {a b : ℚ_[ℓ]} {x y : ℝ} (n : a ≠ 0) (hx : x ∈ Icc (ℓ : ℝ)⁻¹ 1) (hy : y ∈ Ioo (ℓ : ℝ)⁻¹ 1) (d : x ≠ y) : ‖a‖ * x ≠ ‖b‖ * y := by
  have le {a b : ℚ_[ℓ]} (l : ‖a‖ < ‖b‖) : ‖a‖ ≤ ‖b‖ * (ℓ : ℝ)⁻¹ := (le_mul_inv_iff₀ l_pos).2 (Hs.mul_ell_le (a := a) (b := b) l)
  have p := norm_pos_iff.2 n
  intro e
  obtain l | l | l := lt_trichotomy ‖a‖ ‖b‖
  · nlinarith [le l, hx.2, hy.1]
  · exact d (mul_left_cancel₀ p.ne' (l ▸ e))
  · have : 0 < x := (inv_pos.2 l_pos).trans_le hx.1
    have : 0 < ‖b‖ := norm_pos_iff.2 (by rintro rfl; simp [n, this.ne'] at e)
    nlinarith [le l, hx.1, hy.2]

theorem IsSuper.le_on_chamber {u : ℝ → Hs m → ℝ} (h : IsSuper Lam.chamber u) (p : 0 ≤ θ) (A : ℝ) (b : Fin (m + 1) → ℝ)
    (l : ∀ z ∈ Lam.chamber, IsVertex z → A + ∑ i, b i * log ‖z.vec i‖ ≤ u θ z) {z} (c : z ∈ Lam.chamber) : A + ∑ i, b i * log ‖z.vec i‖ ≤ u θ z := by
  obtain ⟨S, s⟩ : ∃ S : Finset ℝ, ∀ i, ‖z.vec i‖ ∈ Ioo (ℓ : ℝ)⁻¹ 1 → ‖z.vec i‖ ∈ S := ⟨Finset.univ.image (‖z.vec ·‖), by simp⟩
  have icc {z : Hs m} (c : z ∈ Lam.chamber) (i) : ‖z.vec i‖ ∈ Icc (ℓ : ℝ)⁻¹ 1 := ⟨Hs.inv_le_vec c i, Hs.vec_le_one c i⟩
  induction S using Finset.induction generalizing z with
  | empty =>
    refine l z c (c.1.isVertex (r := fun i => if ‖z.vec i‖ = 1 then 1 else ℓ) fun i => NNReal.eq ?_)
    split_ifs with e
    · simpa
    · simpa using ((icc c i).1.eq_of_not_lt fun l => by simpa using s i ⟨l, (icc c i).2.lt_of_ne e⟩).symm
  | insert r S _ ih =>
    by_cases mr : r ∉ Ioo (ℓ : ℝ)⁻¹ 1
    · exact ih c fun i k => (Finset.mem_insert.1 (s i k)).resolve_left fun e => mr (e ▸ k)
    rw [not_not] at mr
    by_cases ex : ∀ i, ‖z.vec i‖ ≠ r
    · exact ih c fun i k => (Finset.mem_insert.1 (s i k)).resolve_left (ex i)
    obtain ⟨k, ek⟩ := not_forall_not.1 ex
    have r₀ := (inv_pos.2 l_pos).trans mr.1
    have fin := (finite_range z.vec).insert (ℓ : Cl)
    obtain ⟨x, mx, lo⟩ := exists_max_image _ norm (fin.sep (‖·‖ < r)) ⟨ℓ, .inl rfl, norm_ell.trans_lt mr.1⟩
    obtain ⟨y, my, hi⟩ := exists_min_image _ norm (fin.sep (r < ‖·‖)) ⟨1, .inr ⟨_, z.vec_last⟩, by simpa using mr.2⟩
    have big : (ℓ : ℝ)⁻¹ ≤ ‖x‖ := norm_ell ▸ lo ℓ ⟨.inl rfl, norm_ell.trans_lt mr.1⟩
    have one : ‖y‖ ≤ 1 := (hi 1 ⟨.inr ⟨_, z.vec_last⟩, by simpa using mr.2⟩).trans norm_one.le
    replace lo (i l) := lo (z.vec i) ⟨.inr ⟨i, rfl⟩, l⟩
    replace hi (i l) := hi (z.vec i) ⟨.inr ⟨i, rfl⟩, l⟩
    have mem {t : Cl} (a : ‖x‖ ≤ ‖t‖ * r) (b : ‖t‖ * r ≤ ‖y‖) := slide_mem c mr.2.ne' (big.trans a) (fun i l => (lo i l).trans a) fun i l => b.trans (hi i l)
    have C : IsCurve {t | ∃ y ∈ Lam.chamber, y.vec = slide r z t} Lam.chamber fun t => ray (slide r z t) := ⟨fun t ⟨y, c, e⟩ => by simpa [← e], fun v =>
      RatOn.congr (f := (slide r z · (Fin.castSucc v))) (by unfold slide; split <;> fun_prop) fun t ⟨y, c, e⟩ => by simp [← e, Hs.coord_eq]⟩
    refine (h.annulus C p (x := x / z.vec k) (y := y / z.vec k) (b := ∑ i, if ‖z.vec i‖ = r then b i else 0)
      (div_ne_zero (norm_pos_iff.1 ((inv_pos.2 l_pos).trans_le big)) (by simp)) (by simpa [ek, div_lt_one r₀] using mx.2)
      (by simpa [ek, one_lt_div r₀] using my.2) (fun t t₀ t₁ => ?_) fun w e => ?_).trans (by simp [show slide r z 1 = z.vec by ext; simp [slide]])
    · rw [norm_div, ek, div_lt_iff₀ r₀] at t₀; rw [norm_div, ek, lt_div_iff₀ r₀] at t₁
      refine mem t₀.le t₁.le fun a a' ha ha' => ?_
      obtain ⟨⟨i, ei⟩, j, ej⟩ := And.intro (Lam.exists_form_eq_term a) (Lam.exists_form_eq_term a')
      replace ei : ‖z.form a‖ = ‖a i‖ * ‖z.vec i‖ := congrArg NNReal.toReal (ei z c)
      replace ej : ‖z.form a'‖ = ‖a' j‖ * ‖z.vec j‖ := congrArg NNReal.toReal (ej z c)
      by_cases n : a i = 0
      · simp [show a = 0 by simpa [n] using ei, mul_nonneg]
      by_cases n' : a' j = 0
      · simp [show a' = 0 by simpa [n'] using ej]
      apply IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      rw [norm_mul, ei, ej, not_imp_comm.1 (ha' j) n', mul_assoc, mul_comm r]
      exact norm_mul_ne n (icc c i) ⟨big.trans_lt t₀, t₁.trans_le one⟩
        ((Ne.lt_or_gt (mt (ha i) n)).elim (fun l => ((lo i l).trans_lt t₀).ne) fun l => (t₁.trans_le (hi i l)).ne')
    obtain ⟨w, mw, w₀, w₁, rfl⟩ : ∃ v ∈ insert (ℓ : Cl) (range z.vec), (‖x‖ ≤ ‖v‖ ∧ ‖v‖ ≤ ‖y‖) ∧ ‖v‖ ≠ r ∧ w = v / z.vec k :=
      e.elim (fun e => ⟨x, mx.1, ⟨le_rfl, (mx.2.trans my.2).le⟩, mx.2.ne, e⟩) fun e => ⟨y, my.1, ⟨(mx.2.trans my.2).le, le_rfl⟩, my.2.ne', e⟩
    obtain ⟨𝕜, hz, hw⟩ := ((Coef.eventually_has z).and (Coef.eventually_mem (w / z.vec k))).exists
    filter_upwards [gauss_norm, gauss_field 𝕜] with t n g
    have e : ‖w / z.vec k * t‖ * r = ‖w‖ := by simp [n, ek, r₀.ne']
    have f (a) : z.form a ∈ 𝕜 := (Hs.isFn_form isFn_id a).apply_mem hz
    obtain ⟨v, cv, ev⟩ := mem (e ▸ w₀.1) (e ▸ w₀.2) fun a a' _ _ => by rw [← mul_assoc, g _ (f a) _ (mul_mem (f a') hw), norm_mul _ t, n, mul_one]
    refine ⟨⟨v, cv, ev⟩, ?_⟩
    rw [← ev, ray_vec]
    refine le_trans (le_of_eq ?_) (ih cv fun i => ?_)
    · rw [add_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]; congr! 2 with i
      rw [ev, slide]; split
      · rw [norm_mul, norm_mul, n, mul_one, log_mul (by simpa using norm_pos_iff.1 ((inv_pos.2 l_pos).trans_le (big.trans w₀.1))) (by simp)]; ring
      · simp
    rw [ev, slide]; split_ifs with d
    · rw [norm_mul, d, e]
      obtain rfl | ⟨j, rfl⟩ := mw
      exacts [by simp, fun k => (Finset.mem_insert.1 (s j k)).resolve_left w₁]
    · rw [one_mul]; exact fun k => (Finset.mem_insert.1 (s i k)).resolve_left d

theorem IsSuper.update {ι P : Type} [Fintype ι] [DecidableEq ι] [Leaf P] {U : Set (ι → P)} {Y : Set P} {u} (h : IsSuper U u) (z : ι → P) (j)
    (s : ∀ y ∈ Y, Function.update z j y ∈ U) : IsSuper Y fun θ y => u θ (Function.update z j y) := h.pull _ s fun T c C ⟨k, v⟩ => by
  obtain rfl | n := eq_or_ne k j
  exacts [by simpa using C.rat v, by simpa [n] using RatOn.const _]

theorem IsSuper.le_of_vertices {z : Fin 2 → Hs m} {u : ℝ → (Fin 2 → Hs m) → ℝ} {ψ : Fin 2 → Hs m → ℝ} (h : IsSuper {y | ∀ j, Lam.spread (z j) (y j) ≤ ℓ} u)
    (a : ∀ j, OnChambers (ψ j)) (t : 0 ≤ θ) (l : ∀ y : Fin 2 → Hs m, (∀ j, Lam.spread (z j) (y j) ≤ ℓ ∧ IsVertex (y j)) → ∑ j, ψ j (y j) ≤ u θ y) :
    ∑ j, ψ j (z j) ≤ u θ z := by
  have one (j) (y : Fin 2 → Hs m) (s : ∀ j, Lam.spread (z j) (y j) ≤ ℓ) (A : ℝ)
      (l : ∀ x, Lam.spread (z j) x ≤ ℓ → IsVertex x → A + ψ j x ≤ u θ (Function.update y j x)) : A + ψ j (z j) ≤ u θ (Function.update y j (z j)) := by
    obtain ⟨γ, c⟩ := Lam.exists_smul_mem_chamber (z j)
    rw [Hs.sl_smul] at c
    obtain ⟨B, b, e⟩ := a j γ.toGL⁻¹
    have sp (x) (k : x ∈ Lam.chamber) : Lam.spread (z j) (γ.toGL⁻¹ • x) ≤ ℓ := by rw [← Lam.spread_smul γ.toGL, smul_inv_smul]; exact Lam.spread_le_of_mem_chamber c k
    have := ((h.update (Y := {x | Lam.spread (z j) x ≤ ℓ}) y j fun x k => (Function.forall_update_iff y fun i x => Lam.spread (z i) x ≤ ℓ).2 ⟨k, fun i _ => s i⟩).pull
      (γ.toGL⁻¹ • ·) sp fun T c C v => ratOn_smul C.rat _ _).le_on_chamber t (A + B) b
        (fun x k v => by rw [add_assoc, ← e x k]; exact l _ (sp x k) (v.smul _)) c
    rwa [add_assoc, ← e _ c, inv_smul_smul] at this
  have := one 1 z (fun _ => by simpa using one_lt_ell.le) (ψ 0 (z 0)) fun x s v => ?_
  · simpa using this
  have := one 0 (Function.update z 1 x) (Fin.forall_fin_two.2 ⟨by simpa using one_lt_ell.le, s⟩) (ψ 1 x) fun x' s' v' => by
    simpa [add_comm] using l (Function.update (Function.update z 1 x) 0 x') (Fin.forall_fin_two.2 ⟨⟨s', v'⟩, s, v⟩)
  rwa [add_comm, Function.update_eq_self_iff.2 (by simp)] at this

end SteinbergForms.Length
