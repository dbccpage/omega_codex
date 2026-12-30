import Gln.GaussianModel.RankTwo.Leaf.Jensen.Basic

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι β γ : Type} [Finite ι] {α α' : Type*} {𝒜 : Line τ F} {𝓕 : Functions 𝒜}

structure Jensen.Full (M : β → K.Mod ι) : Prop where
  span (i) : ValuedField.span (M i) = ⊤
  core (i) : ValuedField.core (M i) = ⊥
  comm (i j) : M i ≲ M j

theorem Jensen.full {M : β → K.Mod ι} (w : ∀ i, M i ≋ ball 0) : Full M :=
  ⟨fun i => by simp [(w i).span_eq], fun i => core_eq_bot (w i).1, fun i j => (w i).1.trans (w j).2⟩

theorem Jensen.Full.len_eq {M : β → K.Mod ι} (m : Full M) {t i j} (l : twist t (M j) ≤ M i) (Z) :
    len (M i) (twist t (M j) ⊔ sub Z) = vol (M i ⊔ sub Z) (M j ⊔ sub Z) + t * exc ⊤ Z := by
  have e := vol_twist_right t (M i ⊔ sub Z) (M j ⊔ sub Z) (by within [m.comm i j, m.comm j i])
  rw [Hom.map_sup, twist_sub, vol_of_ge (sup_le_sup_right l _), len_sup_of_le le_sup_right] at e
  simp [e, freeRk, m.span, m.core, exc]

namespace Place
variable (V : Place 𝓕 K) (H : Heights 𝓕)

def Tame (l : Filter Pt) : Prop := ∀ x, ∀ᶠ T in atTop, ∀ᶠ z in l, V.abs (z.2 - x) ∈ Set.Icc (V.radius T) (V.radius (-T))

def Approx (n : ℝ) (l : Filter Pt) (η : ℝ) (W : β → Pt → ℝ) : Prop := ∃ (A : Pt → F.Sub Unit) (M : β → K.Mod Unit) (c : ℝ), 0 ≤ c ∧ 𝓕.Fn A ∧
  0 < corank A ∧ Jensen.Full M ∧ c * H.ht A ≤ n ∧ ∀ i j, ∀ᶠ z in l, |c * V.expAt A (M i) (M j) z - (W i z - W j z)| ≤ η

structure Degree (n : ℝ) (W : α → Pt → ℝ) : Prop where
  regular (i j) : Regular fun z => W i z - W j z
  approx {β : Type} [Finite β] (e : β → α) {l η} : V.Tame l → 0 < η → V.Approx H (n + η) l η fun i => W (e i)

theorem tame_gauss (w : Qbar) (t : ℚ) : V.Tame ((V.gauss w t).comap Prod.snd) := fun x => (eventually_ge_atTop |V.level w t x|).mono fun T l =>
  ((V.eventually_abs w t x).comap _).mono fun z e => by rw [e, ← radius_level]; simpa using (abs_le.1 l).symm

variable {V H} {n n' : ℝ} {W W' : α → Pt → ℝ}

theorem Tame.iSup [Finite β] {l : β → Filter Pt} (h : ∀ i, V.Tame (l i)) : V.Tame (⨆ i, l i) := fun x =>
  (eventually_all.2 (h · x)).mono fun _ => eventually_iSup.2

theorem Tame.generic {l} (h : V.Tame l) : l ≤ generic := Tendsto.le_comap <| le_cofinite_iff_eventually_ne.2 fun x =>
  (h x).exists.elim fun T h => h.mono fun z h (e : z.2 = x) => (V.radius_pos T).not_ge (by simpa [e] using h.1)

theorem Tame.affine {l} (h : V.Tame l) {k : FldInt} (n : k ≠ 0) (w : Pt) : V.Tame (l.map (dilate k · + w)) := fun x => by
  have : intEmb k ≠ 0 := by simpa [intEmb]
  obtain ⟨T, h⟩ := (h ((x - w.2) / intEmb k)).exists
  refine (eventually_ge_atTop (T + |(V.ord k : ℝ)|)).mono fun T' l => eventually_map.2 (h.mono fun z h => ?_)
  rw [show (dilate k z + w).2 - x = intEmb k * (z.2 - (x - w.2) / intEmb k) by simp; field_simp; ring, map_mul, V.abs_eq_radius n]
  exact ⟨.trans' (mul_le_mul_of_nonneg_left h.1 (V.radius_pos _).le) (by simp [← radius_add]; grind),
    .trans (mul_le_mul_of_nonneg_left h.2 (V.radius_pos _).le) (by simp [← radius_add]; grind)⟩

namespace Degree

theorem of_near (r : ∀ i j, Regular fun z => W i z - W j z) (h : ∀ (β : Type) [Finite β] (e : β → α) l, V.Tame l → ∀ η > 0,
    ∃ W' : β → Pt → ℝ, V.Degree H (n + η) W' ∧ ∀ i j, ∀ᶠ z in l, |W' i z - W' j z - (W (e i) z - W (e j) z)| ≤ η) : V.Degree H n W := by
  refine ⟨r, fun e l η t p => ?_⟩
  obtain ⟨W', d, h⟩ := h _ e l t _ (half_pos p)
  obtain ⟨A, M, c, p, f, r, m, l, a⟩ := d.approx id t (half_pos p)
  exact ⟨A, M, c, p, f, r, m, by linarith, fun i j => ((a i j).and (h i j)).mono (by grind)⟩

variable (h : V.Degree H n W)
include h

theorem comp (e : α' → α) : V.Degree H n fun i => W (e i) := ⟨fun _ _ => h.regular .., fun f => h.approx (e ∘ f)⟩

theorem mono (l : n ≤ n') : V.Degree H n' W :=
  ⟨h.regular, fun e _ _ t p => have ⟨A, M, c, p, f, r, m, _, a⟩ := h.approx e t p; ⟨A, M, c, p, f, r, m, by linarith, a⟩⟩

theorem nonneg : 0 ≤ n := le_of_forall_pos_le_add fun _ p =>
  have ⟨_, _, _, p, f, _, _, l, _⟩ := h.approx Empty.elim (V.tame_gauss 0 0) p; (mul_nonneg p (H.nonneg f)).trans l

theorem congr' (e : ∀ i j, ∀ᶠ z in generic, W i z - W j z = W' i z - W' j z) : V.Degree H n W' :=
  of_near (fun i j => (h.regular i j).congr (e i j)) fun _ _ f _ t η p =>
    ⟨_, (h.comp f).mono (by linarith), fun i j => t.generic ((e (f i) (f j)).mono fun z e => by simp [e, p.le])⟩

theorem congr (e : ∀ i j z, W i z - W j z = W' i z - W' j z) : V.Degree H n W' := h.congr' fun i j => .of_forall (e i j)

theorem smul {c : ℝ} (o : 0 ≤ c) : V.Degree H (c * n) fun i z => c * W i z := by
  refine ⟨fun i j => by simpa only [mul_sub] using (Regular.const c).mul (h.regular i j), fun e l η t p => ?_⟩
  obtain ⟨δ, p, d⟩ := exists_pos_mul_lt p c
  obtain ⟨A, M, c', p, f, r, m, l, a⟩ := h.approx e t p
  refine ⟨A, M, c * c', by positivity, f, r, m, by nlinarith, fun i j => (a i j).mono fun z a => d.le.trans' ?_⟩
  rw [mul_assoc, ← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg o]; gcongr

theorem affine {k : FldInt} (o : k ≠ 0) (w : Pt) : V.Degree H n fun i z => W i (dilate k z + w) := by
  refine ⟨fun i j => (h.regular i j).affine o w, fun e l η t p => ?_⟩
  obtain ⟨A, M, c, p, f, r, m, l, a⟩ := h.approx e (t.affine o w) p
  exact ⟨_, M, c, p, f.affine w o, by rwa [corank, f.rank_affine w o], m, l.trans' (by gcongr; exact H.affine w o f), a⟩

theorem translate (w : Pt) : V.Degree H n fun i z => W i (z + w) := by simpa using h.affine one_ne_zero w

variable {s : Finset γ} {P : γ → Ultrafilter Pt} {w : γ → Qbar} {t : γ → ℚ}

theorem sum_le (m : α) (e : β → α) {u : Finset β} {c : β → γ → ℝ} {b : ℝ} (o : ∀ i ∈ s, V.Over (P i) (w i) (t i)) (b0 : 0 ≤ b)
    (J : ∀ A (M : Option u → K.Mod Unit), 𝓕.Fn A → 0 < corank A → Jensen.Full M → ∑ j : u, ∑ i ∈ s, c j i * ∫ θ, V.exponent A (P i) (M none) (M j) θ ≤ H.ht A * b) :
    ∑ j ∈ u, ∑ i ∈ s, c j i * ∫ θ, value (P i) (fun z => W m z - W (e j) z) θ ≤ n * b := by
  have : Continuous fun η => (n + η) * b + ∑ j : u, ∑ i ∈ s, |c j i| * η := by fun_prop
  refine ge_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds (this.tendsto' _ _ (by simp))) (eventually_nhdsWithin_of_forall fun η p => ?_)
  obtain ⟨A, M, k, p, f, r, M', l, near⟩ := h.approx (fun j : Option u => j.elim m (e ·)) (.iSup fun i : s => V.tame_gauss (w i) (t i)) p
  grw [← l, mul_assoc, ← J A M f r M', ← sum_coe_sort u]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun i mi => ?_
  have r := (Regular.const k).mul (V.regular_expAt f (M none) (M j) ⟨M'.comm .., M'.comm ..⟩)
  have g := (o i mi).generic
  have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := MeasureTheory.volume) (C := η) <| .of_forall fun θ =>
    le_of_tendsto ((r.tendsto_value g θ).sub ((h.regular m (e j)).tendsto_value g θ)).norm <| by
      simpa using (eventually_iSup.1 (near none j) ⟨i, mi⟩).filter_mono ((o i mi).rotate θ).le
  rw [MeasureTheory.integral_sub (r.integrable_value g) ((h.regular ..).integrable_value g)] at this
  simp only [value_const_mul, MeasureTheory.integral_const_mul, ← exponent_eq_value, MeasureTheory.Measure.real, MeasureTheory.measure_univ,
    ENNReal.toReal_one, mul_one, Real.norm_eq_abs] at this
  linarith [(abs_le.1 ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left this (abs_nonneg (c j i))))).1]

variable (J : V.Jensen H)
include J

theorem jensen (m : α) (e : β → α) {u : Finset β} {c : β → γ → ℝ} {a : β → ℝ} {b : ℝ} (o : ∀ i ∈ s, V.Over (P i) (w i) (t i))
    (z : ∀ j ∈ u, ∑ i ∈ s, c j i = 0) (lo : ∀ j ∈ u, ∀ x, a j ≤ ∑ i ∈ s, c j i * V.level (w i) (t i) x)
    (hi : ∀ x, ∑ j ∈ u, ∑ i ∈ s, c j i * V.level (w i) (t i) x ≤ b) :
    ∑ j ∈ u, ∑ i ∈ s, c j i * ∫ θ, value (P i) (fun z => W m z - W (e j) z) θ ≤ n * (b - ∑ j ∈ u, a j) := by
  classical
  refine h.sum_le m e o (sub_nonneg.2 ((sum_le_sum (lo · · 0)).trans (hi 0))) fun A M f _ m => ?_
  refine (J (M := M none) (fun j => M (if m : j ∈ u then some ⟨j, m⟩ else none)) u s P w t c a b f (m.span _)
    (fun X l => by simpa [m.core] using le_core_iff.2 l) (fun _ => ⟨m.comm .., m.comm ..⟩) o z lo hi).trans' ?_
  rw [← sum_coe_sort u]; simp

theorem two (m m' : α) {c : γ → ℝ} {a b : ℝ} (o : ∀ i ∈ s, V.Over (P i) (w i) (t i)) (z : ∑ i ∈ s, c i = 0)
    (l : ∀ x, ∑ i ∈ s, c i * V.level (w i) (t i) x ∈ Set.Icc a b) : ∑ i ∈ s, c i * ∫ θ, value (P i) (fun z => W m z - W m' z) θ ≤ n * (b - a) := by
  simpa only [sum_singleton] using h.jensen J m (fun _ => m') (u := {()}) (c := fun _ => c) (a := fun _ => a) o (fun _ _ => z) (fun _ _ x => (l x).1)
    (b := b) fun x => by simpa using (l x).2

end Degree

theorem Jensen.two (J : V.Jensen H) {A : Pt → F.Sub ι} {M M' : K.Mod ι} {s : Finset γ} {P : γ → Ultrafilter Pt} {w : γ → Qbar} {t : γ → ℚ} {c : γ → ℝ}
    {a b : ℝ} (f : 𝓕.Fn A) (m : M ≋ ball 0) (m' : M' ≋ ball 0) (o : ∀ i ∈ s, V.Over (P i) (w i) (t i)) (z : ∑ i ∈ s, c i = 0)
    (l : ∀ x, ∑ i ∈ s, c i * V.level (w i) (t i) x ∈ Set.Icc a b) : ∑ i ∈ s, c i * ∫ θ, V.exponent A (P i) M M' θ ≤ H.ht A * (b - a) := by
  simpa only [sum_singleton] using J (M := M) (fun _ => M') {()} s P w t (fun _ => c) (fun _ => a) b f (by simp [m.span_eq])
    (fun X l => by simpa [m.core_eq] using le_core_iff.2 l) (fun _ => m'.trans m.symm) o (fun _ _ => z) (fun _ _ x => (l x).1) fun x => by simpa using (l x).2

end Place
end RankTwoForms.Leaf
