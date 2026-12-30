import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Scheme
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace SteinbergForms.Canonical.Limit
open Filling Filling.Poles Lifting Finset AddMonoidAlgebra Filter
open Cox hiding exists_vertex exists_factor
open Exp (order)
open scoped NNReal NNRat
variable {n : ℕ}

theorem exists_vertex {α : Type} [Finite α] [Nonempty α] {N : ℕ} (e : Exp n) (P : Fin (N + 1) → Exp n) (Q : α → Exp n) {ξ : ℝ≥0} (big : (N : ℝ) < ξ)
    (h : ∀ v ≥ 0, ∃ q j, pairing (Q q) v + (ξ + 1) * pairing (P j) v ≤ pairing e v) :
    ∃ j, ∀ v ≥ 0, ∃ q i, pairing (Q q) v + ξ * pairing (P i) v + pairing (P j) v ≤ pairing e v := by
  have := ξ.coe_nonneg
  by_contra! z
  choose v p z using z
  choose q a using fun j => Finite.exists_min fun q => pairing (Q q) (v j)
  choose i b using fun j => Finite.exists_min fun i => pairing (P i) (v j)
  let c (j) := pairing (P j) (v j) - pairing (P (i j)) (v j)
  have pos (j) : 0 < c j := by
    obtain ⟨x, y, l⟩ := h _ (p j)
    nlinarith [z j (q j) (i j), a j x, b j y, show c j = _ - _ from rfl]
  obtain ⟨x, y, l⟩ := h (∑ j, (c j)⁻¹ • v j) (sum_nonneg fun j _ => smul_nonneg (inv_nonneg.2 (pos j).le) (p j))
  have (j : Fin (N + 1)) : (c j)⁻¹ * (pairing e (v j) - pairing (Q x) (v j) - (ξ + 1) * pairing (P y) (v j)) ≤ 1 - if j = y then (ξ + 1 : ℝ) else 0 := by
    rw [inv_mul_le_iff₀ (pos j)]
    split_ifs with e
    · subst e; linarith [z j (q j) (i j), a j x, show c j * (1 - (ξ + 1)) = (_ - _) * _ from rfl]
    · nlinarith [z j (q j) (i j), a j x, b j y, show c j = _ - _ from rfl]
  have := sum_le_sum (s := univ) fun j _ => this j
  simp [mul_sub, mul_left_comm _ (ξ + 1 : ℝ), ← mul_sum] at this l; linarith

theorem exists_factor {N M : ℕ} {e : Exp n} {P : Fin (N + 1) → Exp n} {Q : Fin (M + 1) → Exp n} [NeZero n] {ξ : ℝ≥0} (big : (N : ℝ) < ξ)
    (d : ∀ q j k, ((Q q).deg k + (ξ + 1) * (P j).deg k : ℝ) ≤ e.deg k) (l : order Q + (ξ + 1) • order P ≤ order fun _ : Unit => e) :
    ∃ j f, e = P j + f ∧ order Q + ξ • order P ≤ order fun _ : Unit => f := by
  have := ξ.coe_nonneg
  obtain ⟨j, h⟩ := exists_vertex e P Q big fun v p => by
    choose i m using fun k => Finite.exists_min (v k)
    let u : Val n := ⟨fun k j => NNReal.mk (v k j - v k (i k)) (sub_nonneg.2 (m k j)), fun k => ⟨i k, by simp⟩⟩
    have s (e : Exp n) : pairing e v = pairing e (u.1 · ·) + ∑ k, e.deg k * v k (i k) := by
      simp only [pairing_apply, Exp.deg, NNRat.cast_sum, sum_mul, ← sum_add_distrib, u, NNReal.coe_mk, ← mul_add, sub_add_cancel]
    obtain ⟨q, a⟩ := exists_eq_ciInf_of_finite (f := fun q => pairing (Q q) (u.1 · ·))
    obtain ⟨j, b⟩ := exists_eq_ciInf_of_finite (f := fun q => pairing (P q) (u.1 · ·))
    have l := NNReal.coe_le_coe.2 (l u)
    have d (k) := mul_le_mul_of_nonneg_right (d q j k) (p k (i k))
    simp only [Pi.add_apply, Pi.smul_apply, NNReal.coe_add, smul_eq_mul, NNReal.coe_mul, coe_order, ← a, ← b, ciInf_const] at l
    push_cast at l
    exact ⟨q, j, by simp only [s, Fin.sum_univ_two]; linarith [d 0, d 1]⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = P j + f := exists_add_of_le fun k i => by
    have p : (0 : Fin 2 → Fin n → ℝ) ≤ Pi.single k (Pi.single i 1) := by simp
    obtain ⟨q, x, l⟩ := h _ p
    have s (e : Exp n) : pairing e (Pi.single k (Pi.single i 1)) = e k i := by
      rw [pairing_apply, Fintype.sum_eq_single k fun _ h => by simp [h], Fintype.sum_eq_single i fun _ h => by simp [h]]; simp
    rw [← NNRat.cast_le (K := ℝ), ← s, ← s]
    nlinarith [pairing_nonneg (Q q) p, pairing_nonneg (P x) p]
  refine ⟨j, f, rfl, fun v => NNReal.coe_le_coe.1 ?_⟩
  obtain ⟨q, i, l⟩ := h (v.1 · ·) fun _ _ => NNReal.coe_nonneg _
  simp only [Pi.add_apply, Pi.smul_apply, NNReal.coe_add, smul_eq_mul, NNReal.coe_mul, coe_order, ciInf_const]
  grw [ciInf_le (Finite.bddBelow_range _) q, ciInf_le (Finite.bddBelow_range _) i]
  rw [pairing_add] at l; linarith

theorem order_smul {ι : Type} (c : ℚ≥0) (P : ι → Exp n) : order (c • P ·) = (c : ℝ≥0) • order P := by
  funext v; simp [order, NNReal.mul_iInf, mul_sum, mul_add, mul_assoc]

variable (A : Cox n) [NeZero n]

theorem skoda {N M : ℕ} (P : Fin (N + 1) → Exp n) (Q : Fin (M + 1) → Exp n) {d w : Weight} (hP : ∀ j, (P j).deg = d) (hQ : ∀ j k, (Q j).deg k < w k) {ξ : ℝ≥0}
    (lo : (N : ℝ) < ξ) (hi : (ξ : ℝ) ≤ N + 1) {s} (m : s ∈ A.form (w + (N + 2) • d) (order Q + (ξ + 1) • order P)) :
    ∃ t : Fin (N + 1) → A.Sum, (∀ j, t j ∈ A.form (w + (N + 1) • d) (order Q + ξ • order P)) ∧ s = ∑ j, A.scheme.mono (P j) * t j := by
  obtain ⟨⟨q, k⟩, least⟩ := Finite.exists_min fun x : Fin (M + 1) × Fin 2 => (w x.2 - (Q x.1).deg x.2 : ℚ)
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt (sub_pos.2 (NNRat.coe_lt_coe.2 (hQ q k))) (n : ℚ)
  lift δ to ℚ≥0 using p.le
  suffices h : _ ≤ (Submodule.pi .univ fun _ => A.form (w + (N + 1) • d) (order Q + ξ • order P)).map
      (∑ j, LinearMap.mulLeft ℚ (single (ofExp (P j)) 1 : A.Sum) ∘ₗ .proj j) from
    let ⟨t, a, e⟩ := (h : A.form _ _ ≤ _) m; ⟨t, by simpa using a, by simpa using e.symm⟩
  refine A.form_le (δ := δ) p fun D e a m pos s o small => ?_
  simp only [map_add, Pi.add_apply, deg_ofExp, Pi.smul_apply] at s
  simp only [nsmul_eq_mul] at s; push_cast at s
  obtain ⟨j, f, rfl, ord⟩ := exists_factor lo (fun x j i => by
    have : (Q x).deg i + (N + 1 + 1) * (P j).deg i ≤ e.deg i := NNRat.coe_le_coe.1 (by push_cast [hP]; linarith [s i, small i, least (x, i)])
    grw [hi]; exact_mod_cast this) o
  refine ⟨Pi.single j (single (D + ofExp f) a), fun i _ => ?_, by simp [Pi.single_apply, single_mul_single, add_left_comm]⟩
  obtain rfl | e := eq_or_ne i j
  · refine Submodule.subset_span ⟨D, f, a, m, pos, fun k => ?_, ord, by simp⟩
    have := s k
    rw [← deg_ofExp] at this
    simp [hP] at this ⊢; linarith
  · simp [e]

abbrev Germs := Germ (atTop : Filter ℕ) A.Sum

instance : Algebra ℚ (Germs A) := .ofModule (fun c g h => Germ.inductionOn₂ g h fun a b => congrArg Germ.ofFun (smul_mul_assoc c a b))
  fun c g h => Germ.inductionOn₂ g h fun a b => congrArg Germ.ofFun (mul_smul_comm c a b)

def late (P : ℕ → Submodule ℚ A.Sum) : Submodule ℚ (Germs A) where
  carrier := {g | ∃ a : ℕ → _, ↑a = g ∧ ∀ᶠ j in atTop, a j ∈ P j}
  zero_mem' := ⟨0, rfl, by simp⟩
  add_mem' := by rintro _ _ ⟨a, rfl, h⟩ ⟨b, rfl, k⟩; exact ⟨a + b, rfl, by filter_upwards [h, k] with _ using add_mem⟩
  smul_mem' c := by rintro _ ⟨a, rfl, h⟩; exact ⟨c • a, rfl, h.mono fun _ => Submodule.smul_mem _ c⟩

variable {A}

omit [NeZero n] in
theorem mem_eventualSubmodule {P} {a : ℕ → A.Sum} : ↑a ∈ late A P ↔ ∀ᶠ j in atTop, a j ∈ P j :=
  ⟨fun ⟨_, e, h⟩ => by filter_upwards [Germ.coe_eq.1 e, h] with _ e h using e ▸ h, fun h => ⟨a, rfl, h⟩⟩

omit [NeZero n] in
theorem mul_mem_eventualSubmodule {P Q R g h} (l : ∀ j, ∀ a ∈ P j, ∀ b ∈ Q j, a * b ∈ (R j : Submodule ℚ A.Sum)) : g ∈ late A P → h ∈ late A Q → g * h ∈ late A R := by
  rintro ⟨a, rfl, h⟩ ⟨b, rfl, k⟩; exact ⟨a * b, rfl, by filter_upwards [h, k] with j h k using l j _ h _ k⟩

omit [NeZero n] in
theorem monotone_eventualSubmodule : Monotone (late A) := fun _ _ l _ ⟨a, e, h⟩ => ⟨a, e, h.mono fun j h => l j h⟩

variable (A) in
def near (w : Weight) (φ : Val n → ℝ≥0) := ⨅ κ : Set.Iio (1 : ℚ≥0), late A fun _ => A.form w ((κ.1 : ℝ≥0) • φ)

omit [NeZero n] in
theorem near_zero (w) : near A w 0 = late A fun _ => A.form w 0 := by have : Nonempty (Set.Iio (1 : ℚ≥0)) := ⟨0, by simp⟩; simp only [near, smul_zero, iInf_const]

theorem exists_near {ι : Type} {w φ} {P : ℕ → (ι → A.Sum) → Prop}
    (h : ∀ κ ∈ Set.Ioo (0 : ℚ≥0) 1, ∀ᶠ j in atTop, ∃ t : ι → _, (∀ i, t i ∈ A.form w ((κ : ℝ≥0) • φ)) ∧ P j t) :
    ∃ t : ι → ℕ → A.Sum, (∀ i, ↑(t i) ∈ near A w φ) ∧ ∀ᶠ j in atTop, P j (t · j) := by
  obtain ⟨t, h⟩ := GaussianFoundations.exists_diagonal (l := atTop) (C := Set.Iio (1 : ℚ≥0)) (A := fun _ : ℕ => ι → A.Sum)
      (p := fun κ j t => (∀ i, t i ∈ A.form w ((κ.1 : ℝ≥0) • φ)) ∧ P j t) fun s => by
    obtain ⟨κ, a, b⟩ := exists_between ((Finset.sup_lt_iff (s := s) (f := Subtype.val) one_pos).2 fun κ _ => κ.2)
    exact (h κ ⟨pos_of_gt a, b⟩).mono fun j => .imp fun t h c m => ⟨fun i => A.scheme.form_anti w (fun v => by
      simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact (le_sup m).trans a.le) (h.1 i), h.2⟩
  exact ⟨fun i j => t j i, fun i => (Submodule.mem_iInf _).2 fun κ => mem_eventualSubmodule.2 ((h κ).mono fun _ h => h.1 i), (h ⟨0, by simp⟩).mono fun _ => And.right⟩

omit [NeZero n] in
theorem coe_sum {ι : Type} (s : Finset ι) (c : ι → A.Sum) (t : ι → ℕ → A.Sum) :
    ∑ i ∈ s, (↑(fun _ : ℕ => c i) * ↑(t i) : Germs A) = ↑(fun j => ∑ i ∈ s, c i * t i j) :=
  (map_sum (Germ.coeRingHom _) (fun i j => c i * t i j) s).symm.trans (congrArg Germ.ofFun (Finset.sum_fn ..))

variable (A) in
abbrev closed : Scheme n where
  B := Germs A
  form := near A
  form_anti w _ _ l := iInf_mono fun _ => monotone_eventualSubmodule fun _ => A.scheme.form_anti w (smul_le_smul_of_nonneg_left l zero_le)
  mul_mem h k := (Submodule.mem_iInf _).2 fun κ => mul_mem_eventualSubmodule (fun _ _ a _ b => by rw [smul_add]; exact A.scheme.mul_mem a b)
    ((Submodule.mem_iInf _).1 h κ) ((Submodule.mem_iInf _).1 k κ)
  mono e := ↑(fun _ : ℕ => A.scheme.mono e)
  mono_zero := by rw [A.scheme.mono_zero]; rfl
  mono_add _ _ := by rw [A.scheme.mono_add]; rfl
  mono_comm e g := g.inductionOn fun _ => congrArg Germ.ofFun (funext fun _ => A.scheme.mono_comm e _)
  mono_mem e := (Submodule.mem_iInf _).2 fun κ => mem_eventualSubmodule.2 (.of_forall fun _ => A.scheme.form_anti _
    (fun _ => mul_le_of_le_one_left zero_le (show (κ.1 : ℝ≥0) ≤ 1 from mod_cast (Set.mem_Iio.1 κ.2).le)) (A.scheme.mono_mem e))
  generates {N M} P Q d w hP hQ g := g.inductionOn fun s m => by
    obtain ⟨t, h, e⟩ := exists_near (A := A) (w := w + (N + 1) • d) (φ := order Q + (N + 1) • order P) (P := fun j t => s j = ∑ i, A.scheme.mono (P i) * t i) fun κ h => by
      have p : (0 : ℝ) < κ := mod_cast h.1
      have l : (κ : ℝ≥0) ≤ 1 := mod_cast h.2.le
      have lt : (κ : ℚ) < 1 := mod_cast h.2
      obtain ⟨c, lo, hi, e⟩ : ∃ c : ℚ≥0, κ ≤ c ∧ c < 1 ∧ N + κ + 1 = c * (N + 2) :=
        ⟨(N + κ + 1) / (N + 2), (le_div_iff₀ (by positivity)).2 (by qify; nlinarith), (div_lt_one (by positivity)).2 (by qify; linarith), by field_simp⟩
      refine (mem_eventualSubmodule.1 ((Submodule.mem_iInf _).1 m ⟨c, hi⟩)).mono fun j m => (skoda A P (κ • Q ·) (ξ := N + κ) hP (fun j k => lt_of_le_of_lt
        (sum_le_sum fun _ _ => mul_le_of_le_one_left zero_le h.2.le) (hQ j k)) (by simpa using p) (by simpa using NNReal.coe_le_coe.2 l)
        (A.scheme.form_anti _ (fun v => ?_) m)).imp fun t => And.imp_left fun h i => A.scheme.form_anti _ (fun v => ?_) (h i)
      all_goals simp only [order_smul, Pi.add_apply, Pi.smul_apply]; simp only [smul_eq_mul, nsmul_eq_mul, mul_add (_ : ℝ≥0) (order Q v), ← mul_assoc]
      · gcongr; exact_mod_cast e.le
      · gcongr; push_cast; nlinarith
    exact ⟨(t ·), h, (Germ.coe_eq.2 e).trans (coe_sum ..).symm⟩

end SteinbergForms.Canonical.Limit
