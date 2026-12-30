import Mathlib

noncomputable section

namespace FormsAsCovers.Blur.Long
open Filter Topology

structure HullFunction (S : Type*) [CommMonoid S] where
  toFun : S → ℝ → ℝ
  nonneg (X : S) {Λ : ℝ} : 0 ≤ Λ → 0 ≤ toFun X Λ
  le (X : S) {Λ : ℝ} : 0 ≤ Λ → toFun X Λ ≤ Λ
  mono (X : S) {Λ Λ' : ℝ} : 0 ≤ Λ → Λ ≤ Λ' → toFun X Λ ≤ toFun X Λ'
  concave (X : S) {Λ Λ' a b : ℝ} : 0 ≤ Λ → 0 ≤ Λ' → 0 ≤ a → 0 ≤ b → a + b = 1 → a * toFun X Λ + b * toFun X Λ' ≤ toFun X (a * Λ + b * Λ')
  dvd {X Y : S} {Λ : ℝ} : X ∣ Y → 0 ≤ Λ → toFun X Λ ≤ toFun Y Λ

namespace HullFunction
variable {S S' α : Type*} [CommMonoid S] [CommMonoid S'] {X Y Z X' Y' M V : S} {Λ Λ' ε δ c x : ℝ}

instance : CoeFun (HullFunction S) fun _ => S → ℝ → ℝ := ⟨toFun⟩

section
variable (h : HullFunction S)

@[simp] theorem zero (X) : h X 0 = 0 := (h.le X le_rfl).antisymm (h.nonneg X le_rfl)

theorem mul_le (X) (l : 0 ≤ Λ) (p : 0 ≤ c) (o : c ≤ 1) : c * h X Λ ≤ h X (c * Λ) := by
  simpa using h.concave X l le_rfl p (sub_nonneg.2 o) (by ring)

theorem le_add (X) (l : 0 ≤ Λ) (o : Λ ≤ Λ') : h X Λ' ≤ h X Λ + (Λ' - Λ) := by
  obtain ⟨c, ⟨p, q⟩, rfl⟩ : Λ ∈ (· * Λ') '' .Icc 0 1 := intermediate_value_Icc zero_le_one (by fun_prop) (by simp [l, o])
  nlinarith [h.mul_le X (l.trans o) p q, h.le X (l.trans o)]

@[simps] def shift (π : S' →* S) (B : S) (u : ℕ) : HullFunction S' where
  toFun X Λ := h (π X * B) (Λ * u) / u
  nonneg X _ l := div_nonneg (h.nonneg _ (by positivity)) (by positivity)
  le X _ l := div_le_of_le_mul₀ (by positivity) l (h.le _ (by positivity))
  mono X _ _ l o := div_le_div_of_nonneg_right (h.mono _ (by positivity) (by gcongr)) (by positivity)
  concave X Λ Λ' a b l l' p q o := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, add_mul, mul_assoc, mul_assoc]
    exact div_le_div_of_nonneg_right (h.concave _ (by positivity) (by positivity) p q o) (by positivity)
  dvd e l := div_le_div_of_nonneg_right (h.dvd (mul_dvd_mul_right (map_dvd π e) _) (by positivity)) (by positivity)

theorem exists_lim (𝒱 : Ultrafilter α) (m : α → HullFunction S) : ∃ g : HullFunction S, ∀ X {Λ}, 0 ≤ Λ → Tendsto (m · X Λ) 𝒱 (𝓝 (g X Λ)) := by
  have (X Λ) (l : 0 ≤ Λ) : ∃ v ∈ Set.Icc 0 Λ, Tendsto (m · X Λ) 𝒱 (𝓝 v) :=
    isCompact_Icc.ultrafilter_le_nhds' (𝒱.map (m · X Λ)) (Eventually.of_forall (f := (𝒱 : Filter α)) fun a => ⟨(m a).nonneg X l, (m a).le X l⟩)
  choose! g b t using this
  exact ⟨⟨g, fun X _ l => (b X _ l).1, fun X _ l => (b X _ l).2,
    fun X _ _ l o => le_of_tendsto_of_tendsto' (t X _ l) (t X _ (l.trans o)) fun a => (m a).mono X l o,
    fun X _ _ _ _ l l' p q o => le_of_tendsto_of_tendsto' (((t X _ l).const_mul _).add ((t X _ l').const_mul _)) (t X _ (by positivity)) fun a => (m a).concave X l l' p q o,
    fun e l => le_of_tendsto_of_tendsto' (t _ _ l) (t _ _ l) fun a => (m a).dvd e l⟩, fun X _ l => t X _ l⟩

@[irreducible] def lim (𝒱 : Ultrafilter α) (m : α → HullFunction S) : HullFunction S := (exists_lim 𝒱 m).choose

theorem tendsto_lim (𝒱 : Ultrafilter α) (m : α → HullFunction S) (X) (l : 0 ≤ Λ) : Tendsto (m · X Λ) 𝒱 (𝓝 (lim 𝒱 m X Λ)) := by
  rw [lim]; exact (exists_lim 𝒱 m).choose_spec X l

def Cov (ε : ℝ) (X Y : S) : Prop := ∀ M ⦃Λ⦄, 0 ≤ Λ → h (X * M) Λ ≤ h (Y * M) Λ + ε * Λ

def HullLe₂ (X Y : S) : Prop := ∀ M ⦃Λ⦄, 0 ≤ Λ → h (X * M) Λ ≤ h (Y * M) Λ

def Dom (X Y : S) : Prop := ∀ M ⦃Λ Λ'⦄, 0 ≤ Λ → Λ ≤ Λ' → h (X * M) Λ' - h (X * M) Λ ≤ h (Y * M) Λ' - h (Y * M) Λ

def Concave (V : S) : Prop := ∀ M ⦃Λ Λ'⦄, 0 ≤ Λ → 0 ≤ Λ' → h M Λ + h (V * (V * M)) Λ' ≤ 2 * h (V * M) ((Λ + Λ') / 2)

def Quot (p : ℝ) (X Y : S) : Prop := ∀ M ⦃Λ⦄, 0 ≤ Λ → p * (Λ - h (X * M) Λ) ≤ Λ - h (Y * M) Λ

end

variable {h : HullFunction S} {m : α → HullFunction S} {𝒱 : Ultrafilter α} {π : S' →* S} {B : S} {u : ℕ}

namespace HullLe₂
theorem of_dvd (e : X ∣ Y) : h.HullLe₂ X Y := fun _ _ => h.dvd (mul_dvd_mul_right e _)
protected theorem rfl : h.HullLe₂ X X := of_dvd dvd_rfl
theorem of_eq (e : X = Y) : h.HullLe₂ X Y := e ▸ .rfl
theorem trans (a : h.HullLe₂ X Y) (b : h.HullLe₂ Y Z) : h.HullLe₂ X Z := fun M _ l => (a M l).trans (b M l)
theorem le (a : h.HullLe₂ X Y) (l : 0 ≤ Λ) : h X Λ ≤ h Y Λ := by simpa using a 1 l
theorem mul_right (a : h.HullLe₂ X Y) (Z) : h.HullLe₂ (X * Z) (Y * Z) := fun M _ l => by simpa only [mul_assoc] using a (Z * M) l
theorem mul_left (a : h.HullLe₂ X Y) (Z) : h.HullLe₂ (Z * X) (Z * Y) := by simpa only [mul_comm] using a.mul_right Z
theorem mul (a : h.HullLe₂ X Y) (b : h.HullLe₂ X' Y') : h.HullLe₂ (X * X') (Y * Y') := (a.mul_right _).trans (b.mul_left _)

theorem prod {s : Finset α} {X Y : α → S} (a : ∀ j ∈ s, h.HullLe₂ (X j) (Y j)) : h.HullLe₂ (∏ j ∈ s, X j) (∏ j ∈ s, Y j) := by
  induction s using Finset.cons_induction with
  | empty => exact .rfl
  | cons j s _ e => simp only [Finset.prod_cons, Finset.forall_mem_cons] at *; exact a.1.mul (e a.2)

theorem pow (a : h.HullLe₂ X Y) (j : ℕ) : h.HullLe₂ (X ^ j) (Y ^ j) := by simpa using prod (s := .range j) fun _ _ => a
theorem cov (a : h.HullLe₂ X Y) (e : 0 ≤ ε) : h.Cov ε X Y := fun M _ l => le_add_of_le_of_nonneg (a M l) (by positivity)

theorem of_cov (a : ∀ ε > 0, h.Cov ε X Y) : h.HullLe₂ X Y := fun M Λ l => le_of_forall_pos_le_add fun ε e => by
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt e Λ
  linarith [a δ p M l]

theorem shift {X Y} (a : h.HullLe₂ (π X) (π Y)) : (h.shift π B u).HullLe₂ X Y := fun M _ l => by
  simp only [shift_toFun, map_mul, mul_assoc]; exact div_le_div_of_nonneg_right (a _ (by positivity)) (by positivity)

theorem lim (a : ∀ᶠ j in 𝒱, (m j).HullLe₂ X Y) : (lim 𝒱 m).HullLe₂ X Y := fun M _ l =>
  le_of_tendsto_of_tendsto (tendsto_lim _ _ _ l) (tendsto_lim _ _ _ l) (a.mono fun _ a => a M l)
end HullLe₂

instance : IsTrans S h.HullLe₂ := ⟨fun _ _ _ => HullLe₂.trans⟩

namespace Cov
theorem mono (a : h.Cov ε X Y) (o : ε ≤ δ) : h.Cov δ X Y := fun M _ l => (a M l).trans (by gcongr)
theorem trans (a : h.Cov ε X Y) (b : h.Cov δ Y Z) : h.Cov (ε + δ) X Z := fun M _ l => by linarith [a M l, b M l]
theorem left (a : h.Cov ε X Y) (b : h.HullLe₂ Z X) : h.Cov ε Z Y := by simpa using (b.cov le_rfl).trans a
theorem right (a : h.Cov ε X Y) (b : h.HullLe₂ Y Z) : h.Cov ε X Z := by simpa using a.trans (b.cov le_rfl)
theorem le (a : h.Cov ε X Y) (l : 0 ≤ Λ) : h X Λ ≤ h Y Λ + ε * Λ := by simpa using a 1 l
theorem mul_right (a : h.Cov ε X Y) (Z) : h.Cov ε (X * Z) (Y * Z) := fun M _ l => by simpa only [mul_assoc] using a (Z * M) l

theorem mul (a : h.Cov ε X Y) (b : h.Cov δ X' Y') : h.Cov (ε + δ) (X * X') (Y * Y') :=
  (a.mul_right _).trans (by simpa only [mul_comm] using b.mul_right Y)

theorem shift {X Y} (a : h.Cov ε (π X) (π Y)) (p : 0 < u) : (h.shift π B u).Cov ε X Y := fun M _ l => by
  simp only [shift_toFun, map_mul, mul_assoc]
  grw [a _ (by positivity)]; exact le_of_eq (by field_simp)

theorem lim (a : ∀ᶠ j in 𝒱, (m j).Cov ε X Y) : (lim 𝒱 m).Cov ε X Y := fun M _ l =>
  le_of_tendsto_of_tendsto (tendsto_lim _ _ _ l) ((tendsto_lim _ _ _ l).add_const _) (a.mono fun _ a => a M l)
end Cov

namespace Dom
theorem of_le (a : h.HullLe₂ X Y) (b : h.HullLe₂ Y X) : h.Dom X Y := fun M _ _ l o => sub_le_sub (a M (l.trans o)) (b M l)
protected theorem rfl : h.Dom X X := of_le .rfl .rfl
theorem trans (a : h.Dom X Y) (b : h.Dom Y Z) : h.Dom X Z := fun M _ _ l o => (a M l o).trans (b M l o)
theorem le (a : h.Dom X Y) : h.HullLe₂ X Y := fun M _ l => by simpa using a M le_rfl l
theorem mul_right (a : h.Dom X Y) (Z) : h.Dom (X * Z) (Y * Z) := fun M _ _ l o => by simpa only [mul_assoc] using a (Z * M) l o
theorem mul (a : h.Dom X Y) (b : h.Dom X' Y') : h.Dom (X * X') (Y * Y') := (a.mul_right _).trans (by simpa only [mul_comm] using b.mul_right Y)

theorem shift {X Y} (a : h.Dom (π X) (π Y)) : (h.shift π B u).Dom X Y := fun M _ _ l o => by
  simp only [shift_toFun, map_mul, mul_assoc, ← sub_div]; exact div_le_div_of_nonneg_right (a _ (by positivity) (by gcongr)) (by positivity)

theorem lim (a : ∀ᶠ j in 𝒱, (m j).Dom X Y) : (lim 𝒱 m).Dom X Y := fun M _ _ l o =>
  le_of_tendsto_of_tendsto ((tendsto_lim _ _ _ (l.trans o)).sub (tendsto_lim _ _ _ l)) ((tendsto_lim _ _ _ (l.trans o)).sub (tendsto_lim _ _ _ l))
    (a.mono fun _ a => a M l o)
end Dom

theorem Quot.shift {X Y} (a : h.Quot c (π X) (π Y)) (p : 0 < u) : (h.shift π B u).Quot c X Y := fun M Λ l => by
  simp only [shift_toFun, map_mul, mul_assoc]
  convert div_le_div_of_nonneg_right (a (π M * B) (Λ := Λ * u) (by positivity)) u.cast_nonneg using 1 <;> field_simp

theorem Quot.lim (a : ∀ᶠ j in 𝒱, (m j).Quot c X Y) : (lim 𝒱 m).Quot c X Y := fun M _ l =>
  le_of_tendsto_of_tendsto (((tendsto_lim _ _ _ l).const_sub _).const_mul _) ((tendsto_lim _ _ _ l).const_sub _) (a.mono fun _ a => a M l)

theorem Concave.shift {V} (a : h.Concave (π V)) : (h.shift π B u).Concave V := fun M Λ Λ' l l' => by
  simp only [shift_toFun, map_mul, mul_assoc]
  rw [← add_div, ← mul_div_assoc, div_mul_eq_mul_div, add_mul]
  exact div_le_div_of_nonneg_right (a _ (by positivity) (by positivity)) (by positivity)

theorem Concave.lim (a : ∀ j, (m j).Concave V) : (lim 𝒱 m).Concave V := fun M _ _ l l' =>
  le_of_tendsto_of_tendsto' ((tendsto_lim _ _ _ l).add (tendsto_lim _ _ _ l')) ((tendsto_lim _ _ _ (by positivity)).const_mul _) fun j => a j M l l'

theorem Concave.step (a : h.Concave V) (M) (l : 0 ≤ Λ) (p : 0 ≤ x) (j : ℕ) :
    j * h (M * V ^ (j + 1)) (Λ + x * (j + 1)) + h M Λ ≤ (j + 1) * h (M * V ^ j) (Λ + x * j) := by
  induction j with
  | zero => simp
  | succ j e =>
    have := a (M * V ^ j) (Λ := Λ + x * j) (Λ' := Λ + x * (j + 1 + 1)) (by positivity) (by positivity)
    rw [mul_left_comm V M, mul_left_comm V M, ← pow_succ', ← pow_succ', show (Λ + x * j + (Λ + x * (j + 1 + 1))) / 2 = Λ + x * (j + 1) by ring] at this
    push_cast
    linear_combination e + (j + 1) * this

theorem Concave.anti (a : h.Concave V) (M) (l : 0 ≤ Λ) (p : 0 ≤ x) {i j : ℕ} (q : 0 < i) (o : i ≤ j) :
    (h (M * V ^ j) (Λ + x * j) - h M Λ) / j ≤ (h (M * V ^ i) (Λ + x * i) - h M Λ) / i := by
  induction j, o using Nat.le_induction with
  | base => rfl
  | succ j o e =>
    have := q.trans_le o
    refine e.trans' ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_)
    push_cast; linarith [a.step M l p j]

def freeze (h : HullFunction S) (V : S) : HullFunction S := lim (hyperfilter ℕ) fun j => h.shift (.id S) (V ^ j) j

theorem hyperfilter_le_atTop_nat : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

theorem tendsto_freeze (h : HullFunction S) (V X) (l : 0 ≤ Λ) : Tendsto (fun j : ℕ => h (X * V ^ j) (Λ * j) / j) (hyperfilter ℕ) (𝓝 (h.freeze V X Λ)) :=
  tendsto_lim _ (fun j => h.shift (.id S) (V ^ j) j) X l

theorem Concave.freeze_le (a : h.Concave V) (X) (l : 0 ≤ Λ) {i : ℕ} (p : 0 < i) : h.freeze V X Λ ≤ h (X * V ^ i) (Λ * i) / i :=
  le_of_tendsto (h.tendsto_freeze V X l) (hyperfilter_le_atTop_nat ((eventually_ge_atTop i).mono fun j o => by simpa using a.anti X le_rfl l p o))

theorem Concave.newton (a : h.Concave V) (M) (l : 0 ≤ Λ) (p : 0 ≤ x) : h M Λ + h.freeze V M x ≤ h (M * V) (Λ + x) := by
  have := le_of_tendsto (b := h (M * V) (Λ + x) - h M Λ) ((h.tendsto_freeze V M p).sub ((tendsto_const_div_atTop_nhds_zero_nat (h M Λ)).mono_left hyperfilter_le_atTop_nat)) <|
    hyperfilter_le_atTop_nat <| (eventually_ge_atTop 1).mono fun j o => by
      refine le_trans ?_ (by simpa using a.anti M l p one_pos o)
      rw [sub_div]; gcongr
      exact h.mono _ (by positivity) (by linarith)
  linarith

theorem Concave.frozen (a : h.Concave V) : (h.freeze V).HullLe₂ V 1 := fun M Λ l => by
  refine le_of_tendsto_of_tendsto (h.tendsto_freeze V _ l)
    (by simpa only [add_zero] using (h.tendsto_freeze V _ l).add ((tendsto_const_div_atTop_nhds_zero_nat Λ).mono_left hyperfilter_le_atTop_nat))
    (hyperfilter_le_atTop_nat ((eventually_gt_atTop 0).mono fun j p => ?_))
  have q : 0 ≤ Λ * j := by positivity
  have := a.step M q le_rfl j
  simp only [zero_mul, add_zero, one_mul] at this ⊢
  rw [← add_div, mul_comm V, mul_assoc, ← pow_succ']
  gcongr
  exact le_of_mul_le_mul_left (a := (j : ℝ)) (by linarith [h.nonneg M q, h.le (M * V ^ j) q]) (by positivity)

def level (h : HullFunction S) (F : ℕ → S) (d e : ℕ) : HullFunction S := if e < d then (level h F d (e + 1)).freeze (F e) else h

variable {F : ℕ → S} {d e e' : ℕ}

theorem level_of_lt (o : e < d) : h.level F d e = (h.level F d (e + 1)).freeze (F e) := by rw [level, ite_eq_left o]
theorem level_of_le (o : d ≤ e) : h.level F d e = h := by rw [level, ite_eq_right o.not_gt]
@[simp] theorem level_self : h.level F d d = h := level_of_le le_rfl

theorem level_induction {P : ℕ → HullFunction S → Prop} (top : ∀ e ≥ d, P e h) (step : ∀ e < d, P (e + 1) (h.level F d (e + 1)) → P e ((h.level F d (e + 1)).freeze (F e))) (e) :
    P e (h.level F d e) := by
  fun_induction level h F d e with
  | case1 e o i => exact step e o i
  | case2 e o => exact top e (not_lt.1 o)

theorem HullLe₂.freeze (a : h.HullLe₂ X Y) : (h.freeze V).HullLe₂ X Y := .lim (.of_forall fun _ => .shift a)
theorem HullLe₂.level (a : h.HullLe₂ X Y) : (h.level F d e).HullLe₂ X Y := level_induction (P := fun _ h => h.HullLe₂ X Y) (fun _ _ => a) (fun _ _ a => a.freeze) e

theorem HullLe₂.lower (a : (h.level F d e').HullLe₂ X Y) (o : e ≤ e') : (h.level F d e).HullLe₂ X Y :=
  level_induction (P := fun e h => e ≤ e' → h.HullLe₂ X Y) (fun e l o => by rwa [level_of_le (le_trans l o)] at a)
    (fun e l i o => by obtain rfl | o := o.eq_or_lt; exacts [by rwa [level_of_lt l] at a, (i o).freeze]) e o

theorem Cov.level (a : h.Cov ε X Y) : (h.level F d e).Cov ε X Y :=
  level_induction (P := fun _ h => h.Cov ε X Y) (fun _ _ => a) (fun _ _ a => .lim (hyperfilter_le_atTop_nat ((eventually_gt_atTop 0).mono fun _ => .shift a))) e

theorem Quot.level (a : h.Quot c X Y) : (h.level F d e).Quot c X Y :=
  level_induction (P := fun _ h => h.Quot c X Y) (fun _ _ => a) (fun _ _ a => .lim (hyperfilter_le_atTop_nat ((eventually_gt_atTop 0).mono fun _ => .shift a))) e

theorem Dom.level (a : h.Dom X Y) : (h.level F d e).Dom X Y :=
  level_induction (P := fun _ h => h.Dom X Y) (fun _ _ => a) (fun _ _ a => .lim (.of_forall fun _ => .shift a)) e

theorem Concave.level (a : h.Concave V) : (h.level F d e).Concave V :=
  level_induction (P := fun _ h => h.Concave V) (fun _ _ => a) (fun _ _ a => .lim fun _ => .shift a) e

theorem frozen (a : ∀ i, h.Concave (F i)) {i} (o : e ≤ i) (l : i < d) : (h.level F d e).HullLe₂ (F i) 1 :=
  .lower (by rw [level_of_lt l]; exact (a i).level.frozen) o

theorem level_le (a : ∀ i, h.Concave (F i)) (X) (l : 0 ≤ Λ) {j : ℕ} (p : 0 < j) :
    h.level F d e X Λ ≤ h (X * (∏ i ∈ .Ico e d, F i) ^ j) (Λ * j ^ (d - e)) / j ^ (d - e) := by
  refine level_induction (P := fun e g => ∀ X Λ, 0 ≤ Λ → g X Λ ≤ h (X * (∏ i ∈ .Ico e d, F i) ^ j) (Λ * j ^ (d - e)) / j ^ (d - e))
    (fun e o X Λ _ => by simp [Nat.sub_eq_zero_of_le o, Finset.Ico_eq_empty_of_le o]) (fun e o i X Λ l => ?_) e X Λ l
  grw [(a e).level.freeze_le X l p, i _ _ (by positivity)]
  rw [Finset.prod_eq_prod_Ico_succ_bot o, show d - e = d - (e + 1) + 1 by omega, div_div, ← pow_succ, mul_pow, mul_assoc, mul_assoc, ← pow_succ']

theorem eventually_lt_of_level (a : ∀ i, h.Concave (F i)) (l : 0 ≤ Λ) (o : h.level F d e X Λ < c) :
    ∀ᶠ j : ℕ in atTop, h (X * (∏ i ∈ .Ico e d, F i) ^ j) (Λ * j ^ (d - e)) < c * j ^ (d - e) := by
  refine level_induction (P := fun e g => ∀ X Λ c, 0 ≤ Λ → g X Λ < c → ∀ᶠ j : ℕ in atTop, h (X * (∏ i ∈ .Ico e d, F i) ^ j) (Λ * j ^ (d - e)) < c * j ^ (d - e))
    (fun e o X Λ c _ lt => .of_forall fun _ => by simpa [Nat.sub_eq_zero_of_le o, Finset.Ico_eq_empty_of_le o]) (fun e o next X Λ c l lt => ?_) e X Λ c l o
  obtain ⟨i, (p : 0 < i), lt⟩ := (((eventually_gt_atTop 0).filter_mono hyperfilter_le_atTop_nat).and ((tendsto_freeze _ _ X l).eventually_lt_const lt)).exists
  filter_upwards [next _ _ _ (by positivity) ((div_lt_iff₀ (by positivity)).1 lt), eventually_ge_atTop i] with j lt le
  rw [Finset.prod_eq_prod_Ico_succ_bot o, show d - e = d - (e + 1) + 1 by omega, pow_succ, mul_comm (F e), mul_pow, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have q := p.trans_le le
  have := (a e).anti (X * (∏ i ∈ .Ico (e + 1) d, F i) ^ j) (x := Λ * j ^ (d - (e + 1))) le_rfl (by positivity) p le
  simp only [zero, sub_zero, zero_add] at this
  rw [mul_right_comm, mul_right_comm Λ, mul_right_comm c] at lt
  exact (div_lt_iff₀ (by positivity)).1 (this.trans_lt ((div_lt_iff₀ (by positivity)).2 lt))

end HullFunction
end FormsAsCovers.Blur.Long
