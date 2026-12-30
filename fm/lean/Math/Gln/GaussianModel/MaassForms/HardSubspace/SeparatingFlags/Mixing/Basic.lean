import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.Defs

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open GaussianFoundations GaussianFoundations.Flag Finset Function MeasureTheory
open scoped BigOperators
variable {L : Lin} {α : Type} {β : Type*} [LinearOrder β] {r : α → β} {S T : Set α}

def incr (m : Set α → ℝ) (r : α → β) (a : α) : ℝ := m {b | r b ≤ r a} - m {b | r b < r a}

theorem sum_incr (m : Set α → ℝ) (i : Injective r) (s : Finset α) (h : ∀ a ∈ s, ∀ b, r b ≤ r a → b ∈ s) : ∑ a ∈ s, incr m r a = m s - m ∅ := by
  classical
  induction s using induction_on_max_value r with
  | empty => simp
  | insert a s n l ih =>
    have lt (b) (m : b ∈ s) : r b < r a := (l b m).lt_of_ne fun e => n (i e ▸ m)
    have e : {b | r b ≤ r a} = ↑(insert a s) := by ext; grind
    have e' : {b | r b < r a} = s := by ext b; have := h a (by simp) b; grind
    rw [sum_insert n, ih fun b m c _ => by have := h b (by simp [m]) c; grind, incr, e, e']; ring

theorem sum_incr_le {m : Set α → ℝ} (i : Injective r) (h : ∀ S T, m (S ∪ T) + m (S ∩ T) ≤ m S + m T) (s : Finset α) : ∑ a ∈ s, incr m r a ≤ m s - m ∅ := by
  classical
  induction s using induction_on_max_value r with
  | empty => simp
  | insert a s n l ih =>
    have lt (b) (m : b ∈ s) : r b < r a := (l b m).lt_of_ne fun e => n (i e ▸ m)
    have e : ↑(insert a s) ∪ {b | r b < r a} = {b | r b ≤ r a} := by ext b; have := @i b a; grind
    have e' : ↑(insert a s) ∩ {b | r b < r a} = (s : Set α) := by ext; grind
    have := h ↑(insert a s) {b | r b < r a}
    rw [e, e'] at this; rw [sum_insert n, incr]; linarith

variable [Fintype α]

@[simp] theorem summands_univ : (summands .univ : L.Sub α) = ⊤ := by ext; simp
@[simp] theorem summands_empty : (summands ∅ : L.Sub α) = ⊥ := by ext; simp [funext_iff]
theorem summands_inter : (summands (S ∩ T) : L.Sub α) = summands S ⊓ summands T := by ext; simp; grind

def rootMeanSquare₂ (f : α → ℝ) : ℝ := √(𝔼 a, f a ^ 2)

theorem rootMeanSquare_sq₂ (f : α → ℝ) : rootMeanSquare₂ f ^ 2 = 𝔼 a, f a ^ 2 := Real.sq_sqrt (by positivity)

variable [Ranked L] (F G : GaussianFoundations.Flag (L.Sub α)) (f g : α → ℝ)

def d : ℝ := F.d2 G / √(Fintype.card α)

theorem d_nonneg : 0 ≤ d F G := div_nonneg (by simp) (by positivity)
theorem d_comm : d F G = d G F := by rw [d, d2_comm, d]
theorem d_sq : d F G ^ 2 = F.d2 G ^ 2 / Fintype.card α := by simp [d, div_pow]
theorem d_triangle (H) : d F H ≤ d F G + d G H := by rw [d, d, d, ← add_div]; gcongr; apply d2_triangle

theorem norm_ofFun : ‖(ofFun f : GaussianFoundations.Flag (L.Sub α))‖ = √(∑ a, f a ^ 2) := by
  let : MeasurableSpace α := ⊤
  rw [← Real.sqrt_sq (Flag.norm_nonneg _), norm_sq, show (ofFun f).law = Measure.count.map f from law_ofVar .., integral_map .of_discrete (by fun_prop), integral_count]

variable {F} in
theorem d_zero_le (h : F.LawSupportedIn (.Icc (-1) 1)) : d F 0 ≤ 1 := by
  refine div_le_one_of_le₀ (Real.le_sqrt_of_sq_le ?_) (by positivity)
  rw [d2_zero, norm_sq]
  simpa using integral_mono_ae F.integrable_sq (integrable_const (1 : ℝ)) (Filter.Eventually.mono h fun x h => (sq_le_one_iff_abs_le_one x).2 (abs_le.2 h))

theorem mix_sub_le : mix F f - mix G f ≤ 2 * rootMeanSquare₂ f * d F G := by
  have a := (abs_le.1 (abs_pair_sub_le F G (ofFun f))).1
  have b := (abs_le.1 (abs_pair_sub_le F G (ofFun (-f)))).1
  simp only [norm_ofFun, Pi.neg_apply, neg_sq] at a b
  rw [mix, mix, ← sub_div, rootMeanSquare₂, Fintype.expect_eq_sum_div_card, Real.sqrt_div (by positivity), d, mul_assoc, div_mul_div_comm,
    Real.mul_self_sqrt (by positivity), ← mul_div_assoc]
  gcongr; linarith

variable {F} in
theorem mix_le (h : F.LawSupportedIn (.Icc (-1) 1)) : mix F f ≤ 2 * rootMeanSquare₂ f := by
  have : mix F f ≤ 2 * rootMeanSquare₂ f * d F 0 := by simpa [mix] using mix_sub_le F 0 f
  exact this.trans (mul_le_of_le_one_right (by unfold rootMeanSquare₂; positivity) (d_zero_le h))

def mixSet (S : Set α) : ℝ := (F.mean - F.meanOn (summands S) - F.meanOn (summands Sᶜ)) / Fintype.card α

@[simp] theorem mixSet_empty : mixSet F ∅ = 0 := by simp [mixSet]
@[simp] theorem mixSet_univ : mixSet F .univ = 0 := by simp [mixSet]

theorem meanOn_supermodular (S T : Set α) :
    F.meanOn (summands S) + F.meanOn (summands T) ≤ F.meanOn (summands (S ∪ T)) + F.meanOn (summands (S ∩ T)) := by
  refine ((F.integrates_meanOn _).add (F.integrates_meanOn _)).le ((F.integrates_meanOn _).add (F.integrates_meanOn _)) fun t => ?_
  have a := rk_sup_add_inf (F t ⊓ summands S) (F t ⊓ summands T)
  have b : F t ⊓ summands S ⊔ F t ⊓ summands T ≤ F t ⊓ summands (S ∪ T) := by apply _root_.sup_le <;> gcongr <;> simp
  have c := congrArg (Nat.cast (R := ℝ)) (Set.ncard_union_add_ncard_inter S T)
  rw [← inf_inf_distrib_left, ← summands_inter] at a
  push_cast at c; simp only [rk_summands]; split_ifs <;> linarith [rk_mono b]

theorem mixSet_submodular (S T : Set α) : mixSet F (S ∪ T) + mixSet F (S ∩ T) ≤ mixSet F S + mixSet F T := by
  simp only [mixSet, ← add_div, Set.compl_union, Set.compl_inter]
  gcongr ?_ / _; linarith [meanOn_supermodular F S T, meanOn_supermodular F Sᶜ Tᶜ]

theorem integrates_mix : Integrates (fun t => mixSet F {a | t ≤ f a}) (mix F f) := by
  have b := F.integrates_pair (ofFun (-f))
  have h := ((F.integrates_pair (ofFun f)).add ⟨b.1.comp_neg, (integral_neg_eq_self _ _).trans b.2⟩).mul (-(Fintype.card α : ℝ)⁻¹)
  suffices e : _ =ᵐ[volume] fun t => mixSet F {a | t ≤ f a} from ⟨h.1.congr e, by rw [← integral_congr_ae e, h.2, mix]; ring⟩
  filter_upwards [((Set.finite_range f).insert 0).countable.ae_notMem volume] with t n
  have : {a | -t ≤ (-f) a} = {a | t ≤ f a}ᶜ := by ext; simp at n ⊢; grind
  simp only [ofFun_apply, this, mixSet]; grind

theorem mix_submodular : mix F (f ⊔ g) + mix F (f ⊓ g) ≤ mix F f + mix F g :=
  ((integrates_mix F _).add (integrates_mix F _)).le ((integrates_mix F _).add (integrates_mix F _)) fun t => by
    simp only [Pi.sup_apply, Pi.inf_apply, _root_.le_sup_iff, _root_.le_inf_iff]; apply mixSet_submodular

theorem mix_add_const (c : ℝ) : mix F (fun a => f a + c) = mix F f := by
  rw [← (integrates_mix F _).2, ← (integrates_mix F _).2, ← integral_add_right_eq_self _ c]; simp

def lam (r : α → β) : (α → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ (incr (mixSet F) r)

theorem lam_apply : lam F r f = ∑ a, f a * incr (mixSet F) r a := rfl

theorem integrates_lam (i : Injective r) : Integrates (fun t => ∑ a with t ≤ f a, incr (mixSet F) r a) (lam F r f) := by
  refine (Integrates.sum univ fun a => (integrates_mean (.const (f a) : GaussianFoundations.Flag (L.Sub Unit))).mul (incr (mixSet F) r a)).congr (fun t => ?_) ?_
  · simp [Flag.const_apply, apply_ite rk, mul_sub, sum_filter, sum_incr _ i univ]
  · simp [lam_apply, mul_comm]

theorem lam_le (i : Injective r) : lam F r f ≤ mix F f :=
  (integrates_lam F f i).le (integrates_mix F f) fun t => by simpa using sum_incr_le i (mixSet_submodular F) {a | t ≤ f a}

variable {f} in
theorem lam_eq (i : Injective r) (h : ∀ a b, r a ≤ r b → f b ≤ f a) : lam F r f = mix F f :=
  (integrates_lam F f i).unique (integrates_mix F f) fun t => by simpa using sum_incr (mixSet F) i {a | t ≤ f a} (by grind)

theorem exists_order : ∃ r : α → ℝ ×ₗ ℕ, Injective r ∧ ∀ a b, r a ≤ r b → f b ≤ f a := by
  obtain ⟨e, i⟩ := exists_injective_nat α
  exact ⟨fun a => toLex (-f a, e a), fun a b h => i (congrArg (fun p => (ofLex p).2) h), fun a b h => by simp [Prod.Lex.le_iff] at h; grind⟩

theorem mix_indicator (S : Set α) : mix F (S.indicator 1) = mixSet F S := by
  classical
  obtain ⟨r, i, h⟩ := exists_order (S.indicator 1)
  have := sum_incr (mixSet F) i {a | a ∈ S} fun a m b l => by have := h b a l; simp [Set.indicator_apply] at this; grind
  simpa [← lam_eq F i h, lam_apply, Set.indicator_apply, sum_filter] using this

theorem mix_neg : mix F (-f) = mix F f := by rw [mix, mix, neg_neg]; ring

theorem mix_add_le : mix F (f + g) ≤ mix F f + mix F g := by
  obtain ⟨r, i, h⟩ := exists_order (f + g)
  rw [← lam_eq F i h, map_add]; gcongr <;> exact lam_le F _ i

def seminorm : Seminorm ℝ (α → ℝ) := .ofSMulLE (mix F) (by simpa [← Pi.zero_def] using mix_indicator F ∅) (mix_add_le F) fun c f => by
  obtain ⟨r, i, h⟩ := exists_order (c • f)
  have := lam_le F (-f) i
  rw [mix_neg, map_neg] at this
  rw [← lam_eq F i h, map_smul]; refine (le_abs_self _).trans ?_
  rw [smul_eq_mul, abs_mul, Real.norm_eq_abs]; gcongr; exact abs_le'.2 ⟨lam_le F f i, this⟩

theorem coe_seminorm : ⇑(seminorm F) = mix F := rfl
theorem mix_nonneg : 0 ≤ mix F f := apply_nonneg (seminorm F) f
theorem mix_smul (c : ℝ) : mix F (c • f) = |c| * mix F f := map_smul_eq_mul (seminorm F) c f

theorem sum_abs_incr_le (i : Injective r) : ∑ a, |incr (F.meanOn ∘ summands) r a - incr (G.meanOn ∘ summands) r a| ≤ dist F G := by
  have mono {H} (l : F ⊓ G ≤ H) (a) : incr ((F ⊓ G).meanOn ∘ summands) r a ≤ incr (H.meanOn ∘ summands) r a :=
    ((integrates_meanOn _ _).sub (integrates_meanOn _ _)).le ((integrates_meanOn _ _).sub (integrates_meanOn _ _)) fun t => by
      linarith [rectangle (l t) (summands_mono (S := {b | r b < r a}) (T := {b | r b ≤ r a}) fun _ h => le_of_lt (α := β) h)]
  have sum (H : GaussianFoundations.Flag (L.Sub α)) : H.mean = ∑ a, incr (H.meanOn ∘ summands) r a := by simp [sum_incr _ i univ]
  rw [dist_eq_inf, sum, sum, sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  gcongr with a; rw [abs_le]; constructor <;> linarith [mono inf_le_left a, mono inf_le_right a]

variable {f} in
theorem lam_sub_le (i : Injective r) {b : ℝ} (p : 0 ≤ b) (h : ∀ a, |f a| ≤ b) : |lam F r f - lam G r f| ≤ 2 * b * (dist F G / Fintype.card α) := by
  have := add_le_add (sum_abs_incr_le F G i) (sum_abs_incr_le F G (OrderDual.toDual.injective.comp i))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ b / Fintype.card α)).trans_eq (by ring))
  rw [lam_apply, lam_apply, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => le_trans ?_ (mul_le_mul (a := |f a / Fintype.card α|) ?_ (abs_sub ..) (by positivity) (by positivity)))
  · rw [← abs_mul, ← abs_neg]; apply le_of_eq; congr 1
    simp only [incr, mixSet, Function.comp_apply, OrderDual.toDual_le_toDual, OrderDual.toDual_lt_toDual, Set.compl_def, Set.mem_ofPred_eq, not_le, not_lt]; ring
  · rw [abs_div, Nat.abs_cast]; gcongr; exact h a

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing
