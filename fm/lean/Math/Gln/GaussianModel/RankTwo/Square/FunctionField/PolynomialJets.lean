import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic
import Gln.GaussianModel.RankTwo.Square.Kernels.Energy
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace RankTwoForms.Square.Factor
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Lin.Sub Filter Topology Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ}
  {P : SubField L} {U V X : L.Sub ι} {φ : Posn → ℝ} {m : ℝ} {t : Posn} {H : ℝ} {S : Set Site} (F : Q.Factor)

theorem exists_cancel [HasCopies L] (p : 0 < m) (l : m ≤ F.width) (s : S.Countable) :
    ∃ c : Cancel F.sites ⊥ (F.T m), c.In Neutral ∧ Disjoint c.new S :=
  (Integers.rich le_rfl).exists_cancel (exchangeable_of_constants_le le_rfl _) (F.neutral_T m)
    (bot_lt_iff_ne_bot.2 fun e => p.ne (by simpa [e, rk_bot] using F.rk_T p.le l)) F.countable (Class.bot _) (F.on_T m) s

variable (c : Cancel F.sites ⊥ (F.T m))

def values (φ : Posn → ℝ) (U : L.Sub ι) (t : Posn) : L.Sub ι := c.down (U ⊔ (F.K (shift t φ)).pow ι)

theorem values_strip (ℓ h) : F.values c (strip 0 ℓ h) U t = c.down (U ⊔ (F.K (strip t ℓ h)).pow ι) := by simp [values]

@[gcongr] theorem values_mono (l : U ≤ V) : F.values c φ U t ≤ F.values c φ V t := c.down_mono (sup_le_sup_right l _)

theorem on_values (o : On S U) (s : F.sites ⊆ S) (n : c.new ⊆ S) : On S (F.values c φ U t) :=
  c.on_down_of_subset (Class.sup _ o (Class.pow _ (On.mono (F.on_K _) s))) s n

theorem continuous_values (p : Profile φ) : Continuous (F.values c φ U) := by
  have := F.continuous_K_shift p
  unfold values; fun_prop

variable {c}

theorem _root_.RankTwoForms.Square.IsFn.down {A : Posn → L.Sub ι} {E' E} {c : Cancel S E' E} (a : Q.IsFn P A) (n : c.In P.toClass) (e : P E')
    (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => c.down (A t) :=
  (IsFn.const n.along).relPreimage (a.sup (.const (Class.pow _ e))).left

theorem values_mem (n : c.In Neutral) (u : P U) (l : Θ.field ≤ P := by field_le) : P (F.values c φ U t) :=
  (n.mono fun _ _ _ h => l (Θ.neutral_mem h)).down (Class.bot _) (by is_fn)

theorem isFn_values (n : c.In Neutral) (p : Profile φ) (u : P U) (l : Θ.field ≤ P := by field_le) : Q.IsFn P (F.values c φ U) :=
  .down (by is_fn) (n.mono fun _ _ _ h => l (Θ.neutral_mem h)) (Class.bot _)

theorem isFn₂_values (n : c.In Neutral) (p : Profile φ) (u : Θ.field U) : Q.IsFn₂ (F.values c φ U) :=
  ⟨F.isFn_values n p u, fun _ => F.values_mem n u⟩

theorem bdl_values_of_tame (n : c.In Neutral) (f : Q.Tame φ) (u : Bdl U) : Bdl (F.values c φ U t) :=
  c.down_mem_class n (Class.bot _) (Class.sup _ u (Class.pow _ (F.bundle_K (f.shift t))))

private theorem off (u : On c.newᶜ U) (φ) : On c.newᶜ (U ⊔ (F.K φ).pow ι) := Class.sup _ u (Class.pow _ (c.off_new (F.on_K φ)))

variable (p : Profile φ) (e : mass φ = m) (l : m ≤ F.width)
include p e l

theorem exc_values_eq_jets_shift (u : On c.newᶜ U) (v : On c.newᶜ V) : exc (F.values c φ U t) (F.values c φ V t) = F.jets (shift t φ) U V := by
  have k : (U ⊔ (F.K (shift t φ)).pow ι) ⊓ (F.T m).pow ι ⊔ (F.K (shift t φ)).pow ι = U ⊔ (F.K (shift t φ)).pow ι := by
    rw [inf_sup_assoc_of_le _ le_sup_right, ← pow_sup, F.T_sup_K (p.shift t) (by simp [e])]; simp
  rw [values, values, c.excess_down (off F u _) (off F v _), ← F.sup_K_jets]
  conv_rhs => rw [← k, sup_K_jets, jets, mass_shift, e]; rhs; rw [← F.rk_T (e ▸ p.mass_nonneg) l]
  simp [mul_div_mul_left, rk_bot]

omit l in
theorem values_off (l : m ≤ F.width) (x : On (F.sites ∪ c.new)ᶜ X) : F.values c φ X t = X := by
  have o : On F.sitesᶜ X := On.mono x (by simp)
  have k : (X ⊔ (F.K (shift t φ)).pow ι) ⊓ (F.T m).pow ι = X ⊓ (F.T m).pow ι := by
    have s := inf_pow_sup (F.indep_T o m) (F.indep_K o (shift t φ))
    rw [F.T_sup_K (p.shift t) (by simp [e]), pow_top, inf_top_eq] at s
    conv_lhs => rw [s, sup_assoc, sup_of_le_right (a := X ⊓ _) inf_le_right, sup_inf_assoc_of_le _ inf_le_right, ← pow_inf,
      F.K_inf_T_eq_bot (p.shift t) (by simp [e]) l]
    simp
  rw [values, ← c.down_inf_source, k, c.down_inf_source, c.down_off x]

theorem excess_values_left_eq_jets (u : On c.newᶜ U) (x : On (F.sites ∪ c.new)ᶜ X) : exc (F.values c φ U t) X = F.jets (shift t φ) U X := by
  rw [← F.exc_values_eq_jets_shift p e l u (On.mono x (by simp)), F.values_off p e l x]

theorem excess_values_right_eq_jets (x : On (F.sites ∪ c.new)ᶜ X) (u : On c.newᶜ U) : exc X (F.values c φ U t) = F.jets (shift t φ) X U := by
  rw [← F.exc_values_eq_jets_shift p e l (On.mono x (by simp)) u, F.values_off p e l x]

theorem rk_values (u : On c.newᶜ U) : rk (F.values c φ U t) = F.jets (shift t φ) U ⊥ := by
  rw [← F.excess_values_left_eq_jets p e l u (Class.bot _), excess_bot₂]

theorem values_sup (u : On c.newᶜ U) (v : On c.newᶜ V) : F.values c φ (U ⊔ V) t = F.values c φ U t ⊔ F.values c φ V t := by
  refine (eq_of_le_of_rk_le (sup_le (F.values_mono c le_sup_left) (F.values_mono c le_sup_right)) ?_).symm
  have := F.exc_values_eq_jets_shift (t := t) p e l u v
  rw [jets_eq_sub, exc, F.rk_values p e l v] at this
  rw [F.rk_values p e l (Class.sup _ u v)]; linarith

theorem ht_values_le' (n : c.In Neutral) (f : Q.Tame φ) (b : Bdl U) (u : On c.newᶜ U) :
    m * ht (F.values c φ U t) ≤ F.width * (ht U - ht (U ⊓ (F.K (shift t φ)).pow ι)) + Nat.card ι * exp t.1 * (F.width * comass φ + Q.E φ) := by
  have k := F.bundle_K (f.shift t)
  have h := (le_div_iff₀' c.pos).1 (c.ht_down_le n (Class.bot _) (Class.sup _ b (Class.pow _ k)) (off F u _))
  have s := ht_sup_add_inf b (Class.pow _ k)
  have w := F.width_pos
  have y : F.width * ht (F.K (shift t φ)) ≤ exp t.1 * (F.width * comass φ + Q.E φ) := by
    grw [F.ht_K_le (f.shift t), comass_shift, f.E_shift]; apply le_of_eq; field_simp
  rw [rk_bot, sub_zero] at h
  rw [ht_pow k] at s
  nth_rw 1 [← F.rk_T (e ▸ p.mass_nonneg) l]
  unfold values
  linear_combination F.width * (h + s) + (Nat.card ι : ℝ) * y

theorem ht_values_le (n : c.In Neutral) (f : Q.Tame φ) (b : Bdl U) (u : On c.newᶜ U) :
    m * ht (F.values c φ U t) ≤ F.width * ht U + Nat.card ι * exp t.1 * (F.width * comass φ + Q.E φ) :=
  (F.ht_values_le' p e l n f b u).trans (by nlinarith [ht_nonneg (Class.inf _ b (Class.pow _ (F.bundle_K (f.shift t)))), F.width_pos])

end RankTwoForms.Square.Factor
