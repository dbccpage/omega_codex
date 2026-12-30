import Gln.GaussianModel.RankTwo.Multipliers.Jets.Schwarz
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Sections
import Gln.GaussianModel.RankTwo.Multipliers.Jets.TrivialTwist

noncomputable section
namespace RankTwoForms.Jets
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Hulls

section
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {H N A R D : Ω.Sub Unit} {Λ : ℝ}

theorem excess_le_sub_rawHull (m : IsMinimiser k Λ N A R) (d : k D) (l : D ≤ N) : exc D R ≤ 2 * Λ * exc D A - rawHull k (2 * Λ) D A := by
  have z := m.nonneg
  linarith [m.exc_le_mul_exc_sup d l, m.unnormalisedHull_quot d l (show Λ ≤ 2 * Λ by linarith), mul_exc_sub_unnormalisedHull_anti d (show 0 ≤ 2 * Λ by linarith) (le_sup_left (a := A) (b := R))]

variable [Complete Ω]

def fibre (k : SubField Ω) (Λ : ℝ) (Z : SubsystemClass Ω) : ℝ := exc Z.source (Z.part ⊔ minimiser k Λ Z.source Z.kernel)

theorem fibre_subsystemClassMk (n : k N) (l : 0 ≤ Λ) : fibre k Λ (subsystemClassMk H N A) = exc N (H ⊔ minimiser k Λ N A) := by
  obtain ⟨g, a, b, c⟩ := SubsystemClass.exists_perm H N A
  rw [fibre, a, b, c, ← perm_minimiser n l, ← (perm g).map_sup, (perm g).excess_hom_eq]

end

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {F X P Z : ℕ → Sys (Fun K.k)} {ε δ Λ c : ℝ}

theorem eventually_vol_le (z : (K.scaled u).Rational Z) : ∀ᶠ x : ℝ in atTop, ∀ (T : (K.scaled u).Frame) F a, (K.scaled u).Box F a → (∀ i, a i ≤ 1 + x) →
    (K.scaled u).vol ((K.scaled u).cls (T.sys * (F * Z))) ≤ 4 * x ^ 2 := by
  filter_upwards [eventually_all.2 fun i => eventually_ge_atTop (2 + (K.scaled u).deg Z i)] with x d T F a f l
  have r := f.even.rational.mul z
  have t := T.isPad.box.even
  refine (Varieties.Nef.cls _).vol_le.trans ((Finset.prod_le_prod₀ (g := fun _ => 2 * x) (fun i _ => ?_) fun i _ => ?_).trans_eq (by simp; ring)) <;>
    rw [degree_cls (t.rational.mul r)]
  · exact Varieties.deg_nonneg _ i
  · rw [deg_mul t.rational r, deg_mul f.even.rational z, t.deg_eq, f.even.deg_eq, Pi.one_apply]
    linarith [d i, l i]

variable (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop)
include h t

set_option maxHeartbeats 400000 in
theorem fibre_le (T : (K.scaled u).Frame) (f : (K.scaled u).Line F) (x : (K.scaled u).Line X) (p : (K.scaled u).Over P)
    (b : ∀ᶠ n in hyperfilter ℕ, (P n).size ≤ c * (P n).rank) (counts : T.Counts (O.power B.members u * (F * X))) (z : 0 < Λ)
    (l : (K.scaled u).vol ((K.scaled u).cls (T.sys * (O.power B.members u * (F * X)))) < Λ) (d : 0 < δ) (s : Sections (K.scaled u) δ (2 * Λ) F P) :
    ∀ᶠ n in hyperfilter ℕ, letI Z := O.moving B (u n) * full (T.sys n) * full (F n) * full (X n * P n)
      fibre K.S.V.const (Λ * T.κ n) Z ≤ (O.weight B + ((5 * c + 1) * O.weight B + 1) * δ) * T.κ n * Z.whole.rank := by
  filter_upwards [h.mass t T (f.mul x) counts l d, h.schwarz_piece t T ((f.mul x).rational.mul (rational_source p)) d, s _ _ _ T.isPad, f.over, x.over, p, b]
    with n mass schwarz ⟨S, sub, high, gen⟩ f x p b
  replace mass := PLift.up mass; replace schwarz := PLift.up schwarz; replace gen := PLift.up gen
  have κ := T.isPad.unit_pos n
  have price := (mul_pos z κ).le
  obtain ⟨H, N₁, A₁, S₁, c₁, -, h₁, n₁, a₁, e₁⟩ := (O.moving B (u n) * full (T.sys n)).exists_off Set.countable_empty
  obtain ⟨N₂, A₂, S₂, c₂, d₂, n₂, a₂, e₂⟩ := (F n).exists_off c₁
  obtain ⟨N₃, A₃, S₃, c₃, d₃, n₃, a₃, e₃⟩ := (X n).exists_off (c₁.union c₂)
  obtain ⟨W, Y, S₄, -, d₄, n₄, a₄, e₄⟩ := (P n).exists_off ((c₁.union c₂).union c₃)
  obtain ⟨m, v, p₁⟩ := O.moving_of_eq B _ (T.over n) e₁
  obtain ⟨k₂, f₂, p₂⟩ := Sys.over_sys.1 (e₂ ▸ f)
  obtain ⟨k₃, f₃, p₃⟩ := Sys.over_sys.1 (e₃ ▸ x)
  obtain ⟨k₄, f₄, p₄⟩ := Sys.over_sys.1 (e₄ ▸ p)
  rw [← e₂, ← e₄, sys_mul n₂ a₂ (by sites) (by sites)] at sub
  obtain ⟨C, kc, le, off, rfl⟩ := Petridis.exists_sub_off sub (c₁.union c₃) (by sites) (by sites)
  have e : F n * X n = sys (N₂ ⊓ N₃) (A₂ ⊔ A₃) := by rw [← e₂, ← e₃, sys_mul n₂ a₂] <;> sites
  have eq : O.moving B (u n) * full (T.sys n * (F n * X n)) = subsystemClassMk (H ⊓ (N₂ ⊓ N₃)) (N₁ ⊓ (N₂ ⊓ N₃)) (A₁ ⊔ (A₂ ⊔ A₃)) := by
    rw [full_mul, ← mul_assoc, ← e₁, e, full_sys, subsystemClassMk_mul h₁ n₁ a₁] <;> sites
  have kn := K.S.V.const.inf m.source (K.S.V.const.inf k₂ k₃)
  have kd := K.S.V.const.inf m.source (K.S.V.const.inf kc k₃)
  have R := isMinimiser kn price (A₁ ⊔ (A₂ ⊔ A₃))
  have R' := isMinimiser (K.S.V.const.inf kn k₄) price (A₁ ⊔ (A₂ ⊔ A₃) ⊔ Y)
  have r : On (S₁ ∪ S₂ ∪ S₃) (minimiser K.S.V.const (Λ * T.κ n) (N₁ ⊓ (N₂ ⊓ N₃)) (A₁ ⊔ (A₂ ⊔ A₃))) := on_minimiser price (by sites) (by sites)
  have rel := minimiser_mono R'.source R'.source price le_rfl le_rfl (le_sup_left (a := A₁ ⊔ (A₂ ⊔ A₃)) (b := Y))
  rw [minimiser_inf (S := S₁ ∪ S₂ ∪ S₃) K.S.V.rich kn k₄ (mul_pos z κ) (by sites) (by sites) (by sites)] at rel
  conv_lhs => rw [show O.moving B (u n) * full (T.sys n) * full (F n) * full (X n * P n) = O.moving B (u n) * full (T.sys n * (F n * X n)) * full (P n) by
    simp only [full_mul, mul_assoc], eq, ← e₄, full_sys, subsystemClassMk_mul (S := S₁ ∪ S₂ ∪ S₃) (by sites) (by sites) (by sites) (by sites) (by sites) (by sites),
    fibre_subsystemClassMk R'.source price]
  generalize minimiser K.S.V.const (Λ * T.κ n) (N₁ ⊓ (N₂ ⊓ N₃)) _ = J at R r rel
  generalize minimiser K.S.V.const (Λ * T.κ n) (_ ⊓ W) _ = J' at R' rel ⊢
  obtain ⟨-, leak, mass⟩ := mass.down _ _ _ _ eq.symm R
  have mov : K.Moving (H ⊓ (N₂ ⊓ N₃) ⊔ J) _ _ := have m := (O.moving_of_eq B _ ((T.over n).mul (f.mul x)) eq.symm).1
    m.sup (.of_const R.mem kn m.kernel R.le)
  have incl : (H ⊓ (N₂ ⊓ N₃) ⊔ J) ⊓ W ≤ H ⊓ (N₂ ⊓ N₃) ⊓ W ⊔ J' := by rw [Indep.sup_inf (by sites) (by sites)]; gcongr
  have on : On (S₁ ∪ S₂ ∪ S₃) (H ⊓ (N₂ ⊓ N₃) ⊔ J) := by sites
  generalize H ⊓ (N₂ ⊓ N₃) ⊔ J = V at leak mass mov incl on
  have le₃ : C ⊓ N₃ ≤ N₂ ⊓ N₃ ⊓ W := (inf_le_inf_right _ le).trans (inf_right_comm ..).le
  have le₁ : N₁ ⊓ (C ⊓ N₃) ≤ N₁ ⊓ (N₂ ⊓ N₃) ⊓ W := (inf_le_inf_left _ le₃).trans (inf_assoc ..).ge
  replace schwarz := schwarz.down S₁ N₁ A₁ (N₂ ⊓ N₃ ⊓ W) (A₂ ⊔ A₃ ⊔ ⊥) (C ⊓ N₃) ⊥ (V ⊓ W) (v.trans (mul_comm ..)) (by
    rw [Pi.mul_apply, Pi.mul_apply, e, ← e₄, sys_source_bot, sys_mul (S := S₂ ∪ S₃)] <;> sites) n₁ a₁ (by sites) (by sites) (by sites) (by sites)
    (K.S.V.const.inf kc k₃) (Class.bot _) (K.S.V.field.inf mov.part (K.S.V.le k₄)) le₃ ((inf_le_inf_right _ mov.le).trans (inf_assoc ..).le)
  rw [← inf_assoc N₁ _ W, ← sup_assoc A₁ _ ⊥, O.centreImageRankLeak_mul B _ mov k₄ (Class.bot _) on (by sites) (by sites) (by sites) (by sites)] at schwarz
  simp only [sup_bot_eq, excess_bot₂] at schwarz
  rw [inf_comm (A₂ ⊔ A₃), excess_inf_right_of_le₂ le₃, excess_inf_eq_mul_rk₂ (S := S₂ ∪ S₃) (M := W) (by sites) (by sites) (by sites),
    excess_inf_sup_of_on_compl₂ (S := S₃ᶜ) (N := C) (by sites) (by sites) (by sites) (by sites)] at schwarz
  replace gen := gen.down S₂ N₂ A₂ W Y C e₂ e₄ rfl le n₂ a₂ (by sites)
  rw [exc_sup_eq_sub_of_le le, excess_inf_eq_mul_rk₂ n₂ a₂ (by sites)] at gen
  have near := (excess_mono₃ le_rfl (le_sup_right (a := H ⊓ (N₂ ⊓ N₃) ⊓ W))).trans (excess_le_sub_rawHull R' kd le₁)
  have o := Sys.source_mem_mul (k := K.S.V.const) (T.over n).source ((Sys.source_mem_sys (A := A₂ ⊔ Y)).2 kc)
  have raw := Sys.unnormalizedHull_le_mul K.S.V.rich o (((O.fixed_prod B.members).isOver.pow (u n)).mul x).source (Λ := 2 * Λ * T.κ n) (by positivity)
  rw [← Sys.rank_mul_hull o (by positivity)] at raw
  rw [← Sys.rank_sys _ (_ ⊔ Y), ← Sys.raw_sys_eq_unnormalisedHull, show sys (N₁ ⊓ (C ⊓ N₃)) (A₁ ⊔ (A₂ ⊔ A₃) ⊔ Y) = T.sys n * sys C (A₂ ⊔ Y) * (O.prod B.members ^ u n * X n) by
    rw [mul_mul_mul_comm, mul_comm (T.sys n), ← v, ← e₃, sys_mul (S := S₃ᶜ), sys_mul n₁ a₁, sup_assoc A₁, sup_right_comm A₂] <;> sites, ← mul_assoc 2] at near
  have sum := (excess_triangle₄ (N₁ ⊓ (N₂ ⊓ N₃) ⊓ W) (V ⊓ W ⊔ N₁ ⊓ (C ⊓ N₃)) (H ⊓ (N₂ ⊓ N₃) ⊓ W ⊔ J')).trans (add_le_add le_rfl (excess_sup_le₂ ..))
  rw [exc_sup_eq_sub_of_le le₁, excess_eq_zero₂.2 incl, inf_comm V, excess_inf_right_of_le₂ inf_le_right, excess_inf_eq_mul_rk₂ (by sites) on (by sites), inf_comm W] at sum
  have r₁ := congrArg Sys.rank v
  have r₂ := congrArg Sys.rank e.symm
  rw [excess_inf_sup_of_on_compl₂ n₁ a₁ (by sites) (by sites)] at leak mass
  simp only [← e₂, ← e₃, ← e₄, whole_mul, whole_full, O.whole_moving, Sys.rank_mul, Sys.rank_sys, Sys.size_sys] at r₁ r₂ near raw high gen b ⊢
  rw [show (K.scaled u).const n = K.S.V.const from rfl] at high
  have w := h.weight_pos
  have := (T.over n).pos
  have := ((O.fixed_prod B.members).isOver.pow (u n)).pos
  have := rk_nonneg W
  rw [r₁, r₂] at schwarz leak mass
  linear_combination sum + near + raw + schwarz + rk W * (abs_le.1 mass).2 + 3 * O.weight B * T.κ n * rk W * leak +
    (O.prod B.members ^ u n).rank * (T.sys n).rank * exc N₃ A₃ * (high + O.weight B * T.κ n * (gen + 5 * δ * exc N₂ A₂ * b))

variable (O B u) in
def Level (ε Λ : ℝ) (F X P : ℕ → Sys (Fun K.k)) : Prop := letI V := O.power B.members u
  ∀ T : (K.scaled u).Frame, T.Computes (V * X) → T.Computes (V * (F * X)) → T.Computes (V * (F * (X * P))) →
    ∀ᶠ n in hyperfilter ℕ, letI Z := O.moving B (u n) * full (T.sys n) * full (F n) * full (X n * P n)
      Z.whole.hull K.S.V.const (Λ * T.κ n) / (Λ * T.κ n) ≤ ε ∧ fibre K.S.V.const (Λ * T.κ n) Z ≤ (1 + ε) * O.weight B * T.κ n * Z.whole.rank ∧
        dist ((T.sys n * (V n * X n)).hull K.S.V.const (Λ * T.κ n) / T.κ n) ((K.scaled u).vol ((K.scaled u).cls (T.sys * (V * X)))) ≤ ε

theorem eventually_level {K₀ : Ground} (e : Changes (K₀.scaled u) (K.scaled u)) (x : (K.scaled u).Line X) (p : (K.scaled u).Rational P)
    (b : ∀ᶠ n in hyperfilter ℕ, (P n).size ≤ c * (P n).rank) (z : 0 < ε) : ∀ᶠ y : ℝ in atTop, ∀ F, (K.scaled u).Box F (fun _ => y) →
      ∀ᶠ S : (K₀.scaled u).Pad in (K₀.scaled u).late .univ, Level O B u ε (4 * (1 + ε⁻¹ ^ 2) * y ^ 2) (e.sys S.sys * F) X P := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (mul_pos z h.weight_pos) ((5 * c + 1) * O.weight B + 1)
  have v := O.line_power t B.members
  filter_upwards [eventually_sections (Λ := 2 * (4 * (1 + ε⁻¹ ^ 2))) e p b (by positivity) d, eventually_vol_le (v.mul x).rational,
    eventually_vol_le (v.rational.mul (x.rational.mul p)), eventually_gt_atTop 0] with y s v₁ v₂ pos F f
  filter_upwards [s F f, eventually_width_le_of_mem .univ one_pos] with S s w T c₀ c₁ c₂
  replace f := (e.box S.box).mul f
  have v₀ := v₁ T 1 0 .one fun _ => by dsimp; linarith
  specialize v₁ T _ _ f fun i => by simpa using w i
  specialize v₂ T _ _ f fun i => by simpa using w i
  generalize e.sys S.sys * F = G at *
  rw [one_mul] at v₀
  rw [mul_left_comm G] at v₁ v₂
  rw [mul_assoc] at s
  have l₁ : 4 * y ^ 2 < 4 * (1 + ε⁻¹ ^ 2) * y ^ 2 := by linarith [show 0 < ε⁻¹ ^ 2 * y ^ 2 by positivity]
  have l₂ : 4 * y ^ 2 < ε ^ 2 * (4 * (1 + ε⁻¹ ^ 2) * y ^ 2) := by field_simp; nlinarith
  generalize 4 * (1 + ε⁻¹ ^ 2) * y ^ 2 = Λ at *
  have l : 0 < Λ := l₁.trans' (by positivity)
  have r := T.line.rational.mul (v.rational.mul (f.even.rational.mul (x.rational.mul p)))
  have t₀ := tendsto_hullIn (T.line.mul (v.mul x)).over T.isPad.unit_pos l.le
  rw [(c₀.counts (v.mul x)).hull l.le, min_eq_left (v₀.trans l₁.le)] at t₀
  have few := hull_pow_le r l.le
  rw [← c₂ _ l.le, volume_eq_vol (.cls _)] at few
  filter_upwards [t₀.eventually (Metric.closedBall_mem_nhds _ z), (tendsto_hullIn r.over T.isPad.unit_pos l.le).eventually_le_const (u := ε * Λ)
    (lt_of_pow_lt_pow_left₀ 2 (by positivity) (few.trans_lt (by norm_num; nlinarith))),
    fibre_le h t T f.line x p.over b (c₁.counts (v.mul (f.line.mul x))) l (v₁.trans_lt l₁) d s] with n a few fib
  have := T.isPad.unit_pos n
  refine ⟨?_, fib.trans (by gcongr; exacts [Sys.rank_nonneg _, by linarith]), a⟩
  rw [div_mul_eq_div_div_swap, div_le_iff₀ l]
  simpa [mul_assoc, mul_left_comm (T.sys n)] using! few

end RankTwoForms.Jets
