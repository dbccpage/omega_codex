import Gln.GaussianModel.SteinbergForms.Leaf.Weight.LinearForms

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Roots (log)
open Filter Finset Matrix
open scoped NNReal MatrixGroups

theorem nn_div_sub_le {E : Type*} [NormedField E] [IsUltrametricDist E] {a a' d d' : E} {q B : ℝ≥0} (o : d ≠ 0) (l : q < 1) (h : ‖a - a'‖₊ ≤ B * ‖d‖₊)
    (k : ‖d - d'‖₊ ≤ q * ‖d‖₊) (b : q * ‖a / d‖₊ ≤ B) : ‖a / d - a' / d'‖₊ ≤ B := by
  have p := nnnorm_pos.2 o
  have e := nn_eq_of_lt (k.trans_lt (mul_lt_of_lt_one_left p l))
  have := nnnorm_pos.1 (e ▸ p)
  rw [show a / d - a' / d' = (a - a' - a / d * (d - d')) / d' by field_simp; ring, nnnorm_div, e, div_le_iff₀ p]
  exact nn_sub_le h (by grw [nnnorm_mul, k, ← b, mul_left_comm, mul_assoc])

theorem nn_mul_sub_le {E : Type*} [NormedField E] [IsUltrametricDist E] {a a' b b' : E} {q v w : ℝ≥0} (l : q ≤ 1) (x : ‖a‖₊ ≤ v) (y : ‖b‖₊ ≤ w)
    (h : ‖a - a'‖₊ ≤ q * v) (k : ‖b - b'‖₊ ≤ q * w) : ‖a * b - a' * b'‖₊ ≤ q * (v * w) := by
  rw [show a * b - a' * b' = (a - a') * b' + a * (b - b') by ring]; refine nn_add_le ?_ ?_ <;> rw [nnnorm_mul]
  exacts [by grw [h, (nn_le_iff (k.trans (mul_le_of_le_one_left' l))).1 y, mul_assoc], by grw [x, k, mul_left_comm]]

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Y U : Set (Pt n)} {ε : ℝ≥0} {v w : Pt n → ℝ≥0} {f g : Pt n → ℂ_[ℓ]}

variable (n ε) in
structure PeriodApproxReading where
  F : Filter (Pt n)
  R : Subalgebra ℂ_[ℓ] (Pt n → ℂ_[ℓ])
  inv {g : Pt n → ℂ_[ℓ]} : g ∈ R → (∃ c > 0, ∀ᶠ z in F, c ≤ ‖g z‖₊) → g⁻¹ ∈ R
  base (k : ℕ) : (·.base ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) ∈ R
  forms : Set (Fin n → Curve)
  slack : Pt n → ℝ≥0
  slack_mem : ∀ᶠ z in F, slack z ∈ Set.Ico z.base.blur 1
  form (k : Fin 2) : ∃ d : Pt n → ℂ_[ℓ], (∃ C > 0, ∀ᶠ z in F, ‖d z‖₊ ≤ C) ∧ ∀ a ∈ forms, ∀ η > 0, ∃ g ∈ R, ∀ᶠ z in F, ∀ B, η ≤ B → z.base.blur * ‖z.form k a‖₊ ≤ B →
    (∀ j, slack z * ε * (z.side k).leg (a j) ≤ B) → ‖z.form k a - d z * g z‖₊ ≤ B

namespace PeriodApproxReading
variable (S : PeriodApproxReading n ε)

theorem ratio {k a b c η} (ha : a ∈ S.forms) (hb : b ∈ S.forms) (p : 0 < c) (e : 0 < η) (h : ∀ᶠ z in S.F, c ≤ ‖z.form k b‖₊ ∧ ∀ j, ε * (z.side k).leg (b j) ≤ pw 1 * c) :
    ∃ g ∈ S.R, ∀ᶠ z in S.F, ∀ B, η ≤ B → z.base.blur * ‖z.form k a / z.form k b‖₊ ≤ B →
      (∀ j, S.slack z * ε * (z.side k).leg (a j) ≤ B * ‖z.form k b‖₊) → ‖z.form k a / z.form k b - g z‖₊ ≤ B := by
  obtain ⟨d, ⟨C, q, D⟩, H⟩ := S.form k
  obtain ⟨⟨f, x, A⟩, g, y, B⟩ := And.intro (H a ha _ (mul_pos e p)) (H b hb _ (mul_pos (negPower_pos 1) p))
  replace B : ∀ᶠ z in S.F, ‖z.form k b - d z * g z‖₊ ≤ z.base.blur * ‖z.form k b‖₊ ∧ c ≤ ‖d z * g z‖₊ := by
    filter_upwards [B, h, S.slack_mem] with z B h m
    have l := mul_le_mul' z.base.le_blur h.1
    have := B _ l le_rfl fun j => by grw [m.2.le, one_mul, h.2, l]
    exact ⟨this, h.1.trans (nn_eq_of_lt (this.trans_lt (mul_lt_of_lt_one_left (p.trans_le h.1) (m.1.trans_lt m.2)))).ge⟩
  refine ⟨_, mul_mem x (S.inv y ⟨_, div_pos p q, (B.and D).mono fun z h => by grw [div_le_iff₀' q, h.1.2, nnnorm_mul, h.2]⟩), ?_⟩
  filter_upwards [A, B, h, S.slack_mem] with z A B h m M u v w
  rw [Pi.mul_apply, Pi.inv_apply, ← div_eq_mul_inv, ← mul_div_mul_left (f z) _ (left_ne_zero_of_mul (nnnorm_pos.1 (p.trans_le B.2)))]
  have o := p.trans_le h.1
  exact nn_div_sub_le (nnnorm_pos.1 o) (m.1.trans_lt m.2) (A _ (mul_le_mul' u h.1) (by rwa [nnnorm_div, ← mul_div_assoc, div_le_iff₀ o] at v) w) B.1 v

def Has (w : Pt n → ℝ≥0) (f : Pt n → ℂ_[ℓ]) : Prop := ∃ q < 1, ∃ g ∈ S.R, ∀ᶠ z in S.F, ‖f z‖₊ ≤ w z ∧ ‖f z - g z‖₊ ≤ max q (S.slack z) * w z

variable {S}
theorem Has.of_mem (m : f ∈ S.R) : S.Has (‖f ·‖₊) f := ⟨0, one_pos, f, m, by simp⟩
theorem Has.mono : S.Has v f → (∀ᶠ z in S.F, v z ≤ w z) → S.Has w f
  | ⟨q, l, g, m, h⟩, k => ⟨q, l, g, m, (h.and k).mono fun _ h => ⟨h.1.1.trans h.2, by grw [h.1.2, h.2]⟩⟩
theorem Has.mul : S.Has v f → S.Has w g → S.Has (v * w) (f * g)
  | ⟨q, l, a, x, h⟩, ⟨r, p, b, y, k⟩ => ⟨_, max_lt l p, _, mul_mem x y, by
    filter_upwards [h, k, S.slack_mem] with z h k m
    exact ⟨nnnorm_mul_le_of_le h.1 k.1, nn_mul_sub_le (max_lt (max_lt l p) m.2).le h.1 k.1 (by grw [h.2, ← le_max_left q r]) (by grw [k.2, ← le_max_right q r])⟩⟩
end PeriodApproxReading

theorem Bounded.exists_reading_analytic_approx (h : Bounded Y) {i : Fin 2 → Fin n} (l : ∀ k, Above Y (·.factor k (i k))) (ε) : ∃ S : PeriodApproxReading n ε, S.F = 𝓟 Y ∧ S.forms = .univ ∧
    ∀ {w f}, Above Y w → S.Has w f → ∃ q < 1, ∃ g, Analytic Y g ∧ ∀ z ∈ Y, ‖f z - toC (g z)‖₊ ≤ q * w z := by
  obtain ⟨q, o, B⟩ := h.blur_le
  refine ⟨⟨𝓟 Y, (Curve.limits (analytic Y) Y).comap (AlgHom.pi fun z => Pi.evalAlgHom _ _ z.1), fun {f} m ⟨c, p, k⟩ => ?_,
    fun _ => (Curve.family_iff.1 h.family_base).2 _, .univ, fun _ => q, fun z m => ⟨B z m, o⟩, fun k => ?_⟩, rfl, rfl, ?_⟩
  · refine ⟨⟨c⁻¹, inv_pos.2 p, fun z => (nnnorm_inv _).trans_le (inv_anti₀ p (k z.2))⟩, fun ε e => ?_⟩
    obtain ⟨g, ⟨s, a⟩, b⟩ := m.2 (min (pw 1) (ε * c) * c) (by simp [e, p])
    replace b (z) (m : z ∈ Y) : ‖f z - toC (g z)‖₊ ≤ min (pw 1) (ε * c) * ‖f z‖₊ := by rw [← nnnorm_neg, neg_sub]; exact (b ⟨z, m⟩).trans (mul_le_mul_right (k m) _)
    have o : min (pw 1) (ε * c) < 1 := by simp
    refine ⟨_, ⟨s, a.inv p fun z m => (k m).trans (by rw [← nnnorm_toC, nn_eq_of_lt ((b z m).trans_lt (mul_lt_of_lt_one_left (p.trans_le (k m)) o))])⟩, fun z => ?_⟩
    rw [← nnnorm_neg]
    simpa using nn_div_sub_le (a := 1) (a' := 1) (B := ε) (nnnorm_pos.1 (p.trans_le (k z.2))) o (by simp) (b z z.2)
      (by grw [min_le_right, nnnorm_div, ← show c ≤ _ from k z.2]; simp [p.ne'])
  · choose! d e D using fun z (m : z ∈ Y) => z.exists_ratio (h.log_ne m) ((l k).pos m).ne'
    obtain ⟨c, p, l⟩ := l k
    replace e (z m) := (e z m).trans_le (inv_anti₀ p (l z m)) |> And.intro (e z m)
    refine ⟨d, ⟨_, inv_pos.2 p, fun z m => (e z m).2⟩, fun a _ η r => ?_⟩
    obtain ⟨g, ⟨s, A⟩, b⟩ := h.approx_column k (i k) a (mul_pos p r)
    obtain ⟨C, c⟩ := (Leading.of_analytic ⟨s, A⟩).exists_le
    refine ⟨fun z => toC (g z), ⟨⟨C, c.1, fun z => c.2 z z.2⟩, fun _ _ => ⟨g, ⟨s, A⟩, by simp⟩⟩, fun z m B u v _ => ?_⟩
    rw [← sub_add_sub_cancel _ (d z * (z.side k).sharp (a ⬝ᵥ z.column k (i k))), ← mul_sub]; refine nn_add_le ((D z m a).trans v) ?_
    grw [nnnorm_mul, b z m, mul_max, mul_max]; refine max_le (by grw [(e z m).2, z.base.blur_le_one]; simpa [p.ne']) (le_trans (le_of_eq ?_) v)
    have := p.trans_le (l z m)
    rw [(e z m).1, z.leg_column (h.log_ne m)]; field_simp
  rintro w f ⟨c, p, l⟩ ⟨r, u, g, m, k⟩
  obtain ⟨a, A, b⟩ := m.2 _ (mul_pos (negPower_pos 1) p)
  refine ⟨max (max r q) (pw 1), by simp [u, o], a, A, fun z m => ?_⟩
  rw [← sub_sub_sub_cancel_right _ _ (g z)]
  exact nn_sub_le ((k m).2.trans (mul_le_mul_left le_sup_left _)) ((b ⟨z, m⟩).trans (mul_le_mul' le_sup_right (l z m)))

variable (U ε) in
def readingsFilter : Filter (PeriodApproxReading n ε) := 𝓟 {S | U ∈ S.F} ⊓ ⨅ a, 𝓟 {S | a ∈ S.forms}
theorem eventually_readings_mem_filter : ∀ᶠ S in readingsFilter U ε, U ∈ S.F := mem_inf_of_left (mem_principal_self _)
theorem eventually_readings_mem_forms (a) : ∀ᶠ S in readingsFilter U ε, a ∈ S.forms := mem_inf_of_right (mem_iInf_of_mem a (mem_principal_self _))
theorem PeriodApproxReading.pure_le {S : PeriodApproxReading n ε} (h : S.forms = .univ) (k : U ∈ S.F) : pure S ≤ readingsFilter U ε := by simp [readingsFilter, h, k]

variable (U ε w) in
structure GoodWeight : Prop where
  gens : Gens (fun f => ∀ᶠ S in readingsFilter U ε, S.Has w f) U w
  bdd : ∃ C, ∀ z ∈ U, w z ≤ C
  inv (γ : SL(n, ℚ_[ℓ])) : ∀ z ∈ U, w (γ • z) = w z

namespace GoodWeight
theorem const (c : ℂ_[ℓ]) : GoodWeight U ε fun _ => ‖c‖₊ := ⟨.single (f := fun _ => c) (.of_forall fun S => .of_mem (S.R.algebraMap_mem c)), ⟨_, fun _ _ => le_rfl⟩, fun _ _ _ => rfl⟩
protected theorem pw (q : ℚ) : GoodWeight U ε fun _ => pw q := by simpa using const (U := U) (ε := ε) (toC (scalar q))
theorem one : GoodWeight U ε 1 := by simpa using! const (U := U) (ε := ε) 1
theorem mul : GoodWeight U ε v → GoodWeight U ε w → GoodWeight U ε (v * w)
  | ⟨a, ⟨_, b⟩, h⟩, ⟨c, ⟨_, d⟩, k⟩ => ⟨a.mul' (fun _ _ h k => k.mp (h.mono fun _ => .mul)) c, ⟨_, fun z m => mul_le_mul' (b z m) (d z m)⟩, fun γ z m => by simp [h γ z m, k γ z m]⟩
theorem sup : GoodWeight U ε v → GoodWeight U ε w → GoodWeight U ε (v ⊔ w)
  | ⟨a, ⟨_, b⟩, h⟩, ⟨c, ⟨_, d⟩, k⟩ => ⟨.sup (a.mono fun _ h _ => h.mono fun _ h => h.mono (by simp)) (c.mono fun _ h _ => h.mono fun _ h => h.mono (by simp)),
    ⟨_, fun z m => max_le_max (b z m) (d z m)⟩, fun γ z m => by simp [h γ z m, k γ z m]⟩
theorem pow (h : GoodWeight U ε v) (k : ℕ) : GoodWeight U ε (v ^ k) := k.rec (pow_zero v ▸ one) fun k i => pow_succ v k ▸ i.mul h
theorem prod {ι} {s : Finset ι} {w : ι → Pt n → ℝ≥0} (h : ∀ i ∈ s, GoodWeight U ε (w i)) : GoodWeight U ε (∏ i ∈ s, w i) := prod_induction _ _ (fun _ _ => mul) one h
theorem finsetSup {ι} {s : Finset ι} {w : ι → Pt n → ℝ≥0} (h : ∀ i ∈ s, GoodWeight U ε (w i)) : GoodWeight U ε fun z => s.sup (w · z) := by
  simp only [← Finset.sup_apply]; exact sup_induction (p := GoodWeight U ε) (by simpa using! const (U := U) (ε := ε) 0) (fun _ h _ => h.sup) h
theorem congr (h : GoodWeight U ε v) (i : ∀ γ : SL(n, ℚ_[ℓ]), ∀ z ∈ U, γ • z ∈ U) (e : U.EqOn v w) : GoodWeight U ε w :=
  ⟨(h.1.congr e).mono fun _ h _ => (h.and eventually_readings_mem_filter).mono fun _ h => h.1.mono (mem_of_superset h.2 fun _ m => (e m).le), h.2.imp fun _ h z m => e m ▸ h z m,
    fun γ z m => by rw [← e m, ← e (i γ z m), h.3 γ z m]⟩

theorem nearly (h : GoodWeight U ε w) (u : Special U) (p : Above U w) :
    Gens (fun f => (∀ᶠ S in readingsFilter U ε, S.Has w f) ∧ ∀ Y ⊆ U, Bounded Y → Nearly Y w f) U w := h.1.mono fun f H _ => ⟨H, fun Y l b => by
  obtain ⟨t, c, k⟩ := u.exists_patches (P := fun V => ∃ q < 1, ∃ g, Analytic V g ∧ ∀ z ∈ V, ‖f z - toC (g z)‖₊ ≤ q * w z) (fun V l a => by
    filter_upwards [a.patch, eventually_all.2 a.patch_factor] with W ⟨a, m⟩ k
    choose i k using k
    obtain ⟨S, e, o, k⟩ := a.1.exists_reading_analytic_approx k ε
    exact k (p.subset (m.trans l)) (S.pure_le o (e ▸ m.trans l) H)) b l
  choose! y q o k using k
  exact ⟨t.sup q, (Finset.sup_lt_iff one_pos).2 o, t, c, fun V m => ⟨y V m, (k V m).imp fun g h => ⟨h.1, fun z x => by grw [h.2 z x.2, ← le_sup m]⟩⟩⟩⟩

theorem exists_vertical (h : GoodWeight U ε w) (p : Above U w) (b : Bounded Y) (l : Y ⊆ U) : ∃ v, Vertical v ∧ Y.EqOn v w := by
  obtain ⟨⟨t, H, E⟩, ⟨C, B⟩, -⟩ := h
  obtain ⟨c, q, L⟩ := p.subset l
  obtain ⟨j, J⟩ := exists_nat_negPower_le q
  replace L (z m) := J.trans (L z m)
  choose d o D using b.le_factor
  choose e D' using fun k => exists_nat_negPower_le (o k)
  have this (i : Fin 2 → Fin n) (f : t) : ∃ v, Vertical v ∧ ∀ z ∈ Y, v z ≤ w z ∧ ((∀ k, d k ≤ z.factor k (i k)) → ‖f.1 z‖₊ = w z → w z ≤ v z) := by
    let V := {z ∈ Y | ∀ k, pw (e k + 1) ≤ z.factor k (i k)}
    obtain ⟨S, F, O, k⟩ := (b.subset (V := V) fun _ => And.left).exists_reading_analytic_approx (i := i) (fun k => ⟨_, negPower_pos _, fun _ m => m.2 k⟩) ε
    obtain ⟨q, u, g, ⟨s, A⟩, k⟩ := k (p.subset fun _ m => l m.1) (S.pure_le O (F ▸ fun _ m => l m.1) (H f f.2))
    obtain ⟨a, x, r, y, A⟩ := A _ (mul_pos (negPower_pos 1) (negPower_pos j))
    have N (z) (m : z ∈ V) : ‖f.1 z - toC (a z / r z)‖₊ < w z := by
      rw [← sub_add_sub_cancel _ (toC (g z)), ← map_sub]
      exact nn_add_lt ((k z m).trans_lt (mul_lt_of_lt_one_left (p.pos (l m.1)) u))
        (((nnnorm_toC _).trans_le (A z m).2).trans_lt ((mul_lt_of_lt_one_left (negPower_pos _) (by simp)).trans_le (L z m.1)))
    have P {a} (x : a ∈ s.polys n) := Vertical.of_leading fun Y _ => .of_analytic (Y := Y) ⟨s, .of_polys x⟩
    have v := (P x j).div (P y 0)
    have χ := Vertical.prod (s := univ) fun k _ => Vertical.one.inf ((vertical_factor k (i k) (e k + 1)).div (.pw (e k)))
    obtain ⟨C, c, B⟩ := v.exists_le b
    obtain ⟨M, m⟩ := exists_nat_negPower_le (div_pos (negPower_pos j) c)
    refine ⟨_, v.mul (χ.pow M), fun z y => ?_⟩
    specialize B z y
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Finset.prod_apply, Pi.inf_apply, Pi.one_apply, nnnorm_toC] at B ⊢; push_cast [negPower_zero] at B ⊢
    constructor
    · by_cases! I : ∀ k, pw (e k + 1) ≤ z.factor k (i k)
      · refine mul_le_of_le_of_le_one ?_ (pow_le_one' (prod_le_one fun _ _ => inf_le_left) _)
        rw [max_eq_right (A z ⟨y, I⟩).1, ← max_div_div_right zero_le]
        exact max_le ((div_le_self zero_le (A z ⟨y, I⟩).1).trans (L z y)) (by simpa using (nn_le_iff (N z ⟨y, I⟩).le).1 (E z (l y) ▸ le_sup_of_le f.2 le_rfl))
      obtain ⟨k, I⟩ := I
      grw [B, prod_le_prod_of_subset_of_le_one (subset_univ {k}) fun _ _ _ => inf_le_left, prod_singleton, min_le_right, max_eq_left I.le, pw_add,
        mul_div_cancel_left₀ _ (pw_ne_zero _), negPower_pow, one_mul, m, mul_div_cancel₀ _ c.ne', L z y]
    intro I u
    replace I (k) := (D' k).trans (I k)
    have m : z ∈ V := ⟨y, fun k => le_trans (by simp) (I k)⟩
    grw [prod_eq_one fun k _ => min_eq_left ((one_le_div₀ (negPower_pos _)).2 (le_sup_of_le_right (I k))), max_eq_right (A z m).1, ← le_max_right, ← u,
      ← nn_eq_of_lt (u ▸ N z m)]; simp
  choose v V k using this
  refine ⟨(univ : Finset (Option (_ × t))).sup' univ_nonempty (·.elim (fun _ => pw (j : ℚ)) fun p => v p.1 p.2), .sup' _ (by rintro (_ | _) _; exacts [.pw _, V _ _]), fun z y => ?_⟩
  obtain ⟨f, m, u⟩ := (Finset.le_sup_iff (p.pos (l y))).1 (E z (l y)).le
  choose i I using fun k => D k z y
  rw [Finset.sup'_apply]
  exact (sup'_le _ _ (by rintro (_ | _) _; exacts [by simpa using L z y, (k _ _ z y).1])).antisymm
    (le_sup'_of_le _ (mem_univ (some (i, ⟨f, m⟩))) ((k _ _ z y).2 I (u.antisymm' (E z (l y) ▸ le_sup_of_le m le_rfl))))
end GoodWeight

end SteinbergForms.Leaf
