import Gln.GaussianModel.Foundations.CurveSquare.Main
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.FramesOfHeight
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.SlopeAdditivity

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Maass RankTwoForms.Slopes Lin.Sub Filter Topology

variable {L : Lin} [World L] {Z : Flow} {C : Rules.Square L Z} {F : Rules.Factor C} {x ε η Λ : ℝ} {α : Z → ℝ} {P : Pad L} {M : L.Sub Unit}
  {k : SubField L}

structure Steady (x ε : ℝ) (P : Pad L) : Prop where
  bdl : Bdl P.A
  ht_le : ht P.A ≤ (x + ε) * P.r
  ge : SlopesGe 0 P.A ⊤ (x - ε)
  h1_le : h1 ⊥ P.A P.κ⁻¹ ≤ ε * P.r
  small : P.κ⁻¹ ≤ ε

namespace Steady
variable (s : Steady x ε P)
include s

theorem pos : 0 < ε := (inv_pos.2 P.κ_pos).trans_le s.small
theorem subquotient_top : IsSubbundlePair P.A ⊤ := ⟨s.bdl, Class.top _, le_top⟩

theorem h1_top : h1 P.A ⊤ (-x) ≤ ε * P.r := GaussianFoundations.h1_le s.subquotient_top fun X b l l' => by
  have := slopesGe_zero.1 s.ge X b l l'
  simp only [rk_top, Nat.card_unique, Nat.cast_one, Pad.r] at this ⊢
  have e := s.pos
  linear_combination this + ε * rk_mono l

theorem isEven (x0 : 0 < x) (e : 0 < η) (l : ε ≤ η / 2) (l₁ : ε ≤ η * η / 2) (l₂ : ε * (7 + 4 * x / η) ≤ η) : IsEven ⊤ P.A x η η := by
  have q := subquotient_bot_of_bdl s.bdl
  have q' := subquotient_step_right q (-η)
  have a := (mul_quot_step_le q (-η) P.κ⁻¹).trans s.h1_le
  have b := ht_step_le_right q (-η)
  have c := (h1_quot_le (subquotient_left_step q (-η)) q' P.κ⁻¹).trans s.h1_le
  have g := slopesGe_step q (-η)
  generalize step ⊥ P.A (-η) = B at *
  have r := P.r_pos; have d := sub_nonneg.2 (rk_mono q'.3)
  have near : rk P.A - rk B ≤ 2 * ε * P.r / η := (le_div_iff₀ e).2 (by linear_combination 2 * a + 2 * (rk P.A - rk B) * (s.small + l))
  refine ⟨B, q'.1, le_top, ?_, g, ?_⟩
  · rw [top_inf_eq, dist_of_le q'.3, excess_top_unit, ← Pad.r]
    exact near.trans ((div_le_iff₀ e).2 (by linear_combination 2 * P.r * l₁))
  have f := h0_sub_h1 B ⊤ (-x)
  have m := h0_mono q' (show -x ≤ P.κ⁻¹ by linarith [inv_pos.2 P.κ_pos])
  have far := (le_div_iff₀ e).1 near
  rw [excess_top_unit, ← Pad.r]
  simp only [Degrees.ht_top, rk_top, Nat.card_unique, Nat.cast_one] at f
  linear_combination f + 2 * (h1_subadd q' s.subquotient_top (-x) + s.h1_top + c + m + h0_sub_h1 B P.A P.κ⁻¹ - h0_sub_h1 B P.A (-x)) + b + s.ht_le +
    2 * x * near + 2 * (rk P.A - rk B) * (s.small + l) + far + P.r * l₂ + (x + η) * d + x * Pad.r.eq_1 P

theorem sub_h0_le_auxTerm_for_cost (n : ∀ S : L.Sub Unit, k S → Neutral S) (m : Bdl M) (i : Indep M P.A) (l : 0 ≤ Λ) :
    x - h0 ⊥ M x - h0 M ⊤ (x - Λ) - 2 * ε ≤ P.cost k Λ M := by
  obtain ⟨S, c, eq⟩ := P.exists_sections k l M
  replace n := n S c
  have b := Bdl.sup s.bdl n.1
  have t := le_ht_twist m s.bdl i b le_sup_left (Λ - x) x x
  have up := (le_h1 (Y' := ⊥ ⊔ S) ⟨by simpa using n.1, b, by simp⟩ n.1 (by simp) le_sup_right P.κ⁻¹).trans
    ((h1_sup_le (subquotient_bot_of_bdl s.bdl) n.1 _).trans s.h1_le)
  have e := excess_sup_le₂ P.A S (M ⊔ P.A)
  have f := h0_sub_h1 ⊥ M x
  rw [excess_eq_zero₂.2 (le_sup_right : P.A ≤ M ⊔ P.A)] at e
  rw [Lin.Sub.pow_unit, excess_top_unit] at eq
  rw [← Pad.r, neg_sub] at t
  rw [n.2] at up
  rw [rk_bot, ht_bot] at f
  have κ := P.κ_pos
  exact le_of_mul_le_mul_left (by linear_combination t - eq + up + Λ * e + s.h1_top - P.r * f + P.κ⁻¹ * rk_le_one (P.A ⊔ S)) P.r_pos

end Steady

variable (F x α P) in
structure IsPad : Prop where
  κ : P.κ = (mass α)⁻¹
  A : ∃ Q, C.Const Q ∧ On F.sites Q ∧ IsCompl (F.T x) Q ∧ P.A = F.K α ⊓ F.T x ⊔ Q

namespace IsPad
variable (p : IsPad F x α P)
include p

theorem alg : C.Alg P.A := by obtain ⟨Q, c, -, -, e⟩ := p.A; rw [e]; member
theorem on : On F.sites P.A := by obtain ⟨Q, -, o, -, e⟩ := p.A; rw [e]; member
theorem mass_pos : 0 < mass α := inv_pos.1 (p.κ ▸ P.κ_pos)

theorem inf : P.A ⊓ F.T x = F.K α ⊓ F.T x := by
  obtain ⟨Q, -, -, c, e⟩ := p.A
  rw [e, sup_inf_assoc_of_le _ inf_le_right, c.symm.inf_eq_bot, sup_bot_eq]

theorem one_sub_rk_eq_rk_sub_rk_inf {X} (l : P.A ≤ X) : 1 - rk X = rk (F.T x) - rk (X ⊓ F.T x) := by
  obtain ⟨Q, -, -, c, e⟩ := p.A
  have := rk_sup_add_inf X (F.T x)
  rw [(c.symm.codisjoint.mono_left (le_sup_right.trans (e ▸ l))).eq_top] at this
  simp at this; linarith

theorem r [C.Wide] (q : IsProfile α) (m : mass α ≤ x) (l : x ≤ F.width) : P.r = mass α / F.width := by
  rw [Pad.r, p.one_sub_rk_eq_rk_sub_rk_inf le_rfl, p.inf, F.rk_jets q m l]

end IsPad

variable (C x) in
def pads : Filter (Pad L) :=
  Site.large.bind fun R => (𝓟 {F : Rules.Factor C | x ≤ F.width ∧ Disjoint R F.sites}).bind fun F => C.thin.bind fun α => 𝓟 {P | IsPad F x α P}

theorem eventually_pads {p : Pad L → Prop} : (∀ᶠ P in pads C x, p P) ↔
    ∀ᶠ R in Site.large, ∀ F : Rules.Factor C, x ≤ F.width ∧ Disjoint R F.sites → ∀ᶠ α in C.thin, ∀ P, IsPad F x α P → p P := .rfl

variable (C)

theorem pads_alg (x) : ∀ᶠ P in pads C x, C.Alg P.A := eventually_pads.2 (.of_forall fun _ _ _ => .of_forall fun _ _ => IsPad.alg)

theorem pads_off (x) {R : Set Site} (c : R.Countable) : ∀ᶠ P in pads C x, On Rᶜ P.A :=
  eventually_pads.2 <| (Site.eventually_subset c).mono fun _ l _ d => .of_forall fun _ _ p => On.mono p.on (d.2.mono_left l).subset_compl_left

theorem pads_indep (x) (M : L.Sub Unit) : ∀ᶠ P in pads C x, Indep M P.A :=
  let ⟨_, c, o⟩ := exists_on M
  (pads_off C x c).mono fun _ => On.indep_compl o

variable [C.Wide]

theorem exists_isPad (x0 : 0 < x) (l : x ≤ F.width) : ∀ᶠ α in C.thin, ∃ P, IsPad F x α P := by
  filter_upwards [C.eventually_diagonal one_pos, C.eventually_mass_le x0] with α d m
  have w := F.width_pos; have μ := d.mass_pos
  obtain ⟨y⟩ := C.generic.nonempty_of_neBot
  obtain ⟨J, e⟩ : ∃ J, C.degree J = x := ⟨C.graph y ((x / mass α) • α), by
    rw [C.degree_graph y (d.thin.1.smul (by positivity)), mass_smul]; field_simp⟩
  have a := F.rk_van_T J l; have b := F.rk_van J; have t := F.rk_T l
  rw [e] at a b
  replace a : F.van J ⊓ F.T x = ⊥ := by simpa [w.ne'] using a
  rw [max_eq_left (by linarith)] at b t
  have sum : rk (F.T x) + rk (F.van J) = 1 := mul_left_cancel₀ w.ne' (by linarith)
  refine ⟨⟨F.K α ⊓ F.T x ⊔ F.van J, _, ?_, inv_pos.2 μ⟩, rfl, _, F.const_van J, F.on_van J, .symm (.of_eq a (eq_of_le_of_rk_le le_top ?_)), rfl⟩
  · linarith [rk_sup_le (F.K α ⊓ F.T x) (F.van J), F.rk_jets d.thin.1 m l, div_pos μ w]
  · have := rk_sup_add_inf (F.van J) (F.T x)
    simp [a, rk_bot] at this ⊢; linarith

theorem pads_neBot (x0 : 0 < x) : (pads C x).NeBot := frequently_true_iff_neBot _ |>.1 fun e => by
  obtain ⟨R, c, e⟩ := Site.exists_large (eventually_pads.1 e)
  obtain ⟨F, f⟩ := C.exists_factor c x
  obtain ⟨α, e, P, p⟩ := ((e F f).and (exists_isPad C x0 f.1)).exists
  exact e P p trivial

theorem pads_steady (x0 : 0 < x) (e : 0 < ε) : ∀ᶠ P in pads C x, Steady x ε P := eventually_pads.2 <| .of_forall fun _ F ⟨l, _⟩ => by
  filter_upwards [C.eventually_diagonal e, C.eventually_mass_le e, F.jets x0 l e] with α d small ⟨m, g, _⟩ P p
  have w := F.width_pos; have μ := d.mass_pos
  have r := p.r d.thin.1 m l
  obtain ⟨Q, c, -, -, eq⟩ := p.A
  have n := C.const_neutral c
  obtain ⟨b, h⟩ := F.bundle_kernel_inf_truncation d.fin l
  rw [max_eq_left (by linarith), d.comass] at h
  refine ⟨eq ▸ Bdl.sup b n.1, ?_, slopesGe_zero.2 fun X b l _ => ?_, ?_, by rwa [p.κ, inv_inv]⟩
  · grw [r, eq, ht_sup_neutral b n, ← mul_div_assoc, le_div_iff₀ w]
    nlinarith [d.E_le]
  · have := slopesGe_zero.1 g _ (Bdl.inf b (F.neutral_T x).1) (p.inf ▸ inf_le_inf_right _ l) inf_le_right
    rw [← p.one_sub_rk_eq_rk_sub_rk_inf l, F.ht_T] at this
    simp; linarith [ht_inf_neutral b (F.neutral_T x)]
  have s := h1_sup_sup (subquotient_bot_of_bdl b) (subquotient_bot_of_bdl n.1) (mass α)
  have z := h1_le_ht (subquotient_bot_of_bdl n.1) μ.le
  have v := (F.h0_K_T d.fin.1 l (mass α)).trans_le (C.V_le d.fin.1 ..)
  have f := h0_sub_h1 ⊥ (F.K α ⊓ F.T x) (mass α)
  have k := F.rk_K_T d.thin.1 l
  rw [max_eq_left (by linarith)] at k
  rw [d.comass, sub_self, max_self, mul_zero] at v
  rw [sup_idem] at s; rw [n.2] at z; rw [rk_bot, ht_bot] at f
  rw [r, eq, p.κ, inv_inv, ← mul_div_assoc, le_div_iff₀ w]
  linear_combination F.width * (s + z - f) + v + h - mass α * k + d.E_le

theorem cost_eventually_penalisedCorank_le_sub_h0 (le : C.Const ≤ k.toClass) (x0 : 0 < x) (a : C.Alg M) (p : 0 < Λ) (e : 0 < ε) :
    ∀ᶠ P in pads C x, P.cost k Λ M ≤ x - h0 ⊥ M x + ε := eventually_pads.2 <| (eventually_on M).mono fun R o F ⟨l, d⟩ => by
  have w := F.width_pos
  replace o : On F.sitesᶜ M := On.mono o d.subset_compl_right
  obtain ⟨δ, δ0, values⟩ := F.values a o (ε / Λ / F.width) (by positivity)
  filter_upwards [C.eventually_diagonal δ0, C.eventually_mass_le x0] with α d m P q
  have μ := d.mass_pos
  obtain ⟨Q, c, -, compl, eq⟩ := q.A
  have h₁ : F.width * exc ⊤ (F.Γ M ⊓ F.T x ⊔ Q) ≤ x - h0 ⊥ M x := by
    grw [← compl.sup_eq_top, excess_sup_right_le, excess_of_ge₂ inf_le_right, mul_sub, F.rk_T l, F.rk_Γ_T M l, max_eq_left x0.le]
  have h₂ : exc (F.Γ M ⊓ F.T x ⊔ Q) (M ⊔ P.A) ≤ ε / Λ / F.width * mass α := by
    grw [eq, ← sup_assoc, excess_sup_right_le, ← values α d.thin, ← F.excess_jets_le₃ (w := x) _ o]
    exact excess_mono₃ le_sup_right (sup_comm ..).le
  rw [Pad.cost, q.r d.thin.1 m l, q.κ, Lin.Sub.pow_unit]
  grw [rawHull_le (K := F.Γ M ⊓ F.T x ⊔ Q) (by positivity) (le (by member)), h₂, ← h₁]
  exact le_of_eq (by field_simp)

end SteinbergRankThree.Constants
