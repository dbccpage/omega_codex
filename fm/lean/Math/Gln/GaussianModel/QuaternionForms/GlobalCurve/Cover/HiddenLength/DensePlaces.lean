import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.HiddenLength.Denominators
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Jets.Main
import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Jets
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Ideals

noncomputable section
namespace QuaternionForms.Global.Export.Hidden
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Filter MulOpposite
open GaussianFoundations.Places (val)
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {L E : Type} [CField L] [OpField E] {φ : OpsIn L Λ}
  {α : Translations L Z} {r : ℝ}

theorem exists_annihilator {γ : Type*} [MulAction 𝔖 γ] {z : γ} {a : E} (h : a ⫫ z) : ∃ π : E, (π * a = 0 ∧ ‖π‖ = 1 - ‖a‖) ∧ π ⫫ z := by
  obtain ⟨y, e⟩ := OpField.regular a
  exact h.exists_fresh ⟨1 - a * y, by simp [sub_mul, e], by rw [rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e]⟩
    fun g f π k => ⟨by rw [← f, ← smul_mul', k.1, smul_zero], by simp [k]⟩

theorem rank_product_le {a b q : E} (h : a ⫫ (b, q)) (k : b ⫫ q) (t x y : E) : (1 - ‖a‖) * (1 - ‖b‖) * ‖q‖ + ‖t‖ ≤ 1 + ‖q * t - a * x - b * y‖ := by
  obtain ⟨π, ⟨e, r⟩, p⟩ := exists_annihilator h
  obtain ⟨ρ, ⟨f, s⟩, o⟩ := exists_annihilator (show b ⫫ (π, q) by apart!)
  have c : π ⫫ ρ := by apart!
  rw [← r, ← s, ← Apart.rank_mul c, ← Apart.rank_mul (by apart!)]
  grw [rank_sylvester, ← rank_mul_le_right (π * ρ) (_ - _)]
  simp [mul_sub, ← mul_assoc, show π * ρ * a = 0 by simp [c.comm.eq, mul_assoc, e], show π * ρ * b = 0 by simp [mul_assoc, f]]

theorem exists_row (T : Kernels α) {β : Profile Z} {k : ℕ} (l : β.mass ≤ 1) (h : 1 ≤ k) : ∃ (j : ℕ → Entire L) (c : ℕ → Const L) (q : Entire L),
    Kills (T.K β) k (j ·) ∧ q * q = q ∧ β.mass ≤ ‖(q : L)‖ ∧ ∑ n ∈ .range k, (j n * c n : L) = q := by
  obtain ⟨f, z⟩ := Polys.exists_ker T l
  obtain ⟨c, x, d, e, hx⟩ : ∃ (c : ℕ → Const L) (x : ℕ → Entire L) (d : L), ∑ n ∈ .range k, f (.single n 1) * c n = d ∧ ∀ n < k, f (.single n 1) = d * x n := by
    obtain ⟨c, h⟩ := exists_entire_row fun n : Fin k => f (.single n 1)
    choose x m e using h
    exact ⟨fun n => if h : n < k then c ⟨n, h⟩ else 0, fun n => if h : n < k then .mk _ (m ⟨n, h⟩) else 0, _, rfl, fun n l => by simpa [Finset.sum_range, l] using e ⟨n, l⟩⟩
  have sum (v : ℕ → L) : ∑ n ∈ .range k, f (.single n 1) * v n = d * ∑ n ∈ .range k, x n * v n := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n m => by rw [hx n (by simpa using m), mul_assoc]
  obtain ⟨y, reg⟩ := OpField.regular d
  obtain ⟨π, m, a, ⟨w, b⟩, -⟩ := exists_entire_idem (1 - y * d)
  have dπ : d * π = 0 := by simp [b, ← mul_assoc, mul_sub, reg]
  have ker {u} (h : d * u = 0) : (1 - π) * u = 0 := by
    have : (1 - y * d) * u = u := by simp [sub_mul, mul_assoc, h]
    rw [← this, ← mul_assoc, one_sub_mul, a]; simp
  refine ⟨fun n => (1 - .mk π m) * x n, c, 1 - .mk π m, fun v a b => ?_, CSubring.Ty.ext (by simp [mul_sub, ker dπ]), ?_, ?_⟩
  · simpa [mul_assoc, Finset.mul_sum] using ker ((sum v).symm.trans ((Polys.map_eq_sum f b).symm.trans (z.ge a)))
  · have : Rk ((width L k).map f) ⊥ ≤ Rk (img d) ⊥ := Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun v b => by simp [Polys.map_eq_sum f b, sum])
    rw [Rk.map_bot, z, T.corank, Rk_img, rkOf_field, min_eq_right (l.trans (mod_cast h)), ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at this
    exact this.trans (by simpa [mul_sub, dπ] using rank_mul_le_right d (1 - π))
  · simpa [mul_sub, mul_assoc, Finset.mul_sum, sub_eq_zero] using ker (u := ∑ n ∈ .range k, (x n * c n : L) - 1) (by simp [mul_sub, ← sum, e])

theorem rank_row_le {K : Submodule Lᵐᵒᵖ (Poly L)} {k j} {v : Poly L} (h : Kills K k j) (w : v ∈ width L k) :
    .ofReal ‖∑ n ∈ .range k, j n * v n‖ ≤ Rk (Lᵐᵒᵖ ∙ v) K := by
  refine (le_iInf₂ fun a m => ENNReal.ofReal_le_ofReal ?_).trans (Rk_span v K).ge
  have := rank_sylvester (∑ n ∈ .range k, j n * v n) a
  rw [show (∑ n ∈ .range k, j n * v n) * a = 0 by simpa [Finset.sum_mul, mul_assoc] using h _ m (Submodule.smul_mem _ _ w), norm_zero] at this
  linarith [rkOf_field a]

include Θ in
theorem nonempty_place : Nonempty Λ.Place := MeasureTheory.nonempty_of_isProbabilityMeasure (placesOver Θ.primes default)

variable (φ) in
def RankGe (d : Entire L) (r : ℝ) : Prop := ∀ (v : Λ.Place) b, HasValue (val v) (φ d) b → r ≤ ‖b‖

variable (M : Model N) (p : φ.PresentsCover N α) {d : Entire L}
include p

theorem RankGe.le (h : RankGe φ d r) : r ≤ ‖(d : L)‖ :=
  let ⟨v⟩ := nonempty_place (Θ := Θ); let ⟨b, k⟩ := regular_entire p d.mem v; (h v b k).trans (by simpa using k.rank_le)

variable [Large Λ]

theorem RankGe.rank_eq_one (h : RankGe φ d 1) (t : (d : L) ∈ (M.kernels p).tame) (z : Special L E) : ‖z d‖ = 1 := by
  have unit : IsUnit (d : L) := isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (h.le p))
  obtain ⟨g₁, o₁⟩ := exists_apart_copy d M.frame
  obtain ⟨g₂, o₂⟩ := exists_apart_copy d (g₁ • d, M.frame)
  have tame (g : 𝔖) := (M.kernels p).inverse_tame (a := ↑(g • d)) (by simpa)
  have inv (g : 𝔖) := Ring.mul_inverse_cancel (↑(g • d) : L) (by simpa)
  have rank (g : 𝔖) : ‖z.hom (g • d)‖ = ‖z d‖ := by rw [map_smul]; simp
  have reg : Regular φ (Ring.inverse ↑(g₁ • d)) := fun v => by
    obtain ⟨e, τ, k⟩ := exists_values p v
    obtain ⟨_, _, x, rfl⟩ := τ.exists_eq_type
    have := (k (g₁ • d)).1.inverse (Op.isUnit_iff_bijective.2 (by
      have r : 1 ≤ ‖e (g₁ • d)‖ := by simpa [← (k _).2] using h v _ (k d).1
      exact ⟨Op.ker_eq_bot.1 (rk_eq_zero.1 (le_antisymm (by simpa) (rk_nonneg _))), Op.range_eq_top.1 (eq_of_le_of_rk_le le_top (by simpa))⟩))
    exact ⟨_, this.1.mul_left_cancel (c := φ (Ring.inverse _)) (by rw [Ring.mul_inverse_cancel _ this.1, ← map_mul, inv, map_one]) ▸ this.2⟩
  have t₁ := tame g₁; have t₂ := tame g₂; have i₁ := inv g₁; have i₂ := inv g₂; have r₁ := rank g₁; have r₂ := rank g₂
  generalize g₁ • d = a, g₂ • d = b at *
  by_contra n
  have := sub_pos.2 ((Laurent.rank_le_one _).lt_of_ne n)
  obtain ⟨ε, e, eq⟩ : ∃ ε > 0, (1 - ‖z d‖) * (1 - ‖z d‖) = 4 * ε := ⟨(1 - ‖z d‖) ^ 2 / 4, by positivity, by ring⟩
  obtain ⟨β, ⟨m, l⟩, thin₁, thin₂⟩ := (((Profile.tendsto_mass_thin (1 : Z)).eventually (Ioc_mem_nhdsGT one_pos)).and
    ((M.rules_thin p t₁ (by apart!) e).and (M.rules_thin p t₂ (by apart!) e))).exists
  have one {γ : Type} [MulAction 𝔖 γ] {x : L} {y : γ} (h : x ⫫ y) : (fun _ : Unit => x) ⫫ y := h.of fun _ e => funext fun _ => e
  obtain ⟨k, big, V, small, dec⟩ := ((eventually_ge_atTop 1).and (exists_pairs p (fun _ : Unit => t₁) (fun _ : Unit => t₂) (fun _ => reg)
    (one (by apart!)) (one (by apart!)) (one (one (by apart!)).symm) (mul_pos e m))).exists
  obtain ⟨j, c, q, kills, idem, rq, sec, ap⟩ : ∃ (j : ℕ → Entire L) (c : ℕ → Const L) (q : Entire L), Kills ((M.kernels p).K β) k (j ·) ∧ q * q = q ∧
      β.mass ≤ ‖(q : L)‖ ∧ ∑ n ∈ .range k, (j n * c n : L) = q ∧ (j, q) ⫫ (a, b) := by
    obtain ⟨j, c, q, kills, i, r, s⟩ := exists_row (M.kernels p) l big
    obtain ⟨g, f, o⟩ := (show M.frame ⫫ (a, b) by apart!).exists_copy (j, q)
    exact ⟨g • j, g • c, g • q, Polys.kills_copy kills fun _ => (M.kernels p).smul_mem (inv_smul_eq_iff.2 f.symm), by rw [← smul_mul', i], by simpa,
      by simp [← s, Finset.smul_sum], o⟩
  let u : Poly (Const L) := Finsupp.indicator (.range k) fun n _ => c n
  have : Rk ((Const L)ᵐᵒᵖ ∙ u) V < .ofReal (2 * (ε * β.mass)) := ((Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2
    (mem_width.2 fun n l => by simp [u, l.not_gt]))).trans small).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))
  simp only [Rk_span, iInf_lt_iff, ENNReal.ofReal_lt_ofReal_iff'] at this
  obtain ⟨t, mem, rt, -⟩ := this
  obtain ⟨s₁, w₁, s₂, w₂, sum, x₁, x₂⟩ := dec _ mem
  let J (s : Poly (Const L)) := ∑ n ∈ .range k, j n * (entire L).ofConst (s n)
  have err {a : Entire L} {s} (i : ↑a * Ring.inverse (a : L) = 1) (o : j ⫫ a) (w : s ∈ width _ k) (x : ∃ χ ∈ width _ k, (M.kernels p).Takes (Ring.inverse a) s χ)
      (thin : Rk (.span Lᵐᵒᵖ {v | ∃ s t, (M.kernels p).Takes (Ring.inverse a) s t ∧ v = toField t - Ring.inverse (a : L) • toField s}) ((M.kernels p).K β) ≤
        .ofReal (ε * β.mass)) : ∃ x, ‖z.hom (J s) - z.hom a * x‖ ≤ ε * β.mass := by
    obtain ⟨χ, w', x⟩ := x
    have := (rank_row_le (v := toField χ - Ring.inverse (a : L) • toField s) kills (mem_width.2 fun n l => by simp [mem_width.1 w n l, mem_width.1 w' n l])).trans
      ((Rk.mono_left (Submodule.span_mono (Set.singleton_subset_iff.2 (by exact ⟨s, χ, x, rfl⟩)))).trans thin)
    refine ⟨z.hom (J χ), ?_⟩
    grw [← (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this, norm_sub_rev, ← map_mul, ← map_sub, Special.hom_apply, z.rank_le, ← rank_mul_le_right (a : L) (∑ _ ∈ _, _)]
    have c n : Commute (j n : L) (Ring.inverse (a : L)) := have := o.apply n; Apart.comm (by apart!)
    have sum (f : ℕ → Entire L) : ↑(∑ n ∈ .range k, f n) = ∑ n ∈ .range k, (f n : L) := map_sum (entire L).incl ..
    simp [J, sum, Finset.mul_sum, mul_sub, (c _).left_comm, ← mul_assoc (a : L) (Ring.inverse _), i]
  obtain ⟨x, e₁⟩ := err i₁ (by apart!) w₁ (x₁ ()) thin₁
  obtain ⟨y, e₂⟩ := err i₂ (by apart!) w₂ (x₂ ()) thin₂
  have : q * (entire L).ofConst t = J s₁ + J s₂ := by
    trans J (op t • u)
    · ext; change _ = (entire L).incl (J _)
      simp only [J, map_sum, CSubring.Ty.coe_mul, ← sec, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n m => by simp [u, Finset.mem_range.1 m, mul_assoc]
    · simp [sum, J, mul_add, Finset.sum_add_distrib]
  have key := rank_product_le (a := z.hom a) (b := z.hom b) (q := z.hom q) (by apart!) (by apart!) (z.hom ((entire L).ofConst t)) x y
  grw [← map_mul, this, map_add, sub_sub, add_sub_add_comm, norm_add_le, e₁, e₂, r₁, r₂, eq, Special.hom_apply, z.rank_idem (by simp) (mod_cast idem),
    Special.hom_apply, z.rank_const (by simp), ← rq] at key
  change 1 - ‖((entire L).ofConst t : L)‖ < _ at rt
  linarith

include M

theorem RankGe.le_rank (h : RankGe φ d r) (τ : RankType (Entire L)) : r ≤ τ.rank d := le_of_forall_pos_le_add fun ε e => by
  obtain l | l := le_total r ε
  · linarith [τ.rank_nonneg d]
  obtain ⟨a, t, near, -⟩ := (M.kernels p).exists_tame (half_pos e) (apart_unit (z := d))
  obtain ⟨q, -, rq⟩ := exists_idempotent (Const L) (r := 1 - r + ε / 2) (by linarith [h.le p, Laurent.rank_le_one (d : L)]) (by linarith)
  let B : CSubring L := ⟨(entire L).toSubring ⊓ (M.kernels p).tame.toSubring, le_inf (entire L).const_le (M.kernels p).tame.const_le, by simp⟩
  let i : B.Ty →ᵣ Entire L := (entire L).lift B.incl fun x => x.mem.1
  obtain ⟨u, w, k⟩ := exists_rank_add B.serves (.mk (R := B) a ⟨a.mem, t⟩) (B.ofConst q)
  obtain ⟨_, _, z, rfl⟩ := τ.exists_special
  have := RankGe.rank_eq_one M p (d := i (.mk (R := B) a ⟨a.mem, t⟩ + u * B.ofConst q * w)) (fun v b x => by
    obtain ⟨f, τ, y⟩ := exists_values p v
    rw [x.unique (y _).1, ← (y _).2]
    refine (le_min le_rfl ?_).trans (k (τ.comap i))
    have : τ.rank ((entire L).ofConst q) = ‖q‖ := let ⟨_, _, z, e⟩ := τ.exists_special; e ▸ z.rank_const q.mem
    change 1 ≤ τ.rank a + τ.rank ((entire L).ofConst q)
    linarith [h v _ (y d).1, (y d).2, le_of_abs_le (τ.abs_rank_sub_le d a)]) (CSubring.Ty.mem (R := B) _).2 z
  have le := norm_add_le (z.hom a) (z.hom (i u) * z.const q * z.hom (i w))
  change ‖z.hom (a + i u * (entire L).ofConst q * i w)‖ = 1 at this
  rw [map_add, map_mul, map_mul, show z.hom ((entire L).ofConst q) = z.const q by simp] at this
  grw [this, rank_mul_le_mid, z.const.rank_map] at le
  linarith [neg_le_of_abs_le (z.tp.abs_rank_sub_le d a), show z.tp.rank a = ‖z.hom a‖ from rfl]

theorem RankGe.exists_generator {q : Const L} (h : RankGe φ d (1 - ‖q‖)) : ∃ u x y, d * x + u * (entire L).ofConst q * y = 1 := by
  obtain ⟨u, w, k⟩ := exists_rank_add (entire L).serves d ((entire L).ofConst q)
  obtain ⟨x, e⟩ := (Entire.isUnit_iff.2 fun τ => (τ.rank_le_one _).antisymm ((le_min le_rfl (by
    have : τ.rank ((entire L).ofConst q) = ‖q‖ := let ⟨_, _, z, e⟩ := τ.exists_special; e ▸ z.rank_const q.mem
    linarith [h.le_rank M p τ])).trans (k τ))).exists_right_inv
  exact ⟨u, x, w * x, by simpa [add_mul, mul_assoc] using e⟩

end QuaternionForms.Global.Export.Hidden
