import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.Basic

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub SubsystemClass Filter Topology
open scoped RealInnerProductSpace

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {J α : Type*} {l : Filter J} {u : J → ℝ} {K K' X : J → SubsystemClass (Fun k)} {V V' e e' : S.SystemClass₂} {q ε : ℝ}

theorem IsNefLe.ofNorms (h : ‖e.1‖ + ‖e.2‖ ≤ ε) : e ≼ ε • (1, 0) := .ofNef fun γ n => by
  have a (i i') := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((norm_le_pi_norm e.1 i).trans (le_sub_iff_add_le.2 h))) (n.fst_nonneg i')
  have b := mul_le_mul_of_nonneg_right n.norm_snd_le (norm_nonneg e.2)
  rw [dot_smul_right, dot_rulings_right, Surf.dot, Pi.one_apply, Pi.one_apply]
  linarith [a 0 1, a 1 0, neg_le_of_abs_le (abs_real_inner_le_norm γ.2 e.2)]

theorem IsNefLe.ofNorm (h : 2 * ‖e‖ ≤ ε) : e ≼ ε • (1, 0) := .ofNorms (by linarith [norm_fst_le e, norm_snd_le e])

theorem eventually_norm_le {s d ξ : J → S.SystemClass₂} {w : J → ℝ} (h : ∀ᶠ j in l, 0 ≼ s j ∧ s j ≼ d j ∧ -dot (s j) (s j) ≤ dot (ξ j) (s j) + w j)
    (td : Tendsto d l (𝓝 e)) (z : e.1 = 0) (tξ : Tendsto ξ l (𝓝 V)) (tw : Tendsto w l (𝓝 0)) (ts : Tendsto (fun j => dot V (s j)) l (𝓝 (2 * q))) (p : 0 < ε) :
    ∀ᶠ j in l, ‖s j‖ ≤ √q + ε ∧ s j ≼ (√q + ε) • (1, 0) := by
  have t (i) : Tendsto (fun j => (s j).1 i) l (𝓝 0) :=
    squeeze_zero' (h.mono fun _ h => h.1.fst i) (h.mono fun _ h => h.2.1.fst i) (by simpa [z] using tendsto_pi_nhds.1 td.fst_nhds i)
  have t₁ : Tendsto (fun j => ‖(s j).1‖) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_pi_nhds.2 t)
  have δ := tendsto_iff_norm_sub_tendsto_zero.1 tξ
  have T := t₁.add (δ.add (((δ.pow 2).add ((t 0).mul (t 1))).add (((ts.add tw).div_const 2).add ((δ.mul t₁).const_mul 2))).sqrt)
  filter_upwards [h, T.eventually_le_const (u := √q + ε) (by simpa)] with j ⟨_, _, h⟩ T
  replace T : ‖(s j).1‖ + ‖(s j).2‖ ≤ √q + ε := by
    refine le_trans (add_le_add le_rfl (sub_le_iff_le_add'.1 (Real.le_sqrt_of_sq_le ?_))) T
    have a := (le_abs_self _).trans (abs_dot_le (ξ j - V) (s j))
    have b : ‖ξ j - V‖ * ‖s j‖ ≤ ‖ξ j - V‖ * (‖(s j).1‖ + ‖(s j).2‖) := by gcongr; simp [Prod.norm_def]
    rw [dot_sub_left] at a; rw [dot_self] at h
    linarith
  exact ⟨le_trans (by simp [Prod.norm_def]) T, .ofNorms T⟩

variable (l u K V e) in
structure Tends : Prop where
  pos : ∀ᶠ j in l, 0 < u j
  ideal (j) : S.Ideal (K j)
  whole : Tendsto (fun j => (u j)⁻¹ • S.cls (K j).whole) l (𝓝 V)
  div : Tendsto (fun j => (u j)⁻¹ • S.div (K j)) l (𝓝 e)

theorem IsNefLe.of_inv_smul {t : ℝ} (p : 0 < t) (h : t⁻¹ • e ≼ ε • V) : e ≼ (ε * t) • V := by simpa [smul_smul, p.ne', mul_comm ε] using h.smul p.le

namespace Tends

theorem mul (h : Tends l u K V e) (h' : Tends l u K' V' e') : Tends l u (K * K') (V + V') (e + e') := ⟨h.pos, fun j => (h.ideal j).mul (h'.ideal j),
  by simpa [cls_mul (h.ideal _).whole (h'.ideal _).whole] using h.whole.add h'.whole, by simpa [div_mul (h.ideal _) (h'.ideal _)] using h.div.add h'.div⟩

theorem schwarz (h : Tends l u K V e) (z : e.1 = 0) (x : ∀ᶠ j in l, S.FixedSub (X j))
    (o : Tendsto (fun j => dot ((u j)⁻¹ • S.cls (X j).whole) ((u j)⁻¹ • S.div (K j))) l (𝓝 0))
    (t : Tendsto (fun j => dot (V - e) ((u j)⁻¹ • S.localShare (K j) (X j))) l (𝓝 (2 * q))) (p : 0 < ε) :
    ∀ᶠ j in l, ‖S.localShare (K j) (X j)‖ ≤ (√q + ε) * u j ∧ S.localShare (K j) (X j) ≼ ((√q + ε) * u j) • (1, 0) := by
  refine (eventually_norm_le ?_ h.div z (h.whole.sub h.div) o t p).mp (h.pos.mono fun j p h => ⟨?_, h.2.of_inv_smul p⟩)
  · filter_upwards [x, h.pos] with j x p
    have i := h.ideal j
    have a := (localShare_nonneg i x).smul (inv_pos.2 p).le
    have b := (localShare_le_div i x).smul (inv_pos.2 p).le
    refine ⟨by simpa using a, b, ?_⟩
    replace a := a.dot ((nef_cls (K j + X j).sub).smul (inv_pos.2 p).le)
    rw [show S.cls (K j + X j).sub = S.cls (K j).whole - S.div (K j) + S.cls (X j).whole + S.localShare (K j) (X j) by
      rw [localShare, (i.add x).div_eq, whole_add, cls_mul i.whole x.2]; abel, smul_add, smul_add, smul_sub, dot_add_left, dot_add_left] at a
    simp only [smul_zero, dot_zero_right, dot_add_left] at a
    linarith [b.dot ((nef_cls (X j).whole).smul (inv_pos.2 p).le)]
  · simpa [norm_smul, abs_of_pos p, inv_mul_le_iff₀' p] using h.1

theorem coprime (h : Tends l u K V e) (h' : Tends l u K' V' e') (z : e.1 = 0) (o : dot (V + V') e + dot (V - e) e' = 0) (p : 0 < ε) :
    ∀ᶠ j in l, S.div (K j + K' j) ≼ (ε * u j) • (1, 0) := by
  refine (eventually_norm_le (s := fun j => (u j)⁻¹ • S.div (K j + K' j)) (q := 0) ?_ h.div z (tendsto_const_nhds (x := 0))
    (o ▸ ((h.whole.add h'.whole).dot h.div).add ((h.whole.sub h.div).dot h'.div)) (by simpa using tendsto_const_nhds) p).mp
      (h.pos.mono fun j p h => by simpa only [Real.sqrt_zero, zero_add] using h.2.of_inv_smul p)
  filter_upwards [h.pos] with j p
  have i := h.ideal j; have i' := h'.ideal j
  have a := div_nonneg (i.1.add i'.1)
  have b := div_add_le i i'.1
  refine ⟨by simpa using a.smul (inv_pos.2 p).le, b.smul (inv_pos.2 p).le, ?_⟩
  have nef {K} (i : S.Ideal K) : Nef (S.cls K.whole - S.div K) := by simp [i.div_eq]
  have c := (div_add_le i' i.1).dot (nef i)
  rw [SubsystemClass.add_comm] at c
  replace b := b.dot (nef (i.add i'.1))
  have a₁ := a.dot (nef_cls (K j).whole); have a₂ := a.dot (nef_cls (K' j).whole)
  simp only [whole_add, cls_mul i.whole i'.whole, dot_add_left, dot_sub_left, dot_smul_left, dot_smul_right, dot_zero_left, dot_zero_right] at *
  field_simp
  linarith [dot_comm (S.div (K j)) (S.div (K j + K' j))]

theorem prod {K : α → J → SubsystemClass (Fun k)} {V e : α → S.SystemClass₂} (p : ∀ᶠ j in l, 0 < u j) (h : ∀ a, Tends l u (K a) (V a) (e a)) (s : Finset α) :
    Tends l u (∏ a ∈ s, K a) (∑ a ∈ s, V a) (∑ a ∈ s, e a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨p, fun _ => by simpa using Fixed.one.ideal, by simpa using tendsto_const_nhds, by simpa [Surf.div] using tendsto_const_nhds⟩
  | cons a s _ ih => simpa only [Finset.prod_cons, Finset.sum_cons] using (h a).mul ih

theorem localShare_prod {K : α → J → SubsystemClass (Fun k)} {V e : α → S.SystemClass₂} (p : ∀ᶠ j in l, 0 < u j) (h : ∀ a, Tends l u (K a) (V a) (e a)) (z : ∀ a, (e a).1 = 0)
    (o : ∀ a b, dot (V a) (e b) = 0) (o' : Pairwise fun a b => dot (e a) (e b) = 0) (s : Finset α) (ε0 : 0 < ε) :
    ∀ᶠ j in l, ∀ X, S.FixedSub X → S.localShare ((∏ a ∈ s, K a) j) X ≼ ∑ a ∈ s, S.localShare (K a j) X + (ε * u j) • (1, 0) := by
  induction s using Finset.cons_induction generalizing ε with
  | empty =>
    filter_upwards [p] with j q X x
    refine (localShare_le_div ((prod p h ∅).ideal j) x).trans ?_
    simpa [Surf.div] using ((S.nef_rulings zero_le_one).smul (mul_pos ε0 q).le).nonneg
  | cons a s m ih =>
    have r := prod p h s
    filter_upwards [ih (half_pos ε0), (h a).coprime r (z a) (by simpa [o] using Finset.sum_eq_zero fun b n => o' (ne_of_mem_of_not_mem n m).symm) (half_pos ε0)]
      with j ih c X x
    rw [Finset.prod_cons, Finset.sum_cons]
    exact ((localShare_mul_le ((h a).ideal j) (r.ideal j) x).trans (((IsNefLe.refl _).add (ih X x)).add c)).trans (.of_eq (by module))

end Tends
end RankTwoForms.Surf
