import Gln.GaussianModel.SteinbergForms.HalfSpace.VertexSections

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology SteinbergRankThree.Half SteinbergRankThree.Half.Vertex MvPolynomial
open scoped NNReal

variable [SteinbergRankThree.Datum] {P : Type} [Leaf P] {𝕜 : Coef} {f g : P → Cl} {z : P}

variable (P) in
def Tame : Subring (P → Cl) where
  carrier := {f | (∃ 𝕜, IsFn 𝕜 f) ∧ ∃ n : ℕ, ∀ z, ‖f z‖₊ ≤ height z ^ n}
  zero_mem' := ⟨⟨⊥, isFn_zero⟩, 0, by simp⟩
  one_mem' := ⟨⟨⊥, isFn_one⟩, 0, by simp⟩
  neg_mem' h := ⟨h.1.imp fun _ => .neg, by simpa using h.2⟩
  add_mem' := fun ⟨⟨_, a⟩, m, b⟩ ⟨⟨_, c⟩, n, d⟩ => ⟨⟨_, (a.mono le_sup_left).add (c.mono le_sup_right)⟩, m + n, fun z =>
    (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le ((b z).trans (pow_le_pow_right' (one_le_height z) (by omega)))
      ((d z).trans (pow_le_pow_right' (one_le_height z) (by omega))))⟩
  mul_mem' := fun ⟨⟨_, a⟩, m, b⟩ ⟨⟨_, c⟩, n, d⟩ => ⟨⟨_, (a.mono le_sup_left).mul (c.mono le_sup_right)⟩, m + n, fun z => by
    grw [Pi.mul_apply, nnnorm_mul, b z, d z, pow_add]⟩

theorem height_eq_one (h : z ∈ region P 0) : height z = 1 := ((mem_region_iff_height.1 h).trans_eq (pow_zero _)).antisymm (one_le_height z)

namespace Tame

theorem const {c : Cl} (h : ‖c‖₊ ≤ 1) : (fun _ => c) ∈ Tame P := ⟨(Coef.eventually_mem c).exists.imp fun _ => isFn_const, 0, by simp [h]⟩

theorem of_mem (h : f ∈ generators P) : f ∈ Tame P := ⟨⟨⊥, isFn_of_mem h⟩, 1, by simp [le_height h]⟩

theorem coord (i) : (coord · i) ∈ Tame P := of_mem (.inl ⟨i, rfl⟩)

theorem le_one (h : f ∈ Tame P) (m : z ∈ region P 0) : ‖f z‖₊ ≤ 1 := h.2.elim fun _ h => by simpa [height_eq_one m] using h z

theorem aeval (p : MvPolynomial (Var P) ellAdicClosureIntegers) : (fun z => p.aeval (Leaf.coord z)) ∈ Tame P := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using const c.2
  | add p q h k => simp only [map_add]; exact add_mem h k
  | mul_X p i h => simp only [map_mul, aeval_X]; exact mul_mem h (coord i)

end Tame

theorem res_aeval {ι : Type} {x : ι → Cl} (h : ∀ i, ‖x i‖₊ ≤ 1) (p : MvPolynomial ι ellAdicClosureIntegers) :
    res (aeval x p) = eval (fun i => res (x i)) (p.map residue) := by
  let y (i) : ellAdicClosureIntegers := ⟨x i, h i⟩
  rw [show aeval x p = (eval y p).1 from (map_eval ellAdicClosureIntegers.subtype y p).trans (eval_map ..) |>.symm, res_coe, map_eval]
  congr; ext i; exact (res_coe (y i)).symm

theorem exists_wall {a} (h : a ∈ walls (P := P)) : ∃ q : MvPolynomial (Var P) ellAdicClosureIntegers, ∀ x, a x = aeval x q := by
  obtain ⟨c, n, e⟩ := Leaf.isWall a h
  have k {b : ℚ_[ℓ]} (h : ‖b‖ ≤ ‖c‖) : algebraMap _ Cl b ∈ ellAdicClosureIntegers := (by simpa [n] using h : ‖algebraMap _ Cl b‖ ≤ 1)
  exact ⟨C ⟨_, k (norm_fst_le c)⟩ + ∑ i, C ⟨_, k ((norm_le_pi_norm c.2 i).trans (norm_snd_le c))⟩ * X i, fun x => by simp [e, Algebra.smul_def]⟩

theorem exists_nnnorm_aeval (m : z ∈ region P 0) {p : MvPolynomial (Var P) ellAdicClosureIntegers} (n : p.map residue ≠ 0) :
    ∃ y ∈ region P 0, ‖aeval (coord y) p‖₊ = 1 := by
  obtain ⟨t, s, f, k⟩ := Rees.exists_net P 1
  have := f.fintype
  choose q e using fun a : t => exists_wall (s a.2)
  have : (p * ∏ a, q a).map residue ≠ 0 := by
    rw [map_mul, map_prod]; refine mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun a _ h => ?_)
    have l := m.2 _ (s a.2)
    rw [nnnorm_inv, pow_zero, inv_le_one₀ (nnnorm_pos.2 (wall_ne_zero (s a.2) z)), e] at l
    exact l.not_gt ((res_eq_zero (Tame.le_one (Tame.aeval _) m)).1 (by rw [res_aeval (by simpa using m.1), h, map_zero]))
  obtain ⟨b, h⟩ : ∃ b, eval b ((p * ∏ a, q a).map residue) ≠ 0 := by contrapose! this; exact MvPolynomial.funext (by simpa using this)
  choose x i r using fun i => exists_res (b i)
  simp only [← funext r, map_mul, map_prod, ← res_aeval i, mul_ne_zero_iff, Finset.prod_ne_zero_iff, res_ne_zero, ← e] at h
  have w (a) (m : a ∈ walls (P := P)) : ‖a x‖₊ = 1 := by
    obtain ⟨v, m, c, l, e⟩ := k a m
    have o : ‖Rees.affine c x‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max ..).trans <| max_le (by simpa using (norm_fst_le c).trans l) <|
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ =>
        (norm_smul ..).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (i j)).trans (((norm_le_pi_norm c.2 j).trans (norm_snd_le c)).trans l))
    have u : ‖v x‖₊ = 1 := h.2 ⟨v, m⟩ (by simp)
    have : ‖-((ℓ : Cl) ^ 1 * Rees.affine c x)‖₊ < ‖v x‖₊ := by
      rw [u, nnnorm_neg, nnnorm_mul, pow_one, nnnorm_ell]; exact (mul_le_of_le_one_right' (show ‖Rees.affine c x‖₊ ≤ 1 from o)).trans_lt (inv_lt_one_of_one_lt₀ one_lt_ell)
    rw [e, sub_eq_add_neg, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm this.ne', max_eq_left this.le, u]
  obtain ⟨y, rfl⟩ := (exists_coord x).2 fun a m e => by simpa [e] using w a m
  exact ⟨y, ⟨by simpa using i, fun a m => by simp [w a m]⟩, h.1⟩

theorem exists_content (m : z ∈ region P 0) (h : IsFn 𝕜 f) : ∃ y ∈ region P 0, ∃ n : ℕ, ∀ z, ‖f z‖₊ ≤ ‖f y‖₊ * height z ^ n := by
  obtain ⟨p, q, n, i, e⟩ : ∃ (p : MvPolynomial (Var P) Cl) (q : MvPolynomial (Var P) ellAdicClosureIntegers), (∀ z : P, aeval (coord z) q ≠ 0) ∧
      (fun z => (aeval (coord z) q)⁻¹) ∈ Tame P ∧ ∀ z, eval (coord z) p = f z * aeval (coord z) q := by
    induction h using IsFn.induction with
    | const c => exact ⟨C c, 1, by simpa using Tame.const nnnorm_one.le⟩
    | coord i => exact ⟨X i, 1, by simpa using Tame.const nnnorm_one.le⟩
    | wall a h =>
      obtain ⟨q, e⟩ := exists_wall h
      exact ⟨1, q, by simpa [← e, wall_ne_zero h] using Tame.of_mem (.inr ⟨a, h, rfl⟩)⟩
    | add _ _ _ _ a b =>
      obtain ⟨⟨p, q, n, i, e⟩, p', q', n', i', e'⟩ := And.intro a b
      refine ⟨p * q'.map (algebraMap _ _) + p' * q.map (algebraMap _ _), q * q', by simp [n, n'], by simpa only [map_mul, mul_inv, Pi.mul_def] using mul_mem i i', fun z => ?_⟩
      simp only [map_add, map_mul, eval_map, ← aeval_def, e, e', Pi.add_apply]; ring
    | mul _ _ _ _ a b =>
      obtain ⟨⟨p, q, n, i, e⟩, p', q', n', i', e'⟩ := And.intro a b
      exact ⟨p * p', q * q', by simp [n, n'], by simpa only [map_mul, mul_inv, Pi.mul_def] using mul_mem i i', fun z => by simp only [map_mul, e, e', Pi.mul_apply]; ring⟩
  replace e (z) := eq_div_of_mul_eq (n z) (e z).symm
  obtain rfl | o := eq_or_ne p 0
  · exact ⟨z, m, 0, by simp [e]⟩
  obtain ⟨d, c, l⟩ := p.support.exists_max_image (‖p.coeff ·‖₊) (by simpa)
  rw [mem_support_iff] at c
  obtain ⟨r, k⟩ : (p.coeff d)⁻¹ • p ∈ Set.range (MvPolynomial.map (algebraMap ellAdicClosureIntegers Cl)) := mem_range_map_iff_coeffs_subset.2 fun a h => by
    obtain ⟨j, s, rfl⟩ := mem_coeffs_iff.1 h
    exact ⟨⟨_, (by simpa using inv_mul_le_one_of_le₀ (l j (support_smul s)) zero_le : ‖((p.coeff d)⁻¹ • p).coeff j‖₊ ≤ 1)⟩, rfl⟩
  obtain ⟨y, v, u⟩ := exists_nnnorm_aeval m (p := r) fun h => by
    have : r.coeff d = 1 := Subtype.ext (by simpa [coeff_map, c] using congrArg (·.coeff d) k)
    simpa [coeff_map, this] using congrArg (·.coeff d) h
  replace e (z) : f z = p.coeff d * (aeval (coord z) r * (aeval (coord z) q)⁻¹) := by
    rw [e, aeval_def _ r, ← eval_map, k, smul_eval]; field_simp
  obtain ⟨j, b⟩ := (mul_mem (Tame.aeval r) i).2
  refine ⟨y, v, j, fun z => ?_⟩
  rw [e, e, nnnorm_mul, nnnorm_mul (p.coeff d)]
  exact mul_le_mul' (le_mul_of_one_le_right' (by simpa [u, one_le_inv₀ (nnnorm_pos.2 (n y))] using Tame.le_one (Tame.aeval q) v)) (b z)

theorem Tame.of_le_one (m : z ∈ region P 0) (h : IsFn 𝕜 f) (l : ∀ z ∈ region P 0, ‖f z‖₊ ≤ 1) : f ∈ Tame P :=
  let ⟨y, v, n, k⟩ := exists_content m h; ⟨⟨_, h⟩, n, fun z => by grw [k z, l y v, one_mul]⟩

variable (P) in
def nearVertex : Filter P := .comap height (𝓝 1)

theorem eventually_nearVertex {p : P → Prop} : (∀ᶠ z in nearVertex P, p z) ↔ ∃ ρ > 1, ∀ z, height z ≤ ρ → p z := by
  rw [nearVertex, eventually_comap]
  refine ⟨fun h => ?_, fun ⟨ρ, l, h⟩ => (eventually_le_nhds l).mono fun _ l z e => h z (e ▸ l)⟩
  obtain ⟨ρ, l, k⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (mem_nhdsWithin_of_mem_nhds h)
  exact ⟨ρ, l, fun z l => k ⟨one_le_height z, l⟩ z rfl⟩

theorem eventually_lt (m : z ∈ region P 0) (h : IsFn 𝕜 f) {c} (l : ∀ z ∈ region P 0, ‖f z‖₊ < c) : ∀ᶠ z in nearVertex P, ‖f z‖₊ < c := by
  obtain ⟨y, v, n, k⟩ := exists_content m h
  exact (((tendsto_comap (f := height (P := P)) (x := 𝓝 1)).pow n).const_mul ‖f y‖₊ |>.eventually_lt_const (by simpa using l y v)).mono fun z => (k z).trans_lt

def bar (f : P → Cl) (z : region P 0) : κ := res (f z)

theorem bar_add (a : f ∈ Tame P) (b : g ∈ Tame P) : bar (f + g) = bar f + bar g := funext fun z => res_add (Tame.le_one a z.2) (Tame.le_one b z.2)

theorem bar_mul (a : f ∈ Tame P) (b : g ∈ Tame P) : bar (f * g) = bar f * bar g := funext fun z => res_mul (Tame.le_one a z.2) (Tame.le_one b z.2)

@[simp] theorem bar_one : bar (1 : P → Cl) = 1 := funext fun _ => res_one

theorem bar_pow (a : f ∈ Tame P) (n : ℕ) : bar (f ^ n) = bar f ^ n := by
  induction n <;> simp [pow_succ, bar_mul (pow_mem a _) a, *]

def lifted (ρ : P → ℝ≥0) : Submodule κ (region P 0 → κ) where
  carrier := {φ | ∃ f ∈ Tame P, (∀ z, ‖f z‖₊ ≤ ρ z) ∧ bar f = φ}
  zero_mem' := ⟨0, zero_mem _, by simp, funext fun _ => res_zero⟩
  add_mem' := by
    rintro _ _ ⟨f, a, l, rfl⟩ ⟨g, b, k, rfl⟩
    exact ⟨_, add_mem a b, fun z => (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (l z) (k z)), bar_add a b⟩
  smul_mem' := by
    rintro c _ ⟨f, a, l, rfl⟩
    obtain ⟨c, o, rfl⟩ := exists_res c
    exact ⟨_, mul_mem (Tame.const o) a, fun z => by grw [Pi.mul_apply, nnnorm_mul, o, l z, one_mul], bar_mul (Tame.const o) a⟩

theorem lifted_mul (ρ τ : P → ℝ≥0) : lifted ρ * lifted τ ≤ lifted (ρ * τ) := Submodule.mul_le.2 <| by
  rintro _ ⟨f, a, l, rfl⟩ _ ⟨g, b, k, rfl⟩
  exact ⟨_, mul_mem a b, fun z => (nnnorm_mul (f z) _).trans_le (mul_le_mul' (l z) (k z)), bar_mul a b⟩

structure Generates (W : Submodule κ (region P 0 → κ)) (ω : P → ℝ≥0) : Prop where
  fg : W.FG
  one_le : 1 ≤ W
  weight : 1 ≤ ω
  le : W ≤ lifted ω
  out : ∃ s : Set (P → Cl), s.Finite ∧ ∀ z ∈ region P 1, ∃ f ∈ s, f ∈ Tame P ∧ bar f ∈ W ∧ ω z ≤ ‖f z‖₊

namespace Generates
variable {V W : Submodule κ (region P 0 → κ)} {ω τ : P → ℝ≥0}

theorem one : Generates (P := P) 1 1 :=
  ⟨.of_finite, le_rfl, le_rfl, Submodule.one_le.2 ⟨1, one_mem _, by simp⟩, {1}, by simp, fun _ _ => ⟨1, rfl, one_mem _, by simp [← Submodule.one_le]⟩⟩

open scoped Pointwise in
theorem mul (h : Generates V τ) (k : Generates W ω) : Generates (V * W) (τ * ω) := by
  obtain ⟨⟨s, a, x⟩, t, b, y⟩ := And.intro h.out k.out
  refine ⟨h.fg.mul k.fg, one_le_mul h.one_le k.one_le, one_le_mul h.weight k.weight, (mul_le_mul' h.le k.le).trans (lifted_mul ..), s * t, a.mul b, fun z m => ?_⟩
  obtain ⟨⟨f, a, c, v, l⟩, g, b, d, w, k⟩ := And.intro (x z m) (y z m)
  exact ⟨_, Set.mul_mem_mul a b, mul_mem c d, bar_mul c d ▸ Submodule.mul_mem_mul v w, by simpa using mul_le_mul' l k⟩

theorem pow (h : Generates W ω) (n : ℕ) : Generates (W ^ n) (ω ^ n) := n.rec (by simpa using one) fun _ k => by simpa only [pow_succ] using k.mul h

theorem eventually_le (m : z ∈ region P 0) (h : Generates W ω) (r : Reduces V W) (l : V ≤ lifted τ) : ∀ᶠ z in nearVertex P, ω z ≤ τ z := by
  obtain ⟨⟨s, fin, k⟩, d, r⟩ := And.intro h.out r.2
  have : ∀ᶠ z in nearVertex P, ∀ f ∈ s, f ∈ Tame P → bar f ∈ W → ‖f z‖₊ ^ (d + 1) < 1 ∨ ‖f z‖₊ ^ (d + 1) ≤ τ z * ω z ^ d := by
    simp only [fin.eventually_all, eventually_imp_distrib_left]; intro f _ a w
    obtain ⟨g, b, l, e⟩ := lifted_mul _ _ (mul_le_mul' l (h.pow d).le (r (Submodule.pow_mem_pow _ w _)))
    have t := sub_mem (pow_mem a (d + 1)) b
    have := bar_add t b
    rw [sub_add_cancel, e, bar_pow a, right_eq_add] at this
    refine (eventually_lt m t.1.choose_spec fun z m => (res_eq_zero (Tame.le_one t m)).1 (congrFun this ⟨z, m⟩)).mono fun z x => ?_
    have := IsUltrametricDist.nnnorm_add_le_max (f z ^ (d + 1) - g z) (g z)
    rw [sub_add_cancel, nnnorm_pow, le_max_iff] at this
    exact this.imp (·.trans_lt x) (·.trans (l z))
  filter_upwards [this, eventually_nearVertex.2 ⟨_, one_lt_ell, fun _ => id⟩] with z x m
  have o : 1 ≤ ω z := h.weight z
  obtain ⟨f, s, a, w, l⟩ := k z (mem_region_iff_height.2 (by simpa))
  have := (x f s a w).resolve_left (one_le_pow₀ (o.trans l)).not_gt
  grw [← l, pow_succ'] at this
  exact le_of_mul_le_mul_right this (by positivity)

end Generates
end SteinbergForms.Deform
