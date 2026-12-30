import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.Summand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.NearlyFixed
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.TwistHallCondition

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix MulOpposite Summit.Near
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Robustness.Compare (reorder reorder_apply reorder_smul)

variable {P K ι : Type} [Divisors P] [OpField K] [Fintype ι] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a v : Deg H} {G : Degrees H} {n : Deg H → ℕ} {δ ε r : ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem Rows.Kernels.large {N : Rows Y.C G n Y.all.sec} (k : N.Kernels a v r) (cv : IsConvex v.1) (const : ∀ c, N.act a a (Y.const c) = ev (UltraPower.mk late c) • N.act a a 1)
    (one : ∀ i j, Lies (.range odd) (N.act a a 1 i j)) {s : ι → Y.Ring} (Ξ : Matrix (Fin (n a)) (Fin (n a)) Y.C) (m : ∀ i, s i ∈ Y.all.sec v) (x : ι → Y.C) :
    Mx.rk (N.act a a 1 * Ξ.map od) * ‖Free.comb (C := Y.C) (Y.fn <| s ·) x‖ ≤ Mx.rk ((∑ i, op (ev (x i)) • N.act a (a + v) (s i)) * Ξ.map od) + r := by
  choose w e using fun i => UltraPower.mk_surjective late (x i)
  have mem {s} (m : s ∈ Y.all.sec v) c : s * Y.const c ∈ Y.all.sec v := by simpa using Y.all.mul m (Y.const_mem_sec c)
  have act {s} (m : s ∈ Y.all.sec v) c : N.act a (a + v) (s * Y.const c) = N.act a (a + v) s * (ev (UltraPower.mk late c) • N.act a a 1) := by
    rw [← const, N.mul' (fun h _ => h) (const_mem_sub c a) (mem_step m a)]
  have n := sum_mem (t := .univ) fun i _ => mem (m i) (w i)
  rw [show Free.comb _ x = Y.fn (∑ i, s i * Y.const (w i)) by simp only [map_sum, _root_.map_mul, fn_const, e]; rfl]
  rw [show ∑ i, op (ev (x i)) • N.act a (a + v) (s i) = N.act a (a + v) (∑ i, s i * Y.const (w i)) by
    rw [N.sum fun i => mem_step (mem (m i) _) a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act (m i), e, show ev (x i) • N.act a a 1 = op (ev (x i)) • N.act a a 1 from Matrix.ext fun p q => ((lies_ev _).apart (one p q) disjoint_halves).commute, Matrix.mul_smul,
      N.mul_one (mem_step (m i) a)]]
  generalize ∑ i, s i * Y.const (w i) = t at n
  obtain ⟨y, i, c, small, u⟩ := exists_completion cv n
  have frob := rk_frobenius (N.act a (a + v) (t + y * Y.const c)) (N.act a a 1) (Ξ.map od)
  rw [N.mul_one (mem_step (add_mem n (mem i c)) a)] at frob
  have odd : Lies (.range TestsBoundedBy.odd) (N.act a a 1 * Ξ.map od) := lies_pi.2 fun i => lies_pi.2 fun j =>
    (lying Y.C (.range TestsBoundedBy.odd)).sum_mem (t := .univ) fun l _ => Subring.mul_mem _ (one i l) (lies_range_odd_oddEmbedding (Ξ l j))
  have : Mx.rk (N.act a (a + v) (t + y * Y.const c) * Ξ.map od) ≤ Mx.rk (N.act a (a + v) t * Ξ.map od) + ‖UltraPower.mk late c‖ * Mx.rk (N.act a a 1 * Ξ.map od) := by
    grw [N.add (mem_step n a) (mem_step (mem i c) a), Matrix.add_mul, Mx.rk_add_le, act i, Matrix.mul_assoc, Mx.rk_mul_le_right (N.act _ _ y), Matrix.smul_mul,
      Mx.rk_smul ((lies_ev _).apart odd disjoint_halves), rkOf_field, norm_hom]
  have unit := k _ (add_mem n (mem i c)) u
  rw [Rows.dim] at unit
  nlinarith [Mx.rk_nonneg (N.act a a 1 * Ξ.map od)]

theorem Rows.Kernels.near {R : Rows K G n Y.all.sec} (big : X.IsBig H) (k : R.Kernels (a + (-δ) • 𝐡) (δ • 𝐡) ε) (good : G (a + (-δ) • 𝐡))
    (one : R.dim a ≤ Mx.rk (R.act a (a + (2 * δ) • 𝐡) 1) + ε) (len : ∀ x ∈ Set.Icc (-δ) δ, |R.dim (a + x • 𝐡) - R.dim a| ≤ ε) {x θ} (i : x ∈ Set.Icc (-δ) δ) (j : θ ∈ Set.Ioc 0 δ) :
    R.Kernels (a + x • 𝐡) (θ • 𝐡) (7 * ε) := fun s m u => by
  have g {x} (l : -δ ≤ x) : G (a + x • 𝐡) := (by module : a + (-δ) • 𝐡 + (x - -δ) • 𝐡 = a + x • 𝐡) ▸ G.add good (Divisors.smul_mem (sub_nonneg.2 l) H.2)
  have sec {s} {θ x y : ℝ} (m : s ∈ Y.all.sec ((θ : ℝ) • H.1)) (l : x + θ ≤ y) : s ∈ Y.all.sec ↑(a + y • 𝐡 - (a + x • 𝐡)) := by
    rw [show a + y • 𝐡 - (a + x • 𝐡) = (y - x) • 𝐡 by module]; exact Y.sec_le (smul_le_smul_of_nonneg_right (le_sub_iff_add_le'.2 l) big.nonneg) m
  have o {x y : ℝ} (l : x ≤ y) := sec (x := x) (y := y) (θ := 0) (Y.all.one (by simp)) (by simpa)
  let f (x y : ℝ) s := Mx.rk (R.act (a + x • 𝐡) (a + y • 𝐡) s)
  have mul {x y z s t} (l : -δ ≤ y) (p : s ∈ Y.all.sec ↑(a + y • 𝐡 - (a + x • 𝐡))) (q : t ∈ Y.all.sec ↑(a + z • 𝐡 - (a + y • 𝐡))) :
      f x z (t * s) ≤ f x y s ∧ f x z (t * s) ≤ f y z t ∧ f y z t + f x y s ≤ R.dim (a + y • 𝐡) + f x z (t * s) := by
    simp only [f, ← R.mul (g l) p q]
    exact ⟨Mx.rk_mul_le_right .., Mx.rk_mul_le_left .., by simpa only [R.mul_one q, R.one_mul p] using! rk_frobenius (R.act _ (a + z • 𝐡) t) (R.act (a + y • 𝐡) (a + y • 𝐡) 1) (R.act (a + x • 𝐡) _ s)⟩
  have low {s} (m : s ∈ Y.all.sec (δ • H.1)) (u : IsUnit s) : R.dim (a + (-δ) • 𝐡) ≤ f (-δ) 0 s + ε := by have := k s m u; rwa [show a + (-δ) • 𝐡 + δ • 𝐡 = a + (0 : ℝ) • 𝐡 by module] at this
  replace one : R.dim (a + (0 : ℝ) • 𝐡) ≤ f 0 (2 * δ) 1 + ε := by simp only [f]; rwa [zero_smul, add_zero]
  obtain ⟨⟨i₁, i₂⟩, j₁, j₂⟩ := And.intro i j
  have h₁ := mul (y := θ - δ) (by linarith) (sec (x := -δ) m (by linarith)) (o (y := 0) (by linarith))
  have h₂ := mul (y := 0) (by linarith) (o (x := -δ) (by linarith)) (o (y := 2 * δ) (by linarith))
  have h₃ := mul (y := θ - δ) (by linarith) (o (x := -δ) (by linarith)) (o (y := 2 * δ) (by linarith))
  have h₄ := mul (y := x + θ) (by linarith) (o (x := θ - δ) (by linarith)) (o (y := 2 * δ) (by linarith))
  have h₅ := mul (y := θ - δ) (by linarith) (sec (x := -δ) m (by linarith)) (o (y := x + θ) (by linarith))
  have h₆ := mul i₁ (o i₁) (sec m le_rfl)
  simp only [_root_.one_mul, _root_.mul_one] at h₁ h₂ h₃ h₄ h₅ h₆
  rw [add_assoc a, ← add_smul]
  change _ ≤ f x (x + θ) s + _
  linarith [h₁.1, h₂.2.2, h₃.2.1, h₄.1, h₅.2.2, h₆.2.1, low (Y.sec_le (smul_le_smul_of_nonneg_right j₂ big.nonneg) m) u, low (Y.all.one (big.smul (j₁.trans_le j₂)).nonneg) isUnit_one,
    le_of_abs_le (len x i), le_of_abs_le (len (θ - δ) ⟨by linarith, by linarith⟩), neg_le_of_abs_le (len (-δ) ⟨le_rfl, by linarith⟩)]

theorem Action.tendsto_dim {j : Y.C →ₒ K} (A : Action G j) (big : X.IsBig H) (g : G a) (p : 0 < ε) : ∀ᶠ x : ℝ in 𝓝 0, G (a + x • 𝐡) ∧ |A.R.dim (a + x • 𝐡) - A.R.dim a| ≤ ε := by
  have key {a} {θ : ℝ} (z : 0 < θ) (k : A.R.Kernels a (θ • 𝐡) ε) : A.R.dim a ≤ A.R.dim (a + θ • 𝐡) + ε :=
    have o := Y.all.one (big.smul z).nonneg; (k 1 o isUnit_one).trans (add_le_add (A.R.rk_le_right (mem_step (u := θ • 𝐡) o a)) le_rfl)
  rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT]
  refine ⟨⟨?_, ((A.upper g p).and self_mem_nhdsWithin).mono fun _ ⟨k, z⟩ => ⟨G.up g z, abs_le.2 ⟨by linarith [key z k.2], by linarith [k.1]⟩⟩⟩, by simp [g, p.le]⟩
  filter_upwards [(neg_zero (G := ℝ) ▸ tendsto_neg_nhdsLT (a := (0 : ℝ))).eventually (((A.lower g p).and (G.down g)).and self_mem_nhdsWithin)] with x ⟨⟨k, g⟩, z⟩
  have := key z k.2
  rw [sub_add_cancel] at this
  rw [show a + x • 𝐡 = Over.lower a (-x) by unfold Model.Over.lower; module]
  exact ⟨g, abs_le.2 ⟨by linarith [k.1], by linarith⟩⟩

namespace Conversion
variable [Consts Y.C K] (C : Conversion Y K)

abbrev copier : EvenSiteBaseChange Y :=
  letI c : Change Y.C Y.Fn C.Y'.C C.Y'.Fn := ((C.change.trans (.ultra _ _ late)).trans (.ultra _ _ late)).trans (.ultra _ _ late)
  ⟨C.Y', c, fun s => congrArg (C.Y'.embed <| UltraPower.diag late ·) (C.embed s), c.j.toRingHom, map_ev c.j, c.j.lies_iff.2⟩

def into : K →+* C.Y'.C := (MulSemiringAction.toRingHom 𝔖 _ (reorder * regroup⁻¹)).comp (C.values.comp (moveHom Prime.inward))

def outer : K →+* C.Y'.C := (MulSemiringAction.toRingHom 𝔖 _ (reorder * regroup⁻¹)).comp C.values

theorem outer_eq (x) : C.outer x = QuaternionForms.move (quarter.trans reorder.toEmbedding) (mk₃ fun _ => C.mean x) := by
  change (reorder * regroup⁻¹) • (mk₃ fun _ => regroup • QuaternionForms.move quarter (C.mean x) : C.Y'.C) = _
  rw [← Prime.move_move, move_eq reorder.toEmbedding (g := reorder) (Nominal.lies _) fun _ _ => rfl, mul_smul, smul_mk₃, move_mk₃]; simp

theorem lies_outer {x} (l : Lies (.range odd) x) : Lies (.range odd) (C.outer x) :=
  C.outer_eq x ▸ (lies_move _ (((UltraPower.diag late).comp (twice _)).lies_iff.2 (C.lies_mean l))).mono (by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; simp [reorder_apply])

theorem into_eq (x) : C.into x = QuaternionForms.move (quarter.trans reorder.toEmbedding) (mk₃ fun _ => C.mean (QuaternionForms.move Prime.inward x)) := C.outer_eq _

theorem isCopy_into : IsCopy C.copier.change.j C.into := by
  refine ⟨fun g x => ?_, fun c => ?_⟩
  · rw [into_eq, into_eq, Mean.smul_move (g := spare g) fun t => by obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp [reorder_apply], smul_mk₃]
    refine congrArg _ (congrArg _ (funext fun _ => (congrArg _ (Mean.smul_move (g := spare g) (fun t => ?_) _).symm).trans (C.isCopy.smul ..)))
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp
  · rw [into_eq, Mean.move_self (lies_ev _) (by simp), C.isCopy.const, show (mk₃ fun _ => ev (C.change.j c) : C.Y'.C) = ev (C.copier.change.j c) from (move_mk₃ ..).symm]
    exact Mean.move_self (lies_ev _) (by simp [reorder_apply])

end Conversion

structure StrongHallCondition {Z : X.Over} (χ : Change Y.C Y.Fn Z.C Z.Fn) (R : Rows Z.C G n Y.all.sec) (a v : Deg H) (ω : ℝ) : Prop where
  unit : R.Kernels a v ω
  large : ∀ᶠ ε in 𝓝[>] 0, ∀ ⦃ι : Type⦄ [Fintype ι] ⦃s : ι → Y.Ring⦄, NearlyFixed H ε s → (∀ i, s i ∈ Y.all.sec v) → ∀ (Ξ : Matrix (Fin (n a)) (Fin (n a)) Z.C) (c : ι → Z.C),
    Mx.rk (R.act a a 1 * Ξ.map od) * ‖Free.comb (C := Z.C) (χ.hom <| Y.fn <| s ·) c‖ ≤ Mx.rk ((∑ i, op (ev (c i)) • R.act a (a + v) (s i)) * Ξ.map od) + ω

theorem StrongHallCondition.hall {Z : X.Over} {χ} {R : Rows Z.C G n Y.all.sec} (k : StrongHallCondition χ R a v ε) : Robustness.Values.Hall R a v ε := ⟨k.unit, k.large.mono fun _ k ι _ s fixed Ξ Z Λ ρ m pos l => by
  obtain ⟨c, z, big⟩ := Free.exists_large (χ.hom <| Y.fn <| s ·) Z pos l
  nth_rw 1 [← Function.comp_def χ.hom, Set.range_comp, χ.excess _ (Set.finite_range _) Λ pos] at big
  exact ⟨c, z, (mul_le_mul_of_nonneg_left (by linarith) (Mx.rk_nonneg _)).trans (k fixed m Ξ c)⟩⟩

abbrev Conversion.χ [Consts Y.C K] (C : Conversion Y K) : Change Y.C Y.Fn C.Y'.C C.Y'.Fn := eachTerm (eachTerm C.extend)

theorem Cut.hall [Consts Y.C K] {A : Action G (emb Y.C K)} {k} {π : Piece K k} {R smul const upper lower} (h : Cut A π (moveHom Prime.inward) R) (C : Conversion Y K) [C.Fits A] (big : X.IsBig H)
    (W) (_ : Action.mk (j := emb Y.C K) A.n R smul const upper lower = W) (g : G a) (cv : IsConvex v.1) (old : R.Kernels a v ε) (new : (h.rows C big).Kernels a v r) (lt : r < ε) :
    StrongHallCondition C.χ (R.map C.into) a v ε := by
  let W : Action G (emb Y.C K) := ⟨A.n, R, smul, const, upper, lower⟩
  let δ := MulSemiringAction.toRingHom 𝔖 C.Y'.C (reorder * regroup⁻¹)
  have fix c : δ (ev c) = ev c := (mul_smul ..).trans ((congrArg _ (inv_smul_eq_iff.2 (regroup_smul c).1.symm)).trans (reorder_smul c).1)
  have one : ((h.rows C big).map δ).act a a 1 = (R.map C.into).act a a 1 := congrArg (Matrix.map · δ) (h.one C big le_rfl)
  refine ⟨fun s m u => by simpa only [Rows.dim, Rows.map_act, Action.rk_map] using old s m u, (W.eventually_steady (b := a + v) big (V := h.wide C big) (h.seq C big) g
    (by rwa [add_sub_cancel_left]) (sub_pos.2 lt)).mono fun _ steady ι _ s fixed m Ξ c => ?_⟩
  have large := Rows.Kernels.large (Y := C.Y') (N := (h.rows C big).map δ) (r := r) (fun s m u => by simpa only [Rows.dim, Rows.map_act, Action.rk_map] using new s m u) cv
    (fun c => by rw [Rows.map_act, h.const, Matrix.map_smul' δ _ _ δ.map_mul, fix]; rfl) (one ▸ (W.map C.isCopy_into).odd_one (R.one a)) Ξ (spread_mem C.extend C.extend_eq <| m ·) c
  simp only [fn_spread] at large
  rw [one] at large
  specialize steady fixed (fun i => mem_step (m i) a) fun i => ((diagonal fun _ => ev (c i)) * Ξ.map od : Matrix (Fin (A.n a)) _ _).map ((reorder * regroup⁻¹)⁻¹ • ·)
  have key (M : ι → Matrix (Fin (A.n (a + v))) (Fin (A.n a)) C.Y'.C) : Mx.rk (∑ i, M i * ((diagonal fun _ => ev (c i)) * Ξ.map od : Matrix (Fin (A.n a)) _ _).map ((reorder * regroup⁻¹)⁻¹ • ·)) =
      Mx.rk ((∑ i, op (ev (c i)) • (M i).map δ) * Ξ.map od) := (Action.rk_map δ _).symm.trans (congrArg _ (Matrix.ext fun _ _ => by
    simp only [map_apply, Matrix.sum_apply, Matrix.sum_mul, mul_apply (M := M _), diagonal_mul, map_sum, _root_.map_mul δ, show ∀ x, δ ((reorder * regroup⁻¹)⁻¹ • x) = x from smul_inv_smul _]
    simp [mul_apply, mul_assoc]))
  rw [key, key] at steady
  refine large.trans ?_
  simp only [Rows.map_act, h.terms C big (mem_step (m _) a)]
  simp only [show ∀ i, (h.wide C big).act a (a + v) (Y.steady (s i)) = _ from fun i => h.steady C big (mem_step (m i) a)] at steady
  exact (add_le_add steady le_rfl).trans_eq ((add_assoc ..).trans (congrArg _ (sub_add_cancel ..)))

end FormsAsCovers.Summit.Weak
