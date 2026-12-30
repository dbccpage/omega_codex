import Gln.GaussianModel.SteinbergForms.Minors.Graph.DiagonalNorm

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half Finset Polynomial
open ExteriorAlgebra (algebraMapInv)
open scoped NNReal MatrixGroups

variable [Datum] {ι : Type} (e : Bool → ι × Fin 2) (h : Bool → SL(m + 1, ℚ_[ℓ])) {M : Mesh (ι × Fin 2) (Fin (m + 1))}

def couple (s : Bool) (z : ι → Hs₂) : Hs m := h s • z (e s).1 (e s).2

@[simp] theorem couple_smul (γ : SL(m + 1, ℚ_[ℓ])) (s z) : couple e (γ • h) s z = γ • couple e h s z := mul_smul ..

abbrev moved (δ : ι → Γ) (s : Bool) : SL(m + 1, ℚ_[ℓ]) := h s * (mats δ (e s))⁻¹

variable [Fintype ι]

theorem isFn_couple (s) : IsFn ⊥ (couple e h s) := SteinbergForms.Hs.isFn_sl_smul (isFn_half _) _

theorem tame_couple (s R) : Tame (ratioLogs _ R) (couple e h s ·.1) := tame_of_isFn (isFn_couple e h s) R

theorem trop_side : Trop fun z => side (couple e h true z) (couple e h false z) true lastRow :=
  .of_isLogPiecewiseLinear fun R => (tame_couple e h _ R).side (tame_couple e h _ R) _ lastRow_ne_zero

theorem trop_root (i) : Trop fun z => root (joint (couple e h true z) (couple e h false z)) i :=
  .of_isLogPiecewiseLinear fun R => (tame_couple e h _ R).root (tame_couple e h _ R) i

def hyperplane (j : ι × Fin 2) : canonicalLineAlgebra ι := (m + 1 : ℝ)⁻¹ • ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩

namespace Germ
variable (o : Germ ι)

def sideCl : o.R := o.cl fun z => side (couple e h true z) (couple e h false z) true lastRow

def rootCl (i : Fin (m + 1)) : o.R := o.cl fun z => root (joint (couple e h true z) (couple e h false z)) i

def chern : o.R[X] := cutoff e h o.corner • (#(choices e h o.corner) : ℝ)⁻¹ •
  ∑ c ∈ choices e h o.corner, ∏ i : Fin m, (X + C (o.sideCl e h - o.rootCl e (c.rep false • h) i.castSucc))

variable {e h o}

theorem sideCl_smul (γ : SL(m + 1, ℚ_[ℓ])) : o.sideCl e (γ • h) = o.sideCl e h :=
  (trop_side ..).has.eq_of_unit (trop_side ..).has (isUnitFn_form (isFn_couple e h true) (vecMul_ne_zero lastRow_ne_zero γ)) fun z _ => by
    simp only [couple_smul, side_smul]; simp [side, size, mul_div_assoc]

theorem sameAt_moved (δ : o.stab) : SameAt e (moved e h δ) h (.corner o.corner) := fun s => by
  simpa [ends, mul_smul] using spread_of_faceStabiliser (δ⁻¹).2 (e s)

theorem spread_couple {z} (k : z ∈ o.star) (s) : spread (ends e h (.corner o.corner) s) (couple e h s z) ≤ ℓ :=
  (SteinbergForms.Lam.spread_sl_smul ..).trans_le (le_of_lt (k _ _))

theorem mem_lin (fits : M.Fits e) (r : ∀ s, ends e h (.corner o.corner) s ∈ region _ (reach m)) :
    (fun δ => sideAt e (moved e h δ.1) true, o.sideCl e h) ∈ o.lin M ∧ ∀ i, (fun δ => rootAt e (moved e h δ.1) i, o.rootCl e h i) ∈ o.lin M := by
  have t (h : Bool → SL(m + 1, ℚ_[ℓ])) (s) : Tame (coords _ _) (ends e h · s) := (tame_pt _).smul (h s).toGL
  have l (δ : o.stab) := fits (moved e h δ) fun p s => by
    simpa using region_near (γ := 1) (spread_ends e (moved e h δ) (.corner o.corner) p s) (by simpa using (SteinbergForms.Lam.mem_region_congr (sameAt_moved δ s)).2 (r s))
  exact ⟨⟨fun δ => ⟨((t _ true).side (t _ false) _ lastRow_ne_zero).2, (l δ).1 _⟩, _, (trop_side e h).has.congr fun z _ => (rpow_lb ((trop_side e h).1 z)).symm,
      fun δ z p a => congr(lb ($(side_congr (a.size (h true) (e true)) (a.size (h false) (e false))) _ _))⟩,
    fun i => ⟨fun δ => ⟨((t _ true).root (t _ false) i).2, (l δ).2 i⟩, _, (trop_root e h i).has.congr fun z _ => (rpow_lb ((trop_root e h i).1 z)).symm,
      fun δ z p a => congr(lb (root $(joint_congr (a.size (h true) (e true)) (a.size (h false) (e false))) i))⟩⟩

theorem chern_mem (fits : M.Fits e) : (fun δ p => algebraMapInv (diagonal e (moved e h δ.1) p [o.corner]), (o.chern e h).eval 0) ∈ o.deg M m := by
  have l {c} (g : c ∈ choices e h o.corner) (t) := mem_lin (o := o) (h := c.rep t • h) fits fun s => by cases s <;> simp [(mem_flags.1 g).mem]
  convert Submodule.smul_mem _ (cutoff e h o.corner) (Submodule.smul_mem _ (#(choices e h o.corner) : ℝ)⁻¹ (sum_mem fun c g =>
    prod_mem_pow (s := univ) fun (i : Fin m) _ => Submodule.subset_span (R := ℝ) (sub_mem (l g true).1 ((l g false).2 i.castSucc)))) using 1
  · simp [deg]
  ext δ p
  · have a : cutoff e (moved e h δ) o.corner = cutoff e h o.corner := by simp only [cutoff, (sameAt_moved δ).ratio]
    have b : choices e (moved e h δ) o.corner = choices e h o.corner := flags_congr (sameAt_moved δ _) (sameAt_moved δ _)
    have c (γ : SL(m + 1, ℚ_[ℓ])) : γ • moved e h δ = moved e (γ • h) δ := funext fun _ => (mul_assoc ..).symm
    simp only [diagonal_single, ExteriorAlgebra.algebraMap_leftInverse _ _, a, b, c]; simp [Prod.fst_sum, Prod.fst_prod]
  · simp [chern, Prod.snd_sum, Prod.snd_prod, eval_finsetSum, eval_prod, sideCl_smul]

variable {ε : (ι → Hs₂) → ℝ≥0} (le : ∀ z, logGap (couple e h true z) (couple e h false z) ≤ ε z)

include le in
theorem chern_vanishing {E} (has : ∀ {ρ}, Alike ε ρ → o.Has E ρ (o.cl ρ)) (self : Alike ε ε) :
    (o.chern e h).eval (-o.cl ε) ∈ o.vanishing {z | logGap (couple e h true z) (couple e h false z) = ε z} := by
  simp only [chern, eval_smul, eval_finsetSum]
  refine Submodule.smul_of_tower_mem _ _ (Submodule.smul_of_tower_mem _ _ (sum_mem fun c g => ?_))
  have low (z) (s : z ∈ o.star) := (mem_flags.1 g).joint_false (spread_couple s _) (spread_couple s _)
  have gap (z) := logGap_sl_smul (c.rep false) (couple e h true z) (couple e h false z)
  rw [← sideCl_smul (c.rep false)]
  simp only [← couple_smul] at low gap
  generalize c.rep false • h = k at low gap
  simp only [← gap] at le ⊢
  obtain ⟨⟨_, p⟩, _, q⟩ := And.intro (tame_couple e k true 2).1 (tame_couple e k false 2).1
  have fn (s a) := SteinbergForms.Hs.isFn_form (isFn_couple e k s) a
  have cl := (Has.div (ρ := ε * (fun z => side (couple e k true z) (couple e k false z) true lastRow)⁻¹)
    ((has self).congr fun z _ => (inv_mul_cancel_right₀ ((trop_side e k).1 z).ne' _).symm) (trop_side e k).has).cl
  convert Ideal.mul_mem_left _ (∏ _ : Fin m, -1) (grothendieck has (s := fun z => (couple e k true z).form - (couple e k false z).form)
    (A := {z | logGap (couple e k true z) (couple e k false z) = ε z})
    (fun z s => isNorm_joint (le_sup_of_le_left (p ⟨z, o.star_subset s⟩)) (le_sup_of_le_right (q ⟨z, o.star_subset s⟩)))
    (fun _ n => .of_isLogPiecewiseLinear fun R => (tame_couple e k _ R).joint (tame_couple e k _ R) n) (trop_root e k) (fun a => (fn _ a).sub (fn _ a))
    (fun a R => ⟨.of_nef ((fn _ a).sub (fn _ a)).nefOn, ?_⟩) (by simp) (self.mul (trop_side e k).inv) fun z s t => by
      simpa [t.out] using! hasNorm_sub (low z s)) using 1
  · rw [cl, eval_prod, ← prod_mul_distrib]; exact prod_congr rfl fun _ _ => by simp [sideCl, rootCl]; ring
  refine .trans (.of_le fun z => ?_) (mul_one ε ▸ (self.2 R).mul (Ratio.of_nef ((fn true a).nefOn.sup (fn false a).nefOn)).dom)
  simp only [Pi.mul_apply, Pi.sup_apply, LinearMap.sub_apply]; grw [← le]
  obtain l | l := (logGap_le_one (couple e k true z) (couple e k false z)).eq_or_lt
  · grw [l, one_mul, sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg]
  · grw [(logGap_le_iff l).1 le_rfl, ← le_sup_right]

end Germ

def IsTangent (j : ι × Fin 2) (Q : (Poly ι)[X]) : Prop := ∀ (o : Germ ι) (β : SL(m + 1, ℚ_[ℓ])), β • SteinbergForms.Hs.corner (o.corner j) ∈ region _ (reach m) →
  Q.map o.res = ∏ i : Fin m, (X + C (o.res (hyperplane j) - o.rootCl (fun _ => j) (fun _ => β) i.castSucc))

theorem exists_isTangent (j : ι × Fin 2) (fits : M.Fits fun _ => j) :
    ∃ Q, IsTangent j Q ∧ Q.map (Ideal.Quotient.mk (verticalIdeal ι)) = (X + C (Ideal.Quotient.mk _ (hyperplane j).1)) ^ (m + 1) /ₘ X := by
  choose w v l using fun i => exists_of_linear ((fits 1 fun p _ => region_mono (Nat.le_add_left 1 _) (by simpa [ends] using (SteinbergForms.Hs.over_pt _).mem_region)).2 i)
  refine ⟨(∏ i, (X + C ((hyperplane j).1 - w i))) /ₘ X, fun o β r => ?_, by
    simp [map_divByMonic _ monic_X, Polynomial.map_prod, Ideal.Quotient.eq_zero_iff_mem.2 (v _)]⟩
  have e := o.prod_roots (fun i => neg_mem (l i o)) (fun i => neg_mem (o.lin_le ((o.mem_lin (h := fun _ => β) fits fun _ => r).2 i))) fun γ p => by
    obtain ⟨π, k⟩ := (isNorm_size le_rfl).exists_perm _ (isNorm_size le_rfl) (size_smul (β * (mats γ.1 j)⁻¹) (SteinbergForms.Hs.pt (p j)))
    exact ⟨π, fun i => (k i).elim fun _ e => by simpa [rootAt, ends, neg_add_eq_sub] using exists_int_lb ((isNorm_size le_rfl).root_pos _) e⟩
  replace e := congr(($e).comp (X + C (o.res (hyperplane j))))
  simp only [Polynomial.prod_comp, add_comp, X_comp, C_comp, Prod.snd_neg, add_assoc, ← C_add, ← sub_eq_add_neg] at e
  simp only [map_divByMonic _ monic_X, Polynomial.map_prod, Polynomial.map_add, map_X, map_C, RingHom.coe_coe, map_sub o.res, e]
  rw [Fin.prod_univ_castSucc, show o.rootCl _ _ (.last m) = o.res (hyperplane j) by simp [Germ.rootCl, couple, root_last, o.cl_size, hyperplane],
    sub_self, C_0, add_zero, mul_comm, mul_divByMonic_cancel_left _ monic_X]

theorem IsTangent.map_eq {e h Q} (t : IsTangent (e false) Q) (o : Germ ι) {A} (near : ∀ z ∈ A, logGap (couple e h true z) (couple e h false z) < 1) :
    (o.chern e h).map (Ideal.Quotient.mk (o.vanishing A)) = (Q.map (o.res : _ →+* o.R)).map (Ideal.Quotient.mk _) := by
  replace near (γ : SL(m + 1, ℚ_[ℓ])) (z a) : size (couple e (γ • h) true z) = size (couple e (γ • h) false z) :=
    size_congr (by simpa using spread_of_logGap (near z a))
  have one := near 1
  rw [one_smul] at one
  by_cases l : ratioAt e h (.corner o.corner) ≤ ℓ ^ 12
  swap
  · have := Ideal.Quotient.subsingleton_iff.2 <| o.vanishing_eq_top (A := A) fun z s a => l <| by
      grw [ratioAt, ratio_near (o.spread_couple s _) (o.spread_couple s _), (ratio_le_iff (K := 1)).2 (by simp [one z a]), mul_one]
      exact pow_le_pow_right₀ one_lt_ell.le (by omega)
    exact Subsingleton.elim ..
  have n : (choices e h o.corner).Nonempty := flags_nonempty (l.trans (pow_le_pow_right₀ one_lt_ell.le (by omega)))
  have same {ρ τ} (a : Trop ρ) (b : Trop τ) (e : ∀ z ∈ A, ρ z = τ z) : Ideal.Quotient.mk (o.vanishing A) (o.cl ρ) = o.cl τ :=
    Ideal.Quotient.eq.2 (o.sub_vanishing (fun {ρ} k => Trop.has ⟨fun z => by
      obtain ⟨R, l⟩ := pow_unbounded_of_one_lt (height z) one_lt_ell
      obtain ⟨C, c⟩ := k.2 R
      exact pos_of_mul_pos_right (one_pos.trans_le (c z (mem_region_iff_height.2 l.le))) zero_le, fun R => (k.1 R).1⟩) a.alike b.alike fun z _ => e z)
  show mapAlgHom (Ideal.Quotient.mkₐ ℝ _) _ = _
  rw [Germ.chern, map_smul, map_smul, map_sum, sum_congr rfl (g := fun _ => (Q.map (o.res : _ →+* o.R)).map (Ideal.Quotient.mk _)) fun c g => ?_]
  · simp [cutoff, l, ← Nat.cast_smul_eq_nsmul ℝ, -nsmul_eq_mul, n.ne_empty]
  have a := same (trop_side e h) (trop_size (isFn_couple e h false) lastRow_ne_zero) fun z a => by rw [side_congr (one z a) rfl, side_self]
  have b (i) := same (trop_root e (c.rep false • h) i) (trop_root (fun _ => e false) (fun _ => c.rep false * h false) i) fun z a => by
    rw [joint_congr (near _ z a) rfl]; rfl
  rw [t o (c.rep false * h false) (by rw [mul_smul]; exact ((mem_flags.1 g).mem false).2)]
  simp [Polynomial.map_prod, Germ.sideCl, Germ.rootCl, a, b, -couple_smul, -joint_self]
  simp [couple, o.cl_size, hyperplane]

end SteinbergForms.Minors
