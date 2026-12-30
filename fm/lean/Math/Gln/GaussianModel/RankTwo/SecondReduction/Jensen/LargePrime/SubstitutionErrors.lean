import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.WideFrameValues
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.SmallOrderOperators

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Frobenius Legs.Exact Polynomial Filter Topology
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker Matrix

variable {τ : Scale} (Q Z : Width τ) (R : τ → ℕ → ℕ → Prop) (e : ℕ)

open Classical in
def differ (n) : Matrix (Fin (Q n) × Fin (Z n)) (Fin (Q n) × Fin (Z n)) Fld :=
  .of fun p q => if p.1 + e * (p.2.1 - q.2) = q.1 ∧ R n p.2 q.2 then q.1.1.choose (p.2.1 - q.2) else 0

structure Order (ε : ℝ) : Prop where
  le_one : e ≤ 1
  refl (n) (u : Fin (Z n)) : R n u u
  le (n) (u v : Fin (Z n)) : R n u v → v ≤ u ∧ u.1 - v ≤ (Width.N τ).len ε n

variable {Q Z R e} {ε : ℝ}

theorem admissible_differ [Q.Linear] : Adic.Admissible (differ Q Z R e) := by
  classical
  have := Digits.int (x := fun n (p q : Fin (Q n) × Fin (Z n)) => q.1.1.choose (p.2.1 - q.2)) two_pos (Width.Linear.short (Q := Q)) <|
    .of_forall fun n p q => mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos q.1.2.le)
  exact Digits.ite (by simpa using this)

theorem Order.injective (h : Order Z R e ε) (n x) (z : (differ Q Z R e n).map datum.emb *ᵥ x = 0) : x = 0 := by
  ext ⟨k, s⟩
  induction s using WellFoundedLT.induction generalizing k with | ind s ih => ?_
  rw [← z, Matrix.mulVec, dotProduct, Fintype.sum_eq_single (k, s) fun q ne => ?_]; simp [differ, h.refl]
  rw [Matrix.map_apply, differ, Matrix.of_apply]; split; swap; simp
  obtain ⟨eq, r⟩ := ‹_ ∧ _›
  obtain lt | rfl := (h.le n _ _ r).1.lt_or_eq
  exacts [mul_eq_zero_of_right _ (ih _ lt _), (ne (Prod.ext (Fin.ext (by simpa using eq.symm)) rfl)).elim]

theorem part_widen {m : ℕ} (a : ∀ i : τ, Matrix _ _ Qbar) (k l i u v) :
    ((Space.monomials Q (Fin m)).widen Z).part ((Space.monomials Q (Fin m)).widen Z) a k l i (finProdFinEquiv u) (finProdFinEquiv v) =
      a i (finProdFinEquiv (Finite.equivFin _ k, u.1), u.2) (finProdFinEquiv (Finite.equivFin _ l, v.1), v.2) := by
  have iff (k u x) : (k, finProdFinEquiv u) = ((Space.monomials Q (Fin m)).widen Z).emb i x ↔ (finProdFinEquiv (Finite.equivFin _ k, u.1), u.2) = x := by
    obtain ⟨x, z⟩ := x; obtain ⟨x, rfl⟩ := finProdFinEquiv.surjective x
    refine Prod.ext_iff.trans ((and_congr_right' finProdFinEquiv.apply_eq_iff_eq).trans ?_)
    simp [Space.widen, Space.monomials, Prod.ext_iff, Equiv.eq_symm_apply, and_assoc, -finProdFinEquiv_symm_apply]
  simp only [Space.part, Matrix.of_apply]
  refine (Fintype.sum_eq_single _ fun x n => Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => n ((iff ..).1 h.1).symm).trans <|
    (Fintype.sum_eq_single _ fun x n => ite_eq_right fun h => n ((iff ..).1 h.2).symm).trans (ite_eq_left ⟨(iff ..).2 rfl, (iff ..).2 rfl⟩)

theorem opers_apply {L : Lin} {P} {m : ℕ} (ℬ : Acts (Q.mul Z) P L) {T} (b : Fin m → Fin m → ∀ i, Matrix (Fin (Q i) × Fin (Z i)) (Fin (Q i) × Fin (Z i)) Qbar)
    (h : ∀ k l i u v, b k l i u v = (T i (u.2.1, v.2.1) (X ^ (v.1 + Q i * Finite.equivFin _ l) : Qbar[X]) : Qbar[X]).coeff (u.1 + Q i * Finite.equivFin _ k)) (y k) :
    ℬ.opers _ _ T y k = ∑ l, ℬ.act (fun i => (b k l i).reindex finProdFinEquiv finProdFinEquiv) (fun _ => y l) () := by
  rw [Acts.opers, Acts.op_apply]
  refine Finset.sum_congr rfl fun l _ => congrArg (fun a => ℬ.act a (fun _ => y l) ()) (funext fun i => (Equiv.symm_apply_eq _).1 (Matrix.ext fun u v => ?_))
  exact (part_widen _ k l i u v).trans (h ..).symm

variable {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Points.Far W} [F.Principal] [Countable F.I] [Q.Linear] {C : Frame W Q} {Ψ : Frame W Z}

theorem Order.injective_val (h : Order Z R e ε) {d f} (v : Val F (fun _ => act W (C.chart.tens Ψ.chart d) (differ Q Z R e)) f) : Function.Injective f := by
  obtain ⟨G, -, eq, -⟩ := Points.Far.exists_tens C Ψ d
  obtain ⟨𝒜, l, -⟩ := F.exists_isLimit (F.width (Q.mul Z)).poly (fun _ => G) fun _ => rfl
  have adm : Entries Adm fun n => ((differ Q Z R e n).map datum.emb).reindex finProdFinEquiv finProdFinEquiv :=
    (Entries.of_admissible datum.emb admissible_differ).submatrix ..
  have rank := l.rk_injective (.block (Q.mul Z)) (.block (Q.mul Z)) adm fun n (x : Fin (Q n * Z n) → Qbar) z => by
    change ((differ Q Z R e n).map datum.emb).submatrix finProdFinEquiv.symm finProdFinEquiv.symm *ᵥ x = 0 at z
    rw [Matrix.submatrix_mulVec_equiv] at z
    exact finProdFinEquiv.surjective.injective_comp_right (h.injective (Q := Q) n (x ∘ finProdFinEquiv) (funext fun u => by simpa using congrFun z (finProdFinEquiv u)))
  erw [Acts.op_block, Acts.sub_block, ← v.unique ((congrArg _ (l.graph_act_eq_lim_const adm).symm).trans ((Points.Far.old 𝒜).red_act adm))
    (.of_forall fun _ => (eq admissible_differ).symm)] at rank
  exact f.injective_iff.2 (eq_of_le_of_rk_le bot_le (by have := f.rk_ker_add_range; simp only [rk_top, rk_bot] at *; linarith)).symm

variable {P : F.Polys} {m : ℕ} [NeZero m] (w : Wide P.frame m C)

theorem Order.exists_differential (h : Order Z R e ε) : ∃ T : Orbits.Differential F.low F.Integral ε,
    ∀ (i : F.scale) p q, datum.emb (differ Q Z R e i.2 p q) = (T.entry i (p.2, q.2) (X ^ q.1.rev.1)).coeff p.1.rev := by
  classical
  have short : Short fun i : F.scale => Q i.2 - 1 := (Width.Linear.short (Q := F.width Q)).mono (.of_forall fun _ => Nat.sub_le ..)
  refine ⟨⟨fun i j => e * min (j.1 - j.2) (F.low.len ε i), fun i j => if R i.2 j.1 j.2 then Orbits.binomial (Q i.2 - 1) (min (j.1 - j.2) (F.low.len ε i)) else 0,
    .of_forall fun i j => ⟨by grw [h.le_one]; simp, by split; exacts [(Orbits.natDegree_binomial_le ..).trans (min_le_right ..), by simp]⟩, fun j k a s s' => ?_⟩, ?_⟩
  · simp only [apply_ite (eval _), eval_zero]
    exact SumClosed.ite (fun _ => Orbits.binomial_mem short ((F.low.short_len ε).mono (by simp)) s s') fun _ => SumClosed.zero
  rintro i ⟨⟨k, hk⟩, s⟩ ⟨⟨n, hn⟩, t⟩
  have v := Orbits.eval_binomial (F := Qbar) (Q i.2 - 1) (s.1 - t) (Q i.2 - (n + 1)) 0
  rw [Nat.cast_zero, sub_zero, ite_eq_left (by omega), show Q i.2 - 1 + 0 - (Q i.2 - (n + 1)) = n by omega] at v
  by_cases r : R i.2 s t <;> simp only [differ, Matrix.of_apply, Orbits.Differential.entry, r, Fin.val_rev, ite_true, and_true]; swap; simp
  rw [min_eq_left (show _ ≤ F.low.len ε i from (h.le _ _ _ r).2), Orbits.euler_X_pow, mul_left_comm, ← pow_add, coeff_C_mul_X_pow, v]
  split_ifs <;> first | omega | simp

theorem Order.dist_le [Z.Linear] (h : Order Z R e ε) {d f} (v : Val F (fun _ => act W (C.chart.tens Ψ.chart d) (differ Q Z R e)) f) {l : Fld} (ne : l ≠ 0) {J}
    (off : On Ψ.sitesᶜ ((w.far F).preimage J)) :
    dist (f.image ((w.far F).preimage ((P.low.res.affine _ (datum.emb l) 0).preimage J))) ((w.far F).preimage ((P.low.res.affine _ (datum.emb l) 0).preimage J)) ≤
      2 * exc (f.image ((w.far F).preimage J)) ((w.far F).preimage J) := by
  have rev : Low (Q := Q) fun _ u => u.rev := low_fin _
  have low : Low (Q := Z) fun _ u => e * u.rev := ⟨Z, Width.Linear.short, fun _ u => by dsimp only; grw [h.le_one, one_mul, u.rev.2.le]⟩
  obtain ⟨u, a, -⟩ := exists_unit F C rev (isUnitAt_const F ne)
  obtain ⟨z, b, fix⟩ := exists_unit F Ψ low (isUnitAt_const F ne)
  have comm : (z * u).1 * f = f * (z * u).1 := ((b.mul a).mul v).unique (v.mul (b.mul a)) <| .of_forall fun _ => by
    have adm := (rev.admissible l).kronecker (low.admissible l)
    rw [show powers Ψ _ l * powers C _ l = act W (C.chart.tens Ψ.chart d) _ from
      (commute_of_on (on_chart _ (low.admissible l)) (on_chart _ (rev.admissible l)) (Finset.disjoint_coe.2 d.symm)).trans
        ((W.wide datum.emb).act_tens _ _ d (rev.admissible l) (low.admissible l)).symm, ← op_mul _ _ adm admissible_differ, ← op_mul _ _ admissible_differ adm]
    congr! 2 with n; ext p q
    simp only [Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, differ, Matrix.of_apply, ← pow_add, Fin.val_rev]
    split; swap; simp
    obtain ⟨eq, r⟩ := ‹_ ∧ _›
    have := (h.le n _ _ r).1; have := h.le_one
    rw [mul_comm]; congr 2; interval_cases e <;> omega
  simp only [Acts.affine, map_zero, add_zero, ← w.preimage_dilate (isUnitAt_const F ne) a]
  generalize (w.far F).preimage J = Y at off
  rw [show u.1.preimage Y = (z * u).1.preimage Y by simp [Lin.Map.mul_eq_comp, fix Y off]]; generalize z * u = u at comm
  have : f.image (u.1.preimage Y) ≤ u.1.preimage (f.image Y) := Lin.Map.image_le_iff.2 fun x m => by
    rw [Lin.Map.mem_preimage, Lin.Map.mem_preimage, ← Lin.Map.mul_apply, comm]; exact Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_preimage.1 m, rfl⟩
  rw [dist_eq_excess_add_excess, excess_swap₂ (f.image _) (u.1.preimage Y), f.rk_image_eq _ (h.injective_val v)]
  linarith [(excess_mono₃ this le_rfl).trans (u.1.excess_preimage_le₄ _ Y)]

set_option maxHeartbeats 400000 in
theorem eventually_error {x : Orbits.Row ℕ P.low} {β : Type} {A : β → Adele → ℕ → F.K.Sub Unit} {σ b η} (circles : x.Circles A σ b) (pos : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {C : Frame W Q} (w : Wide P.frame m C) {Z : Width τ} [Z.Linear] (Ψ : Frame W Z) {R e} (d), Order Z R e ε → (∀ y θ k, On Ψ.sitesᶜ (A y θ k)) →
      ∃ g : F.K.Res.Map (Fin m) (Fin m), (∀ y, ∫ θ in Adele.cell 1, exc (g.image (x.jets _ (A y θ) m)) (x.jets _ (A y θ) m) ≤ η) ∧
        ∀ J (l : Fld), l ≠ 0 → On Ψ.sitesᶜ J → dist ((ValuedField.red (F.limit.lim fun _ => (act W (C.chart.tens Ψ.chart d) (differ Q Z R e)).graph)).relImage
          ((w.far F).preimage ((P.low.res.affine _ (datum.emb l) 0).preimage J))) ((w.far F).preimage ((P.low.res.affine _ (datum.emb l) 0).preimage J)) ≤ 2 * exc (g.image J) J := by
  filter_upwards [circles.eventually_differential m.cast_nonneg pos] with ε small C w Z _ Ψ R e d h off
  obtain ⟨dD, d'⟩ : Disjoint w.digits.sites Ψ.chart.sites ∧ Disjoint P.frame.chart.sites Ψ.chart.sites := by simpa [w.chart] using d
  obtain ⟨𝒜, l, -⟩ := F.exists_isLimit (F.width Z).poly (fun _ => Ψ) fun _ => rfl
  obtain ⟨ℬ, sites, ⟨wide, -⟩, -, eq⟩ := P.isLimit_low.exists_product l d'
  obtain ⟨T, entry⟩ := h.exists_differential (Q := Q) (F := F)
  let B (k l : Fin m) (i : τ) : Matrix (Fin (Width.N τ i) × Fin (Z i)) (Fin (Width.N τ i) × Fin (Z i)) Fld :=
    (differ Q Z R e i).submatrix (fun u => ((index w.width i).symm (k, u.1), u.2)) fun u => ((index w.width i).symm (l, u.1), u.2)
  have sum := opers_apply ℬ.res (T := T.entry) (fun k l (i : F.scale) => (B k l i.2).map datum.emb)
    fun k l i u v => (entry i ((index w.width i.2).symm (k, u.1), u.2) ((index w.width i.2).symm (l, v.1), v.2)).trans
      (congrArg₂ (fun a b : ℕ => (T.entry i (u.2, v.2) (X ^ a)).coeff b) (val_index w.width i.2 l v.1) (val_index w.width i.2 k u.1))
  obtain ⟨f, v, comm⟩ := w.exists_intertwined (F := F) (fun _ => d) (fun _ => d') (fun _ => admissible_differ (Q := Q) (Z := Z) (R := R) (e := e))
    (e := fun k l => ℬ.res.act fun i => ((B k l i.2).map datum.emb).reindex finProdFinEquiv finProdFinEquiv)
    (g := ℬ.res.opers (Fin m) (Fin m) T.entry) (fun k l => (eq (a := B k l) (admissible_differ.submatrix ..)).symm) sum
  refine ⟨ℬ.res.opers _ _ T.entry, fun y => le_of_eq_of_le (by simp only [zero_add]) (small (κ := Fin m) ℬ T (by simp) wide y (fun θ k => ?_) 0), fun J l ne o => ?_⟩
  · rw [sites, Set.compl_union, P.sites_frame]; exact On.inter ((circles.circle y).on θ k) (off ..)
  rw [v]
  refine (h.dist_le w v ne (Class.relPreimage _ (On.compl (w.splits_far F).lies (Finset.disjoint_coe.2 dD.symm)) o)).trans ?_
  grw [← (w.far F).excess_preimage_le₄]; gcongr 2
  rw [← Lin.Map.image_le_iff, ← Lin.Map.image_comp, comm, Lin.Map.image_comp]; exact Lin.Map.image_mono _ (Lin.Map.image_le_iff.2 le_rfl)

end RankTwoForms.Integers.Jensen.Far
