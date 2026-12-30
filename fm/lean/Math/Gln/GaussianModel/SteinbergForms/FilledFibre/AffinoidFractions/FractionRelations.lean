import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.FractionConstruction

noncomputable section
namespace SteinbergForms.Filling.Stage.FractionConstructionData
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {p q u v w : Bop K} {θ τ ε δ η ζ μ : ℝ} {S Z : Set Site} {X α : Type} [Fintype α] {J t : X → Bop K}
  {g : Equiv.Perm Site} (κ : FractionConstructionData S Z g J t μ δ ε)

include κ in
theorem jets_frame (x) : J x * t x = t x := by simpa [← smul_mul'] using κ.plain.mul_frame x

theorem exists_kill (a : α → Bop K) : ∃ k : Bop K, Deep 0 k ∧ (1 - k).rank ≤ ∑ i, (a i).rank ∧ ∀ i, a i * k = 0 := by
  classical
  suffices ∀ s : Finset α, ∃ k : Bop K, Deep 0 k ∧ (1 - k).rank ≤ ∑ i ∈ s, (a i).rank ∧ ∀ i ∈ s, a i * k = 0 by simpa using this .univ
  refine Finset.induction ⟨1, .one, by simp⟩ fun i s n ⟨k, d, r, z⟩ => ?_
  obtain ⟨e, p, x, y⟩ := (a i * k).exists_right_proj
  refine ⟨k * (1 - e), d.mul (Deep.one.sub p.deep), ?_, by simp +contextual [← mul_assoc, mul_sub, z, x, y]⟩
  grw [show 1 - k * (1 - e) = k * e + (1 - k) by noncomm_ring, rank_add_le, rank_mul_le_right, r, Finset.sum_insert n, ← rank_mul_le_left (a i) k]
  linarith

theorem detects {π : α → Bop K} {pt : α → X} {s m : X → Bop K} {R : X → ℝ → Bop K → Bop K → Prop} (rel : ∀ x, IsRel S (R x)) (o : Blocks S π) (oq : q.On S)
    (op : p.On S) (pe : 0 ≤ ε) (ov : v.On Sᶜ) (dv : Deep 0 v) (os : ∀ x, (s x).On Zᶜ) (js : ∀ x, J x * s x = s x) (om : ∀ x, (m x).On Zᶜ)
    (r : ∀ x, (J x - m x * J x).rank ≤ ζ * μ)
    (h : ∀ u w, Deep 0 u → Deep 0 w → Deep θ (mix π (fun j => g • s (pt j)) * q * u - mix π (fun j => g • t (pt j)) * p * w) →
      ∀ x, R x (τ + δ) (g • (m x * s x) * u) (g • (m x * t x) * w)) (du : Deep 0 u) (dw : Deep 0 w)
    (H : Small θ η ((mix π fun j => κ.frac v (pt j) (s (pt j))) * q * u - p * w)) : ∃ k : Bop K, Deep 0 k ∧ (1 - k).rank ≤ η + ε * (∑ j, π j).rank ∧
      ∀ x, ∃ e : Bop K, e.On Sᶜ ∧ Deep 0 e ∧ (1 - e).rank ≤ 2 * ζ + ε ∧ R x τ (e * (κ.frac v x (s x) * (u * k))) (e * (w * k)) := by
  have sub := κ.disjoint.subset_compl_left; have ot (x) := κ.off (κ.on_frame x); have oJ (x) := κ.off (κ.on_jets x)
  have oc {a : Bop K} (o : a.On Zᶜ) := κ.off_cut.mul (κ.off_copy o)
  let C := κ.copies; let T (x) := κ.cut * g • t x * κ.small.gen; let y := v * (κ.cut * κ.unit); let n (x) := κ.cut * g • s x * y
  have og := κ.small.on_gen.mono sub; have oT (x) : (T x).On Sᶜ := (oc (ot x)).mul og
  have oy : y.On Sᶜ := ov.mul (κ.small.on_unit.mono sub); have ow (i) : (C.w i).On Sᶜ := (κ.on_copies i).2.mono sub
  let E := mix π fun j => (κ.cut * g • J (pt j) - T (pt j) * κ.small.inv (pt j)) * n (pt j)
  have rE : E.rank ≤ (∑ j, π j).rank * (ε * (κ.cut * κ.unit).rank) :=
    o.rank_le (fun j => ((oc (oJ _)).sub ((oT _).mul ((κ.small.on_inv _).mono sub))).mul ((oc (os _)).mul oy)) fun j => (rank_mul_le_left ..).trans (κ.small.right _)
  obtain ⟨z, dz, rz⟩ := H
  obtain ⟨k, dk, rk, kill⟩ : ∃ k : Bop K, Deep 0 k ∧ (1 - k).rank ≤ ∑ i : Option (Fin κ.size), (i.elim z (E * C.w · * q * u)).rank ∧
      ∀ i : Option (Fin κ.size), i.elim z (E * C.w · * q * u) * k = 0 := exists_kill _
  refine ⟨k, dk, rk.trans ?_, fun x => ?_⟩
  · grw [Fintype.sum_option, Option.elim, rz, Finset.sum_le_card_nsmul _ _ ((∑ j, π j).rank * (ε * (κ.cut * κ.unit).rank))
      (fun i _ => by simpa only [Option.elim, mul_assoc] using (rank_mul_le_left E _).trans rE), rank_cut]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linear_combination (ε * (∑ j, π j).rank) * κ.size_mul
  have cm {z : X → Bop K} {q c : Bop K} (oz : ∀ x, (z x).On Zᶜ) (oq : q.On S) (o : c.On Sᶜ) (u) : (mix π fun j => g • z (pt j)) * q * (κ.cut * c * u) =
      (mix π fun j => κ.cut * g • z (pt j) * c) * q * u := by
    rw [← mul_assoc, (oq.commute (κ.off_cut.mul o) disjoint_compl_right).right_comm, mix_mul _ _ (_ * c)]
    simp only [← mul_assoc, fun x => (κ.commute (κ.free_copy (oz x))).eq]
  have fm (x a i) : C.w i * κ.small.form C x a = κ.small.inv x * a * C.w i := by
    simp [Trivial.form_apply, Bop.Copies.blow_apply, Finset.mul_sum, ← mul_assoc, C.w_mul_v, κ.small.mul_inv]
  have one (i) := h (κ.cut * (y * C.w i) * (u * k)) (κ.cut * (κ.small.gen * C.w i) * (w * k))
    ((κ.proj_cut.deep.mul ((dv.mul κ.small.proj.deep le_rfl).mul (C.deep_w i) le_rfl) le_rfl).mul (du.mul dk le_rfl))
    ((κ.proj_cut.deep.mul (κ.small.deep_gen.mul (C.deep_w i) le_rfl) le_rfl).mul (dw.mul dk le_rfl)) (by
      have d := (o.deep fun j => ((κ.small.deep_frame (pt j)).mul κ.small.deep_gen le_rfl).mul (C.deep_w i) le_rfl).mul (θ := θ) (dz.mul dk le_rfl)
      have e : (mix π fun j => κ.cut * g • s (pt j) * (y * C.w i)) =
          E * C.w i + (mix π fun j => T (pt j) * C.w i) * mix π fun j => κ.frac v (pt j) (s (pt j)) := by
        rw [o.mix_mul_mix fun j => (oT _).mul (ow i), mix_mul, ← sub_eq_iff_eq_add, mix_sub]
        congr 1; ext1 j
        have a := congr($(κ.cut_mul (oJ (pt j)) (s (pt j))) * v * C.w i); have b := C.mul_w i
        rw [mul_assoc (T _) (C.w i), frac_apply, fm]; simp only [n, y, js, sub_mul, mul_assoc] at a b ⊢; rw [b, a]
      rw [cm os oq (oy.mul (ow i)), cm ot op (og.mul (ow i)), e]
      have a := kill none; have b := kill (some i)
      simp only [Option.elim, mul_assoc] at a b
      simpa only [T, add_mul, sub_mul, mul_sub, mul_assoc, a, b, mul_zero, sub_zero, zero_add] using d) x
  have all : R x τ (κ.small.form C x (κ.cut * g • (m x * s x) * v) * (u * k)) (κ.small.form C x (κ.cut * g • (m x * t x) * κ.small.gen) * (w * k)) := by
    simp only [Trivial.form_apply, Bop.Copies.blow_apply, Finset.sum_mul]
    refine Finset.sum_hom_rel ((rel x).zero τ) fun i _ _ => (rel x).add ?_
    have := (rel x).left (r := τ) (one i) ((C.deep_v i).mul (κ.small.deep_inv x) le_rfl) (((κ.on_copies i).1.mul (κ.small.on_inv x)).mono sub) (by linarith)
    rw [mul_assoc v, C.mul_w] at this
    simpa only [(κ.commute (κ.free_copy ((om x).mul (os x)))).eq, (κ.commute (κ.free_copy ((om x).mul (ot x)))).eq, mul_assoc] using this
  have margin {a b : Bop K} (j : J x * a = a) : (κ.small.form C x (κ.cut * g • a * b) - κ.small.form C x (κ.cut * g • (m x * a) * b)).rank ≤ ζ := by
    have o := (oJ x).sub ((om x).mul (oJ x)); have := κ.cut.rank_nonneg
    rw [← map_sub, ← sub_mul, ← mul_sub, ← smul_sub, show a - m x * a = (J x - m x * J x) * a by rw [sub_mul, mul_assoc, j], ← κ.cut_mul o]
    grw [Trivial.form_apply, C.rank_blow_le, rank_mul_le_right, rank_mul_le_left, rank_mul_le_left, κ.on_cut.rank_mul (κ.free_copy o) disjoint_compl_right, rank_perm, r]
    linear_combination ζ * κ.size_mul
  have oF {a b : Bop K} (o : a.On Zᶜ) (p : b.On Sᶜ) := κ.small.on_form κ.on_copies x ((oc o).mul p) sub
  obtain ⟨e, oe, de, re, z⟩ := Limit.exists_absorb (c := 1) κ.left .one (oF ((om x).mul (ot x)) og)
  obtain ⟨f, of, df, rf, y⟩ := Limit.exists_absorb κ.left oe (On.one.sub ((oF (os x) ov).sub (oF ((om x).mul (os x)) ov)))
  rw [mul_one] at z; rw [mul_one_sub, sub_eq_self, mul_sub, sub_eq_zero] at y; rw [sub_sub_cancel] at rf
  refine ⟨f * e, of.mul oe, df.mul de, ?_, ?_⟩
  · have l : (1 - κ.small.form C x (T x)).rank ≤ ε := by
      grw [show 1 - κ.small.form C x (T x) = C.blow (κ.cut * κ.unit - κ.small.inv x * T x) by simp [Trivial.form_apply], C.rank_blow_le, κ.small.left x, rank_cut]
      linear_combination ε * κ.size_mul
    grw [← sub_add_sub_cancel 1 (κ.small.form C x (T x)) (κ.small.form _ _ _), rank_add_le, l, margin (κ.jets_frame x)] at re
    grw [show 1 - f * e = 1 - f + f * (1 - e) by noncomm_ring, rank_add_le, rank_mul_le_right, rf.trans (margin (js x)), re]
    linarith
  · have := (rel x).left all (df.mul (θ := 0) de) (of.mul oe) (add_zero τ).ge
    rwa [← mul_assoc, ← y, mul_assoc (f * e), ← mul_assoc _ _ (w * k), mul_assoc f e (κ.small.form _ _ _), z] at this

end SteinbergForms.Filling.Stage.FractionConstructionData
