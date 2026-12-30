import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Signs.ToriFactor
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.WideSheaves
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.Linearity

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Curves Numbers Function

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {I J A : Type} [Fintype I] [Fintype J]

namespace RealForm

variable (f : RealForm)

def corner (S : Finset (Fin 3)) : ℕ :=
  (f.design.base_sub_mem none none).2.choose + 2 * (f.ample_sub_mem.2.choose + 1) * ((if 0 ∈ S then 1 else 0) + if 1 ∈ S then 1 else 0)

theorem exists_vertical (a : I) (t S) : ∃ δ, pt (f.factor 1 a) (t, S) - standard a (f.corner S) (if 2 ∈ S then 2 else 0) = (weights I).wt δ := by
  let q := QuotientAddGroup.mk' (weights I).wt.range
  let ω : Line.tame (Tr Unit (Fin 2)) (polar Unit (Fin 2)) := ⟨_, tame_of_mem_powers (line_mem_powers _)⟩
  have v (μ) (n : ℕ) (e : ∀ γ z, μ.1.factor γ z = (polar Unit (Fin 2)).factor γ z ^ n) : q ((power I).pull a μ) = n • q ((power I).pull a ω) := by
    have h γ z : (μ - n • ω).1.factor γ z = 1 := by
      rw [AddSubgroup.coe_sub, Line.factor_sub, div_eq_one_iff_eq (Line.ne_zero _ _ _), e]; exact (Line.factor_nsmul ω.1 ..).symm
    rw [← map_nsmul, ← map_nsmul, ← sub_eq_zero, ← map_sub, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨_, ((power I).wt_lift a ⟨_, Line.isVertical h⟩).trans (congrArg _ (Subtype.ext (Line.vert_log h)))⟩
  have l (s) := v (f.design.line s) (f.ample_sub_mem.2.choose + 1) fun γ z => by
    rw [pow_succ, ← f.ample_sub_mem.2.choose_spec γ z, Line.factor_sub, Polarisation.line_factor, div_mul_cancel₀ _ (Polarisation.factor_ne_zero _ _ _)]
    cases s <;> simp [Design.line, Design.hat]
  have b := v _ _ (f.design.base_sub_mem none none).2.choose_spec
  simp only [map_sub, map_add, l, sub_eq_iff_eq_add] at b
  refine ((QuotientAddGroup.eq_zero_iff (N := (weights I).wt.range) _).1 (?_ : q _ = 0)).imp fun _ => .symm
  let c := ![(power I).pull a (f.design.line t.1), (power I).pull a (f.design.line t.2), .pencil a]
  change q ((power I).pull a f.design.base + .pencil a - ∑ i, c i + 2 • ∑ i ∈ S, c i - ((power I).pull a (_ • ω) + _)) = 0
  rw [← Fintype.sum_ite_mem S]
  simp only [Fin.sum_univ_three, c, Matrix.cons_val, map_sub, map_add, map_nsmul, apply_ite q, map_zero, l, b, corner]
  split_ifs <;> module

variable (ε : I → ℤˣ) {T : NefGradedModule (weights I) (UnitBallSubring₆ K)}

theorem sum_factorAt {ι : Type} [Fintype ι] (t : T.Flat) {e} (ρ : State (weights I) (UnitBallSubring₆ K) e) (a : I) (c r : ι → ℝ) (l : ∀ i, |r i| ≤ 2)
    (z : ∑ i, c i * r i = 0) : ∑ i, c i * ((f.factorAt (r i) (l i) a).next ρ).size (T.quot (uniformizerPowWeight I 1) 0) =
      (∑ i, c i) * f.design.big * ∑ t, Curves.central (fun o => ρ.size (T.quot (uniformizerPowWeight I 1 + o) (0 + o))) (f.factor 1 a).base ((f.factor 1 a).curve t) := by
  refine ((f.factor 1 a).sum_next (F' := fun i => f.factorAt (r i) (l i) a) (z := fun i x t => r i * f.design.raw x t + f.design.big)
    (fun i => ⟨@MeasurableEquiv.refl _ (_), .refl _, id, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, fun x t => ?_⟩) c (fun x t => ?_) ρ t (constant_nonneg 1)
    (zero_sub_negConstWeight 1)).trans (Finset.mul_sum ..).symm
  · simp only [Design.raw, Finset.mul_sum, mul_assoc]; rfl
  · simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, z, zero_mul, zero_add]

theorem number_update [DecidableEq I] (t : T.Flat) (u : J ⊕ Unit ≃ I) (s) : f.number (update ε (u (.inr ())) s) T =
    ((f.factor s (u (.inr ()))).next (f.state K ε (Finset.univ.toList.map fun a => u (.inl a)))).size (T.quot (uniformizerPowWeight I 1) 0) := by
  have e (l : List J) : f.state K (update ε (u (.inr ())) s) (l.map fun a => u (.inl a)) = f.state K ε (l.map fun a => u (.inl a)) := by
    induction l with
    | nil => rfl
    | cons a _ h => exact congrArg₂ (fun s => (f.factor s (u (.inl a))).next) (update_of_ne (by simp) ..) h
  refine (f.size_perm _ t (l' := u (.inr ()) :: _) ?_ (constant_nonneg 1) (zero_sub_negConstWeight 1)).trans
    (congrArg₂ (fun s ρ => ((f.factor s (u (.inr ()))).next ρ).size (T.quot (uniformizerPowWeight I 1) 0)) (update_self ..) (e _))
  exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (.cons (by simp) ((Finset.nodup_toList _).map (u.injective.comp Sum.inl_injective)))).2
    (u.surjective.forall.2 (by simp))

theorem sum_le_number [DecidableEq I] (t : T.Flat) (u : J ⊕ Unit ≃ I) : ∑ s, f.number (update ε (u (.inr ())) s) T ≤ 4 * f.number ε T := by
  conv_rhs => rw [← update_eq_self (u (.inr ())) ε]
  simp only [f.number_update ε t, factor_eq]
  generalize ε _ = s, f.state K ε _ = ρ
  have a := f.sum_factorAt t ρ (u (.inr ())) 1 (fun s : ℤˣ => s) (by simp [abs_unit_intCast]) (by simp)
  have b := f.sum_factorAt t ρ (u (.inr ())) ![4, -2] ![s, 2 * s] (by simp [abs_unit_intCast]) (by simp; ring)
  rw [show ∑ i, (1 : ℤˣ → ℝ) i = ∑ i, ![4, -2] i by norm_num, ← b, Fin.sum_univ_two] at a
  simp only [Pi.one_apply, one_mul] at a
  exact a.trans_le (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by simp) (Rank.size_nonneg (good := fun P : NefGradedModule _ _ => P.Good) _ (t.good (constant_nonneg 1) (zero_sub_negConstWeight 1)))))

def offset (S : Finset (Fin 3)) : ℝ := 2 * f.corner S

theorem offset_nonneg (S) : 0 ≤ f.offset S := by unfold offset; positivity

variable [AdicField σ K] (τ : Twist K)

def share (S : Finset (Fin 3)) : ℝ := 2 * f.design.big * (f.design.T.n + 1) ^ 2 * (sg S * τ.hilbert (f.corner S) (if 2 ∈ S then 2 else 0))

variable {τ}

theorem moments (h : τ.HasDegree) : ∑ S, f.share τ S = 0 ∧ 0 < ∑ S, f.share τ S * f.offset S := by
  obtain ⟨a, p, b, e⟩ := h
  have q := f.design.big_pos
  have u : (Finset.univ : Finset (Finset (Fin 3))).val = {∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  simp only [Finset.sum, u, share, offset, corner]
  generalize (f.design.base_sub_mem none none).2.choose = m, f.ample_sub_mem.2.choose = k
  simp [sg, e _ 2]
  exact ⟨by ring, lt_of_lt_of_eq (b := 8 * f.design.big * (f.design.T.n + 1) ^ 2 * a * (k + 1) ^ 2) (by positivity) (by ring)⟩

end RealForm

variable [Fintype A] [DecidableEq A] {w : A → ℝ} {r : Sheaf σ A}

theorem Sheaf.Wide.offset (h : r.Wide w) (f : RealForm) (a S) : r.Wide (w + Pi.single a (f.offset S)) :=
  h.imp fun _ h => ⟨fun b => lt_add_of_lt_of_nonneg (h.1 b) ((Pi.single_nonneg (α := fun _ => ℝ)).2 (f.offset_nonneg S) b), h.2⟩

variable [AdicField σ K] {τ : Twist K} [τ.Sound] [DecidableEq I] [DecidableEq J] {Z : τ.Stage I} {Z₁ : τ.Stage J}

theorem Twist.Stage.Row.Drops.sum_number {R : Z.Row A} {R₁ : Z₁.Row A} {u} (h : R.Drops R₁ u) (f : RealForm) (ε : I → ℤˣ) (g : r.Wide w)
    (p : 0 ≤ w (R.active (u (.inr ())))) : ∑ s, f.number (update ε (u (.inr ())) s) (R.toOver.pieces (g.isGood _)).mod =
      ∑ S, f.share τ S * f.number (fun a => ε (u (.inl a))) (R₁.toOver.pieces ((g.offset f (R.active (u (.inr ()))) S).isGood _)).mod := by
  have l := R.toOver.lattices (g.isGood _) (R.slow _)
  have a := f.sum_factorAt l.mod (f.state K ε (Finset.univ.toList.map fun a => u (.inl a))) (u (.inr ())) 1 (fun s : ℤˣ => s) (by simp [abs_unit_intCast]) (by simp)
  have e (t S) (m) := (f.exists_vertical (u (.inr ())) t S).elim fun _ v =>
    (l.size_vertical _ (b := ⟨pt (f.factor 1 (u (.inr ()))) (t, S), m⟩) v).trans (h.size_standard f ε _ _ p _ ((g.offset f _ S).isGood _) (R.slow _) (R₁.slow _))
  simp only [Pi.one_apply, one_mul, central_eq (f.factor 1 (u (.inr ()))) (f.design.T'.col (.mk 1 0) (.mk (fun _ => .origin) 0)), zero_add, e] at a
  simp only [f.number_update ε l.mod, RealForm.factor_eq, a, RealForm.share, mul_assoc, ← Finset.mul_sum]
  simp [sq, mul_assoc, -mul_eq_mul_left_iff]; rfl

end SteinbergRankThree.Bundles
