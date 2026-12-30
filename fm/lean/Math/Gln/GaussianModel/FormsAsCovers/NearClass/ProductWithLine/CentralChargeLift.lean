import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.Hilbert
import Gln.GaussianModel.FormsAsCovers.NearClass.Thick.Sheaf
import Gln.GaussianModel.FormsAsCovers.NearClass.Thick.Tower
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Uniform
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Main

noncomputable section

namespace FormsAsCovers.Near.Line
open GaussianFoundations.Laurent Filter Topology RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Tests Tests.Cox FormsAsCovers.Near.Lift Arch
open Grand (PolyFun)
open Infinity.Norm (Setup)
variable {K P κ : Type} [OpField K] [Algebra ℚ K] {d : ℕ} {Y : Space P} {T : Tower K d P}

structure IsLongPolar (F : Setup Y) (τ : P → ℝ) (base t : Set (P → ℝ)) (H : T.space.Convex) (N : ℝ) : Prop where
  one_le : 1 ≤ N
  nonneg : 0 ≤ H.1
  big : 0 < T.vol H
  rich : ∀ v ∈ t, v ∈ T.space.Convex ∧ v ∈ Space.under H
  fits : F.R • H.1 - F.H ∈ T.space.Convex ∧ F.H ∈ Space.under H
  deep : ∃ γ : Space.under H, F.z ≤ γ.1 ∧ τ ≤ γ.1
  long : ∀ v ∈ base, T.space.Dominates (N⁻¹ • H.1) v

omit [Algebra ℚ K] in
theorem long_theory {F : Setup Y} {τ W D N t L} {u : κ → P → ℝ} {H : T.space.Convex} (h : IsLongPolar F τ ({F.z, W ⊔ 0, D} ∪ .range u) t H N) {S : Sheaves P}
    (e : S.H = H.1) (nef : ∀ v ∈ T.space.Convex, v ∈ Space.under H → v ∈ S.Nef) (r : Rules S F.C L) (a : Infinity.Norm.ThickAlong F.z S) (b : Shallow S (τ ⊔ 0) L) :
    t ⊆ S.Nef ∧ F.Fits S ∧ IsLong F τ W D u L S N⁻¹ := by
  have top (c : ℝ) : c • H.1 ∈ Space.under H := Submodule.smul_mem _ c (Space.polar H).2
  have dom v (m : v ∈ {F.z, W ⊔ 0, D} ∪ Set.range u) : S.Dom N⁻¹ v := have k := h.long v m
    ⟨e ▸ nef _ k.1 (add_mem (top _) ⟨_, k⟩), e ▸ nef _ k.2 (sub_mem (top _) ⟨_, k⟩)⟩
  exact ⟨fun v m => (h.rich v m).elim (nef v), ⟨r.const, e ▸ nef _ h.fits.1 (sub_mem (top _) h.fits.2), a⟩, r, b, inv_pos.2 (one_pos.trans_le h.one_le),
    inv_le_one_of_one_le₀ h.one_le, dom _ (by simp), dom _ (by simp), dom _ (by simp), fun _ => dom _ (by simp)⟩

variable [NeZero d]

def Represents (H : T.space.Convex) (ζ : ℕ → Tests.Poly P) (ν : PolyFun (Space.under H) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (M : (T.whole.sheaves H R).Ob) x,
    Tendsto (fun j => (T.whole.sheaves H R).op (ζ j) (fun M => hilbert (IsomorphismClass.out M) 0) M) (hyperfilter ℕ) (𝓝 x) → ν (hilbert (IsomorphismClass.out M)) = x

theorem point_nonneg {H : T.space.Convex} (big : 0 < T.vol H) {s ν} (h : IsSlight (frame T H) s ν) (b₀ : s.b₀ = 0) : 0 ≤ ν Lift.point := by
  obtain ⟨X⟩ := nonempty_embedded H.2.choose_spec big
  let := ratAlgebra (X.σ.comp (algebraMap ℚ _))
  obtain ⟨W, φ, -⟩ := Grand.Lift.exists_values X.L
  obtain ⟨S⟩ := h.nonempty_range b₀ fun _ : Unit => X.ambient.points ⟨W.V, φ, W.fin⟩ .top
  exact nonneg_of_mul_nonneg_right ((ENNReal.toReal_nonneg.trans_eq (S.len ⟨_, (), rfl⟩)).trans_eq (LinearMap.map_smul ..)) (by simpa using W.pos)

variable (d) in
theorem exists_slight : ∃ (L : ℝ) (s : RamanujanBound.Scale d), s.b₀ = 0 ∧ ∀ {P κ : Type} {Y : Space P} {F : Setup Y} {τ W D} {u : κ → P → ℝ} {π B ζ}, IsNear F τ W D u π L B ζ →
    F.C = const d 0 → ∃ ε > 0, ∃ t ⊆ (Y.Convex : Set (P → ℝ)), t.Countable ∧ ∀ {K : Type} [OpField K] [Algebra ℚ K] {T : Tower K d P} {H : T.space.Convex} {N},
      IsLongPolar F τ ({F.z, W ⊔ 0, D} ∪ .range u) t H N → ∃ ν, Represents H ζ ν ∧ ∀ e, |e| ≤ ε →
        IsSlight (frame T H) s (standardChargeRe (T.whole.axes H) s + (e * N) • ν) ∧
          (charge s).eval 1 / 2 ≤ (standardChargeRe (T.whole.axes H) s + (e * N) • ν) Lift.point := by
  obtain ⟨L, thick⟩ := Near.exists_thick d 0
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard d 0
  obtain ⟨s, le, b₀⟩ : ∃ s : RamanujanBound.Scale d, max v 1 ≤ s.v ∧ s.b₀ = 0 := ⟨⟨1 / 10, by norm_num, le_rfl, 0, max v 1⟩, le_rfl, rfl⟩
  refine ⟨L, s, b₀, fun {P κ Y F τ W D u π B ζ} near dim => ?_⟩
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt one_pos (4 * |s.C| * |B|)
  obtain ⟨t, sub, count, rich⟩ := Space.exists_countable_of_eventually_rich (eventually_inf_principal.1 near.isTest_nearTest)
  refine ⟨ε, pos, t, sub, count, fun {K} _ _ {T H N} h => ?_⟩
  obtain ⟨γ, a, b⟩ := h.deep
  have z := F.nonneg.trans a
  have pN := one_pos.trans_le h.one_le
  obtain ⟨ν, eq⟩ := Arch.exists_functional (fun u => (PolyFun.shift ((T.whole.cox H).deg u)).restrictScalars ℝ) (.span ℝ ((T.whole.cox H).nef.map (T.whole.cox H).ord))
    (const d 0) ζ (V := PolyFun (Space.under H)) ⟨⟨fun f => f 0, by simp⟩, by simp⟩
  have slight e (l : |e| ≤ 2 * ε) : IsSlight (frame T H) s (standardChargeRe (T.whole.axes H) s + (e * N) • ν) := by
    refine Near.isSlight (γ := γ) (T.whole.cox H) (T.whole.regular H) (frame_nef T H) (frame_unit T H) z (le_of_max_le_right le)
      (std s (le_of_max_le_left le) _ (T.whole.regular H)) fun R _ _ _ M => ?_
    obtain ⟨rules, k⟩ := thick (T.whole.cox H) (T.whole.regular H) R γ z
    obtain ⟨x, y, w⟩ := long_theory h (S := thickSheaves R (T.whole.cox H) (T.whole.regular H) γ) rfl (fun _ a b => (T.whole.mem_nef H).2 ⟨a, b⟩) (dim ▸ rules)
      (k _ a).1 (k _ (sup_le b z)).2
    have chi := (T.whole.cox H).isTest_chi (R := R) (T.whole.regular H) fun _ => True
    obtain ⟨lim, test⟩ := rich _ x y _ w (fun M => hilbert (IsomorphismClass.out M.1) 0) (by
      simp only [coe_hilbert]; exact ⟨fun _ _ _ e => chi.additive e, zero_le_one, fun {M} => chi.le (M := M.1)⟩)
    have bound := (congrArg abs (eq _ _ (isHilbert _ _ γ R) M _ (lim M))).trans_le (test.le trivial)
    have m := Sheaves.mass_nonneg _ M
    change 2 * s.C * |standardChargeRe (T.whole.axes H) s (hilbert (IsomorphismClass.out M.1)) + e * N * ν (hilbert (IsomorphismClass.out M.1)) - standardChargeRe (T.whole.axes H) s (hilbert (IsomorphismClass.out M.1))| ≤ _
    generalize ν (hilbert (IsomorphismClass.out M.1)) = x at bound
    generalize (thickSheaves R (T.whole.cox H) (T.whole.regular H) γ).mass M = y at bound m
    rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos pN]
    grw [le_abs_self s.C]
    refine le_trans ?_ (mul_le_of_le_one_left m small.le)
    grw [l, bound, le_abs_self B]
    exact le_of_eq (by field_simp; ring)
  refine ⟨ν, fun R _ _ _ => eq (T.whole.sheaves H R) (fun M => hilbert (IsomorphismClass.out M))
    ⟨rfl, rfl, fun M _ => (hilbert_additive.iso (outIso _)).trans (PolyFun.ext fun g => by simp [coe_hilbert, Large.chi])⟩, fun e l => ⟨slight e (by linarith), ?_⟩⟩
  have := point_nonneg h.big (slight (2 * e) (by rw [abs_mul, abs_two]; linarith)) b₀
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    show standardChargeRe (T.whole.axes H) s Lift.point = (charge s).eval 1 by simp [standardChargeRe, charge, Polynomial.eval_finsetSum]] at this ⊢
  linarith

end FormsAsCovers.Near.Line
