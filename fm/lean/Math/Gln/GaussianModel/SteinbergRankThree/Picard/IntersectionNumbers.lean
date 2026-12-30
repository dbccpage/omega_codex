import Gln.GaussianModel.SteinbergRankThree.Picard.TaylorMonoidPolynomialDerivatives
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.CoxRing

namespace SteinbergRankThree.Picard
open Maass Finset Filter Topology MeasureTheory

namespace Cox
variable {Λ S : Type} [AddCommMonoid Λ] [CommRing S] {C : Cox Λ S} {P : Λ → ℝ} {a b : Λ}

variable (C) in
def cone : AddSubmonoid Λ := .closure {μ | ∃ (n : ℕ) (x : Fin n → S), C.IsNet μ x}

theorem exists_sum (h : a ∈ C.cone) : ∃ (m : ℕ) (l : Fin m → Λ), (∀ j, ∃ (n : ℕ) (x : Fin n → S), C.IsNet (l j) x) ∧ ∑ j, l j = a :=
  have ⟨l, m, e⟩ := AddSubmonoid.exists_list_of_mem_closure h
  ⟨_, l.get, fun _ => m _ (by simp), by simpa⟩

theorem exists_ray (h : P ∈ Submodule.span ℝ {P | C.IsHilbert P}) (p : a ∈ C.cone) (q : b ∈ C.cone) :
    ∃ f : Polynomial ℝ, ∀ k : ℕ, P (a + k • b) = f.eval (k : ℝ) := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h k => obtain ⟨f, h⟩ := h; obtain ⟨g, k⟩ := k; exact ⟨f + g, by simp [h, k]⟩
  | smul c _ _ h => obtain ⟨f, h⟩ := h; exact ⟨c • f, by simp [h]⟩
  | mem P h =>
    obtain ⟨_, l, p', rfl⟩ := exists_sum p
    obtain ⟨_, l', q', rfl⟩ := exists_sum q
    choose n x nets using show ∀ j, ∃ (n : ℕ) (x : Fin n → S), C.IsNet (Sum.elim l l' j) x from Sum.forall.2 ⟨p', q'⟩
    obtain ⟨f, e, -⟩ := IsHilbert.exists_slices h nets
    refine ⟨MvPolynomial.aeval (Sum.elim 1 fun _ => .X) f, fun k => ?_⟩
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    convert e (Sum.elim 1 fun _ => k) using 1
    · simp [smul_sum]
    · exact congr(MvPolynomial.eval $(by ext (_ | _) <;> simp) f)

theorem IsHilbert.of_eqOn {Q} (h : C.IsHilbert P) (e : ∀ a ∈ C.cone, Q a = P a) : C.IsHilbert Q := fun κ _ _ l _ _ nets => by
  simpa only [fun a : κ → ℕ => e (∑ j, a j • l j) (sum_mem fun j _ => nsmul_mem (show l j ∈ C.cone from AddSubmonoid.subset_closure ⟨_, _, nets j⟩) _)]
    using h nets

theorem isClosed_isHilbert : IsClosed {P | C.IsHilbert P} := isClosed_iff_frequently.2 fun P h κ _ _ l _ _ nets N ε p => by
  obtain ⟨Q, q, near⟩ := (h.and_eventually <| (Set.finite_Iic N).eventually_all.2 fun a _ =>
    ((continuous_apply (∑ j, a j • l j)).tendsto P).eventually_mem (Metric.closedBall_mem_nhds _ (half_pos p))).exists
  refine (q nets N _ (half_pos p)).mono fun v k η e => ?_
  obtain ⟨E, A, B, l, r, z, u, p, a, b, k⟩ := k η e
  exact ⟨E, A, B, l, r, z, u, p, a, b, fun a l => (abs_sub_le ..).trans ((add_le_add (k a l) (near a l)).trans_eq (add_halves ε))⟩

variable (C) in
def DegLt (n : ℕ) (P : Λ → ℝ) : Prop := ∀ a ∈ C.cone, ∀ b ∈ C.cone, ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (k + n) * n.choose k) • P (a + k • b) = 0

theorem isClosed_degLt (n) : IsClosed {P | C.DegLt n P} := by
  simp only [DegLt, Set.ofPred_forall]
  exact isClosed_biInter fun _ _ => isClosed_biInter fun _ _ => isClosed_eq (by fun_prop) continuous_const

theorem IsHilbert.degLt (h : C.IsHilbert P) {d : ℕ} (growth : ∀ a b, ∃ C, ∀ᶠ n : ℕ in atTop, |P (a + n • b)| ≤ C * n ^ d) : C.DegLt (d + 1) P :=
  fun a p b q => by
    obtain ⟨f, e⟩ := exists_ray (Submodule.subset_span (Set.mem_ofPred.2 h)) p q
    obtain ⟨C, l⟩ := growth a b
    simp only [e] at l ⊢
    refine Eq.trans ?_ (congrFun (f.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le (natDegree_le_of_growth l))) 0)
    rw [fwdDiff_iter_eq_sum_shift]
    exact sum_congr rfl fun n m => by rw [neg_one_pow_congr (n := d + 1 - n) (by grind)]; simp

end Cox

open Minors

variable [Datum] {σ : Scale} {r : ℕ}

def Narrows (P : ℕ → Lines (Fin r ⊕ Fin r) → ℝ) (k : Fin r → Fin r → G → ℝ) : Prop := ∃ 𝒮, HasSmall 𝒮 ∧
  ∀ (π : Equiv.Perm (Fin r)) (U : Fin r → Set G) (e : Fin r → Edge (Fin r ⊕ Fin r)),
    (∀ i, U i ∈ 𝒮 ∧ (e i).a = .inl i ∧ (e i).b = .inr (π i) ∧ (e i).U = G.toGt '' U i) → ∀ (t : Fin r → ℕ) (w : Fin r ⊕ Fin r → ℕ), 2 ≤ t →
      Tendsto (fun v : ℕ => v ^ (r * 2) * P v (∑ i, t i • ⟨_, graph_mem (e i)⟩ + ∑ j, w j • ⟨_, canon_mem j⟩)) atTop
        (𝓝 (∏ i, t i ^ 2 / 2 * ∫ u in U i, k i (π i) u))

theorem mem_cone {ι : Type} [Fintype ι] {a : Lines ι} (h : a.1.Wide (piPolar ι)) : a ∈ (cox σ ι).cone := by
  choose n q k using h.exists_isNet σ
  exact AddSubmonoid.subset_closure ⟨n, fun c w => q w w.2 c, h, fun w => k w w.2⟩

variable (σ) in
structure IsSize {ι : Type} [Fintype ι] (d : ℕ) (P : ℕ → Lines ι → ℝ) : Prop where
  hilbert (v) : (cox σ ι).IsHilbert (P v)
  degLt : (cox σ ι).DegLt d (P 1)
  scale {v} (a) : 0 < v → P v (v • a) = P 1 a
  like {a b : Lines ι} : Line.Like a.1 b.1 → P 1 a = P 1 b

theorem IsSize.of_tendsto {ι α : Type} [Fintype ι] {l : Filter α} [l.NeBot] {Q : α → _} {P : ℕ → Lines ι → ℝ} {d} (h : ∀ᶠ x in l, IsSize σ d (Q x))
    (t : ∀ v a, Tendsto (Q · v a) l (𝓝 (P v a))) : IsSize σ d P :=
  ⟨fun v => Cox.isClosed_isHilbert.mem_of_tendsto (tendsto_pi_nhds.2 (t v)) (h.mono fun _ h => h.hilbert v),
    (Cox.isClosed_degLt d).mem_of_tendsto (tendsto_pi_nhds.2 (t 1)) (h.mono fun _ h => h.degLt),
    fun a p => tendsto_nhds_unique_of_eventuallyEq (t ..) (t ..) (h.mono fun _ h => h.scale a p),
    fun k => tendsto_nhds_unique_of_eventuallyEq (t ..) (t ..) (h.mono fun _ h => h.like k)⟩

open MvPolynomial in
theorem exists_numbers {α : Type} [Fintype α] [Nonempty α] {Q : α → ℕ → Lines (Fin r ⊕ Fin r) → ℝ} {k d} (size : ∀ i, IsSize σ d (Q i)) (c : α → ℝ)
    (narrow : Narrows (∑ i, c i • Q i) k) :
    ∃ χ, (cox σ _).IsTop χ ∧ HasNumbers χ k ∧ ∀ a b : Lines _, Line.Like a.1 b.1 → ∀ x, χ (X a * x) = χ (X b * x) := by
  set P := ∑ i, c i • Q i
  have hilbert (v) : P v ∈ Submodule.span ℝ {P | (cox σ _).IsHilbert P} := by
    simp only [P, Finset.sum_apply]
    exact sum_mem fun i _ => Submodule.smul_mem _ (c i) (Submodule.subset_span (Set.mem_ofPred.2 ((size i).hilbert v)))
  have scale (v) (p : 0 < v) (a) : P v (v • a) = P 1 a := by simp [P, (size _).scale a p]
  have like (a b : Lines _) (l : Line.Like a.1 b.1) : P 1 a = P 1 b := by simp [P, (size _).like l]
  obtain ⟨ν, nets⟩ := (cox σ (Fin r ⊕ Fin r)).exists_net
  obtain ⟨A, _, _, D, φ, nil, eq, same⟩ := exists_taylor (W := (cox σ _).cone) (ν := ν) (fun μ => AddSubmonoid.subset_closure (nets μ)) (P := P 1) (n := d)
    fun a p b q => by
      simp only [P, Finset.sum_apply, Pi.smul_apply, smul_sum, smul_comm _ (c _)]
      rw [sum_comm]; simp only [← smul_sum, (size _).degLt a p b q, smul_zero, sum_const_zero]
  clear_value P
  refine ⟨φ ∘ₗ (aeval D).toLinearMap, ⟨by simp [add_mul], d + d, fun a n l => by simp [pow_eq_zero_of_le l (nil a)], ?_⟩,
    narrow.imp fun 𝒮 => And.imp_right fun h π U e m s => ?_, fun a b l x => by simp [same a b fun c => like _ _ (Line.Like.add (Line.Like.refl _) l)]⟩
  · obtain ⟨Q, q⟩ : ∃ Q, _ := ⟨_, (size (Classical.arbitrary α)).hilbert 1⟩
    have k := q.of_eqOn (Q := fun a => ∑ n ∈ range (d + d), φ (D a ^ n) / n.factorial - P 1 a + Q a)
      fun a m => by rw [eq a m, sub_self, zero_add]
    convert add_mem (sub_mem (Submodule.subset_span (Set.mem_ofPred.2 k)) (Submodule.subset_span (Set.mem_ofPred.2 q))) (hilbert 1) using 1
    ext; simp
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_prod, map_mul, apply_ite (aeval D)]
  have canon (j) := Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := fun j => D ⟨_, canon_mem j⟩) j)
  refine map_matching φ (fun i => D ⟨_, graph_mem (e i)⟩) (H := fun j => D ⟨_, canon_mem j⟩) (fun i => ?_) (fun i => by simpa using canon _) (fun t w p q => ?_) s
  · rw [divisor, map_sub, aeval_X, aeval_X, sub_add_cancel]
    convert nsmul_mem (add_mem (canon (e i).a) (canon (e i).b)) Lam.graphCostWidth using 1
    rw [← map_add, ← map_nsmul]; rfl
  replace h := h π U e m t w p
  simp only [← map_nsmul, ← map_sum, ← map_add, Fintype.card_fin]
  set a : Lines _ := ∑ i, t i • ⟨_, graph_mem (e i)⟩ + ∑ j, w j • ⟨_, canon_mem j⟩
  have wide : a ∈ (cox σ _).cone := mem_cone <| by
    obtain ⟨w, rfl⟩ := exists_add_of_le q
    convert (Line.wide_polar (p := piPolar _)).add_right (∑ i, t i • Line.graph (e i) + ∑ j, w j • Line.canon j) using 1
    simp [a, polar_eq, add_smul, sum_add_distrib, smul_sum, -Fintype.sum_sum_type]; abel
  let f : Polynomial ℝ := ∑ n ∈ range (d + d), .monomial n (φ (D a ^ n) / n.factorial)
  have value (v : ℕ) (p : 0 < v) : P v a = f.eval (v : ℝ)⁻¹ := by
    obtain ⟨g, e⟩ := Cox.exists_ray (hilbert v) (zero_mem _) wide
    have : g.comp (.C (v : ℝ) * .X) = f := Polynomial.eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem Nat.cast_injective fun n => by
      have := e (v * n)
      rw [zero_add, mul_smul, scale v p, ← eq _ (nsmul_mem wide n)] at this
      simp only [map_nsmul, smul_pow] at this
      simpa [f, Polynomial.eval_finsetSum, div_mul_eq_mul_div, mul_comm ((n : ℝ) ^ _)] using this.symm
    simpa [← this, p.ne'] using e 1
  have := coeff_eq_of_tendsto (p := f) (m := r * 2) (h.congr' ((eventually_gt_atTop 0).mono fun v p => by rw [value v p]))
  rw [show f.coeff (r * 2) = φ (D a ^ (r * 2)) / (r * 2).factorial by
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, sum_ite_eq', mem_range, ite_eq_left_iff, not_lt]
    intro l; simp [pow_eq_zero_of_le l (nil a)], div_eq_iff (by positivity)] at this
  rw [this, prod_mul_distrib, prod_div_distrib]; simp; ring

end SteinbergRankThree.Picard
