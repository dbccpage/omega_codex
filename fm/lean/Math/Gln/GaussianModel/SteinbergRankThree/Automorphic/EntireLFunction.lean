import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.EulerProducts
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.SymmetricPowers
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section

namespace SteinbergRankThree.Analysis.Finish

open NumberField Filter Topology Finset ComplexConjugate
open Automorphic (sym hasSum_sym two_le_pnorm pnorm_pos)
open Complex (I)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}

theorem hasSum_sym₃ {α : Fin 3 → ℂ} {z : ℂ} (h : ∀ i, ‖α i * z‖ < 1) : HasSum (fun k => sym₃ α k * z ^ k) (∏ i, (1 - α i * z)⁻¹) := by
  have a := hasSum_sym (h 0) (h 1)
  have b := hasSum_geometric_of_norm_lt_one (h 2)
  have c := hasSum_sum_range_mul_of_summable_norm a.summable.norm b.summable.norm
  rw [a.tsum_eq, b.tsum_eq] at c
  rw [Fin.prod_univ_three]
  refine c.congr_fun fun k => ?_
  rw [sym₃, sum_mul]
  refine sum_congr rfl fun j m => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 m)
  rw [Nat.add_sub_cancel_left]; ring

variable (F) in
def one : Hecke F := .power 0 ⊤ top_ne_bot

theorem one_primitive : (one F).Primitive := GaussianFoundations.Statement.Hecke.primitive_of_top _ rfl

theorem one_χ {𝔫 : Ideal (𝓞 F)} (h : 𝔫 ≠ ⊥) : (one F).χ 𝔫 = 1 := by
  simp [one, GaussianFoundations.Statement.Hecke.power, h, ← Ideal.one_eq_top, isCoprime_one_right]

def factor (α : Fin 3 → ℂ) (v : Place F) (s : ℂ) : ℂ := ∏ i, (1 - α i * (pnorm v : ℂ) ^ (-s))⁻¹

abbrev far : Filter ℂ := atTop.comap Complex.re

theorem far_gt (σ : ℝ) : ∀ᶠ s in far, σ < s.re := tendsto_comap.eventually_gt_atTop σ

theorem eqOn_of_far {f g : ℂ → ℂ} (a : DifferentiableOn ℂ f {s | 0 < s.re}) (b : DifferentiableOn ℂ g {s | 0 < s.re}) (h : f =ᶠ[far] g) :
    Set.EqOn f g {s | 0 < s.re} := by
  have o (σ : ℝ) : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨σ, k⟩ := eventually_atTop.1 (eventually_comap.1 h)
  refine (a.analyticOnNhd (o 0)).eqOn_of_preconnected_of_eventuallyEq (b.analyticOnNhd (o 0)) (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := (|σ| + 1 : ℝ)) (show 0 < |σ| + 1 by positivity) ?_
  filter_upwards [(o σ).mem_nhds (x := ((|σ| + 1 : ℝ) : ℂ)) (show σ < |σ| + 1 by linarith [le_abs_self σ])] with s l using k _ (le_of_lt l) s rfl

theorem small (A : Series S) : ∀ᶠ s in far, ∀ v i, ‖A.α v i * (pnorm v : ℂ) ^ (-s)‖ < 1 := by
  obtain ⟨n, le⟩ := A.le
  filter_upwards [far_gt n] with s l v i
  have p := pnorm_pos v
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (mod_cast p), Complex.neg_re, Real.rpow_neg p.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
  exact (le v i).trans_lt (Real.rpow_natCast _ n ▸ Real.rpow_lt_rpow_of_exponent_lt (by linarith [two_le_pnorm v]) l)

variable {ψ : Hecke F}

theorem hasProd_twist (A : Series S) (prim : ψ.Primitive) :
    ∀ᶠ s in far, HasProd (fun v : Place F => factor (ψ.χ v.asIdeal * A.α v ·) v s) (A.L ψ s) := by
  obtain ⟨σ, h⟩ := A.hasSum
  filter_upwards [small A, far_gt σ, far_gt 0] with s small l p
  have n : s ≠ 0 := by rintro rfl; simp at p
  have k : HasSum (fun 𝔫 => euler (fun v k => sym₃ (A.α v) k * ψ.χ v.asIdeal ^ k) 𝔫 / (𝔫.absNorm : ℂ) ^ s) (A.L ψ s) := (h _ prim s l).congr_fun fun 𝔫 => by
    obtain rfl | e := eq_or_ne 𝔫 ⊥
    · simp [n]
    · rw [Automorphic.euler_twist (by simp [sym₃]) ψ.χ e]
  have := Automorphic.hasProd_euler (by simp [sym₃]) n k.summable
  rw [k.tsum_eq] at this
  refine this.congr_fun fun v => ?_
  simpa only [factor, mul_pow, mul_assoc, mul_left_comm (A.α v _)] using (hasSum_sym₃ (α := A.α v) (z := ψ.χ v.asIdeal * (pnorm v : ℂ) ^ (-s)) fun i => by
    grw [mul_left_comm, norm_mul, ψ.norm_le, one_mul]; exact small v i).tsum_eq.symm

theorem hasProd (A : Series S) : ∀ᶠ s in far, HasProd (fun v => factor (A.α v) v s) (A.L (one F) s) := by
  simpa only [fun v : Place F => one_χ v.ne_bot, one_mul] using hasProd_twist A one_primitive

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Weil F G) {n : ℕ} {χ : G → ℂ}

variable (ψ) in
theorem riemann_twist {κ : Type} [Fintype κ] (c : IsChar n χ) (γ : Place F → κ → ℂ) (unit : ∀ v ∉ S, ∀ j, ‖γ v j‖ = 1)
    (roots : ∀ᶠ v in cofinite, ∀ k : ℕ, χ (W.Fr v ^ k) = ∑ j, γ v j ^ k) :
    ∃ (L : ℂ → ℂ) (poles : Multiset ℝ), DifferentiableOn ℂ L {s | 0 < s.re} ∧ (∀ s : ℂ, 1 < s.re →
      HasProd (fun v : {v // v ∉ S} => ∏ j, (1 - ψ.χ v.1.asIdeal * γ v j * (pnorm v.1 : ℂ) ^ (-s))⁻¹)
        (L s / (poles.map fun τ : ℝ => s - (1 + τ * I)).prod)) ∧ ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2 := by
  obtain ⟨θ, t, value⟩ := W.hecke ψ
  obtain ⟨L, poles, d, prod, zeros⟩ := W.riemann (J := univ) (t.mul c) (fun v => v ∉ S ∧ IsCoprime v.asIdeal ψ.𝔪) (fun v j => ψ.χ v.asIdeal * γ v j)
    (fun v h j => by simp [ψ.norm_eq _ v.ne_bot h.2, unit v h.1]) <| by
      filter_upwards [S.eventually_cofinite_notMem, Automorphic.eventually_not_dvd ψ.ne_bot, value, roots] with v m n e r
      exact ⟨⟨m, GaussianFoundations.HeckeCharacters₂.coprime_iff.2 n⟩, by simp [t.map_pow, e, r, mul_sum, mul_pow]⟩
  refine ⟨L, poles, d, fun s l => ((Subtype.map_injective (f := id) (fun _ h => h.1) Function.injective_id).hasProd_iff fun v n => ?_).1 (prod s l), zeros⟩
  simp [ψ.eq_zero v.1.asIdeal fun c => n ⟨⟨v, v.2, c⟩, rfl⟩]

theorem riemann (A : Series S) (c : IsChar n χ) (roots : ∀ᶠ v in cofinite, ∀ k : ℕ, χ (W.Fr v ^ k) = ∑ i, A.α v i ^ k)
    (prim : ψ.Primitive) (unit : ∀ v ∉ S, ∀ i, ‖A.α v i‖ = 1) :
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => factor (ψ.χ v.1.asIdeal * A.α v ·) v.1 s) (A.L ψ s)) ∧
      ∀ s : ℂ, 0 < s.re → A.L ψ s = 0 → s.re = 1 / 2 := by
  obtain ⟨L, poles, d, prod, zeros⟩ := riemann_twist ψ W c A.α unit roots
  have ne {s : ℂ} (l : 1 < s.re) : (poles.map fun τ : ℝ => s - (1 + τ * I)).prod ≠ 0 := Multiset.prod_ne_zero fun m => by
    obtain ⟨τ, -, e⟩ := Multiset.mem_map.1 m
    simp [sub_eq_zero.1 e] at l
  have dp (p : Multiset ℝ) : Differentiable ℂ fun s => (p.map fun τ : ℝ => s - (1 + τ * I)).prod := by
    induction p using Multiset.induction with
    | empty => simp
    | cons a p ih => simp only [Multiset.map_cons, Multiset.prod_cons]; fun_prop
  have e := eqOn_of_far ((A.holomorphic prim).mul (dp poles).differentiableOn) d <| by
    filter_upwards [hasProd_twist A prim, far_gt 1] with s h l
    refine (eq_div_iff (ne l)).1 (((Subtype.val_injective.hasProd_iff fun v n => ?_).2 h).unique (prod s l))
    simp [factor, A.zero v (by simpa using n)]
  refine ⟨fun s l => ?_, fun s p z => zeros s p (by simp [← e p, z])⟩
  rw [(eq_div_iff (ne l)).2 (e (zero_lt_one.trans l))]
  exact prod s l

theorem ramanujan (A : Series S) (c : IsChar n χ) (roots : ∀ᶠ v in cofinite, ∀ k : ℕ, χ (W.Fr v ^ k) = ∑ i, A.α v i ^ k)
    (unit : ∀ᶠ v in cofinite, ∀ i, ‖A.α v i‖ = 1) (generic : ∀ v i, ‖A.α v i‖ ^ 2 < pnorm v)
    (less : ∀ T ⊇ S, ∃ A' : Series T, ∀ v ∉ T, A'.α v = A.α v) : ∀ v ∉ S, ∀ i, ‖A.α v i‖ = 1 := by
  classical
  intro v m
  obtain ⟨T, unit, sub⟩ := ((Automorphic.eventually_outside unit).and (eventually_ge_atTop (insert v S))).exists
  obtain ⟨mem, sub⟩ := insert_subset_iff.1 sub
  obtain ⟨B, b⟩ := less T sub
  obtain ⟨B', b'⟩ := less (T.erase v) (subset_erase.2 ⟨sub, m⟩)
  have zeros := (riemann W B c (by filter_upwards [roots, T.eventually_cofinite_notMem] with v h m; rwa [b v m]) one_primitive
    fun v m => b v m ▸ unit v m).2
  have p := pnorm_pos v
  have ne : (pnorm v : ℂ) ≠ 0 := mod_cast p.ne'
  have d : Differentiable ℂ fun s : ℂ => ∏ i, (1 - A.α v i * (pnorm v : ℂ) ^ (-s)) :=
    Differentiable.fun_finsetProd fun i _ => (differentiable_const _).sub ((differentiable_neg.const_cpow (.inl ne)).const_mul _)
  have e := eqOn_of_far (B.holomorphic one_primitive) ((B'.holomorphic one_primitive).mul d.differentiableOn) <| by
    filter_upwards [hasProd B, hasProd B', small A] with s h h' small
    refine h.unique ((h'.mul (hasProd_ite_eq v _)).congr_fun fun w => ?_)
    split_ifs with e
    · rw [e, B.zero v mem, b' v (by simp), factor, factor, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by rw [inv_mul_cancel₀ (sub_ne_zero.2 fun e => by simpa [← e] using small v i)]; simp
    · by_cases m : w ∈ T
      · rw [B.zero w m, B'.zero w (by simp [*]), mul_one]
      · rw [b w m, b' w (by simp [*]), mul_one]
  have le (i) : ‖A.α v i‖ ≤ 1 := not_lt.1 fun l => by
    have a : A.α v i ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans l)
    have q : 0 < Real.log (pnorm v) := Real.log_pos (by linarith [two_le_pnorm v])
    let s := Complex.log (A.α v i) / (Real.log (pnorm v) : ℝ)
    have re : s.re = Real.log ‖A.α v i‖ / Real.log (pnorm v) := by rw [Complex.div_ofReal_re, Complex.log_re]
    have pos : 0 < s.re := re ▸ div_pos (Real.log_pos l) q
    have pow : (pnorm v : ℂ) ^ s = A.α v i := by
      rw [Complex.cpow_def_of_ne_zero ne, ← Complex.natCast_log, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 q.ne'), Complex.exp_log a]
    have := zeros s pos ((e pos).trans (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [Complex.cpow_neg, pow, a]))))
    have k := Real.log_lt_log (by positivity) (generic v i)
    rw [re, div_eq_iff q.ne'] at this
    rw [Real.log_pow, this] at k
    push_cast at k; linarith
  refine fun i => (le i).antisymm ?_
  rw [← (A.unitary v m).1, norm_prod, ← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (by simp) fun j _ => le j)

end SteinbergRankThree.Analysis.Finish
