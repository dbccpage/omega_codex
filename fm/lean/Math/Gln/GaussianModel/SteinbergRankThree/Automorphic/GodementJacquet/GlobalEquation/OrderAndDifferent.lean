import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.EulerProduct.UnramifiedCompactGroup

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Whole

open NumberField GaussianFoundations.Ideles Filter Topology
open Euler hiding part coords_part
open Statement (Splitting Eigenform)

variable [Datum] {S : Finset (Place E)} {v : Place E} (ι : Splitting v D) (f : Eigenform E D) {x y : AdelicAlgebra}

@[simp] theorem inl_mem : .inl v ∈ placesWithInfinite S ↔ v ∈ S := by simp [placesWithInfinite]
@[simp] theorem inr_mem (w) : .inr w ∈ placesWithInfinite S := by simp [placesWithInfinite]

theorem mat_eq_iff : mat ι x = mat ι y ↔ part (.inl v) x = part (.inl v) y := (equiv ι).symm.injective.eq_iff

theorem ext_mat (i : parts (placesWithInfinite f.S) x = parts _ y) (o : ∀ v h, mat (f.ι v h) x = mat (f.ι v h) y) : x = y :=
  ext_parts _ (congrFun i) fun
    | .inl v, h => (mat_eq_iff _).1 (o v (by simpa using h))
    | .inr w, h => (h (inr_mem w)).elim

theorem mat_join (h : v ∉ S) (y) : mat ι (join (placesWithInfinite S) y) = 0 := by
  rw [← map_zero (mat ι), mat_eq_iff, part_join_out (by simpa), map_zero]

theorem mat_glue (h : v ∉ S) (g) : mat ι (glue (placesWithInfinite S) g) = 1 := by rw [val_glue, map_add, mat_join ι h, map_one, add_zero]

theorem parts_emb (h : v ∉ S) (m) : parts (placesWithInfinite S) (emb ι m) = 0 := funext fun p => by
  rw [← mat_emb ι m, emb_mat, parts_apply, part_smul,
    show val p (adeleAt v 1) = 0 from val_single_ne (q := .inl v) (ne_of_mem_of_not_mem p.2 (by simpa)) 1, zero_smul]; rfl

theorem glue_mem (g) : glue (placesWithInfinite f.S) g ∈ core f :=
  have k (g) : (glue (placesWithInfinite f.S) g).1 ∈ order f := mem_order.2 fun _ h => mat_glue _ h g ▸ one_mem _
  ⟨k g, by simpa using k g⁻¹⟩

theorem arch_eq_of_val {a b : Adele E} (h : ∀ w, val (.inr w) a = val (.inr w) b) : arch a = arch b :=
  Prod.ext (funext fun w => h w) (Subsingleton.elim ..)

theorem emb_mem (h) {m} (w : m ∈ whole _) : emb (f.ι v h) m ∈ order f := mem_order.2 fun u k => by
  obtain rfl | n := eq_or_ne u v
  · rwa [mat_emb]
  · rw [mat_emb_ne _ _ n]; exact zero_mem _

theorem exists_diff (S : Finset (Place E)) :
    ∃ δ : Idele E, (∀ p ∈ placesWithInfinite S, val p δ = 1) ∧ ∀ v ∉ S, ev v δ.1 = ev v (Automorphic.Tate.different E).1 := by
  generalize Automorphic.Tate.different E = δ
  refine ⟨δ * ∏ p ∈ placesWithInfinite S, (loc p).unit (Units.map (val p).toMonoidHom δ⁻¹), fun p h => ?_, fun v h => ?_⟩
  · rw [Units.val_mul, map_mul, Units.coe_prod, map_prod, Finset.prod_eq_single_of_mem p h fun _ _ h => val_unit_ne h.symm _, val_unit]
    exact (Units.map (val p).toMonoidHom δ).mul_inv
  · rw [Units.val_mul, map_mul, Units.coe_prod, map_prod, Finset.prod_eq_one, mul_one]
    exact fun q m => val_unit_ne (p := .inl v) (ne_of_mem_of_not_mem m (by simpa)).symm _

def diff (S : Finset (Place E)) : Idele E := (exists_diff S).choose

theorem val_diff {p} (h : p ∈ placesWithInfinite S) : val p (diff S) = 1 := (exists_diff S).choose_spec.1 p h
theorem ev_diff (h : v ∉ S) : ev v (diff S).1 = ev v (Automorphic.Tate.different E).1 := (exists_diff S).choose_spec.2 v h

variable (χ : Global)

def period : Idele E := ∏ v ∈ ramified f χ, primeIdele v ^ depth v ((Local.prime v).comp χ)

theorem val_period {p} (h : p ∈ placesWithInfinite f.S) : val p (period f χ) = 1 := by
  rw [period, Units.coe_prod, map_prod]
  refine Finset.prod_eq_one fun v m => ?_
  rw [Units.val_pow_eq_pow_val, map_pow, primeIdele, ← unit_eq,
    val_unit_ne (q := .inl v) (ne_of_mem_of_not_mem h (by simpa using (mem_ramified.1 m).2)), one_pow]

theorem norm_period (h : v ∉ f.S) : ‖ev v (period f χ).1‖ = (pnorm v : ℝ)⁻¹ ^ depth v ((Local.prime v).comp χ) := by
  rw [period, Units.coe_prod, map_prod, Finset.prod_eq_single v]
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, norm_ev_primeIdele]
  · intro w _ n; rw [Units.val_pow_eq_pow_val, map_pow, ev_primeIdele_ne n.symm, one_pow]
  · intro n; rw [not_not.1 fun d => n (mem_ramified.2 ⟨d, h⟩)]; simp

theorem inorm_period : inorm (period f χ) = (conductor f.S χ : ℝ)⁻¹ := by
  rw [period, map_prod, conductor, finprod_eq_prod_of_mulSupport_subset (s := ramified f χ), Nat.cast_prod, ← Finset.prod_inv_distrib]
  · exact Finset.prod_congr rfl fun v m => by simp [(mem_ramified.1 m).2]
  · exact fun v m => mem_ramified.2 ⟨fun z => m (by simp [z]), fun z => m (by simp [z])⟩

theorem outside_add (x) (h : y ∈ order f) : outside f χ (x + (period f χ).1 • y) = outside f χ x := by
  have l {v} (h : v ∉ f.S) : ‖ev v (period f χ).1‖ ≤ 1 :=
    (norm_period f χ h).trans_le (pow_le_one₀ (by positivity) (Nat.cast_inv_le_one _))
  have z : (period f χ).1 • y ∈ order f := mem_order.2 fun v k => mat_smul (f.ι v k) .. ▸ smul_mem_whole (l k) (mem_order.1 h v k)
  by_cases m : x ∈ order f
  swap; · rw [outside_eq_zero m, outside_eq_zero (mt (add_mem_cancel_right z).1 m)]
  rw [outside_eq m, outside_eq (add_mem m z)]
  refine Finset.prod_congr rfl fun v r => dirichlet_congr ?_
  have k := (mem_ramified.1 r).2
  obtain ⟨A, a⟩ := exists_lift (mem_order.1 m v k)
  obtain ⟨B, b⟩ := exists_lift (mem_order.1 h v k)
  let c : ball _ := ⟨_, l k⟩
  obtain ⟨d, e⟩ : c ∣ (A + c • B).det - A.det := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, sub_eq_zero, RingHom.map_det, RingHom.map_det]; congr 1; ext; simp
  have := congrArg (ball _).subtype e
  rw [map_sub, RingHom.map_det, RingHom.map_det, map_add, a, show (ball _).subtype.mapMatrix (c • B) = c.1 • (ball _).subtype.mapMatrix B from rfl,
    b, ← mat_smul, ← map_add, det_mat, det_mat] at this
  rw [this, map_mul, norm_mul, ← norm_period f χ k]
  exact mul_le_of_le_one_right (norm_nonneg _) d.2

theorem outside_congr (e : ∀ v h, mat (f.ι v h) x = mat (f.ι v h) y) : outside f χ x = outside f χ y := by
  have := outside_add f χ y (y := (period f χ)⁻¹.1 • (x - y)) (mem_order.2 fun v h => by rw [mat_smul, map_sub, e, sub_self, smul_zero]; exact zero_mem _)
  rwa [smul_smul, Units.mul_inv, one_smul, add_sub_cancel] at this

end SteinbergRankThree.Analysis.Standard.Whole
