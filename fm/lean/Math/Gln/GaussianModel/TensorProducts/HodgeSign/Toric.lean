import Gln.GaussianModel.AllRanks.HodgeSign.Main02
import Gln.GaussianModel.TensorProducts.HodgeSign.BlowUpAlgebra
import Gln.GaussianModel.TensorProducts.HodgeSign.BlowUps

noncomputable section
namespace GaussianTensorProducts.Sign
open Grand Grand.Sign
open Chow (of)
open Finset Pointwise Toric Nullity Filter Topology

variable {E U J : Type} [AddCommGroup E] [AddCommGroup U] [Fintype J] {k n : ℕ}

section
variable {I A₀ : Type} {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra ℝ (A i)] [CommRing A₀] [Algebra ℝ A₀]

theorem Copy.pi {num : A₀ →ₗ[ℝ] ℝ} {P : Problem num k J} {F : ∀ i, Cone (A i)} {f : ∀ i, A₀ →ₐ[ℝ] A i} {pt : ∀ i, A i} {y : ∀ i, Bool → A i}
    {e : ∀ i, Bool × J → A i} (c : ∀ i, Copy P (F i) (f i) (pt i) (y i) (e i)) : Copy P (.pi F) (AlgHom.pi f) pt (fun s i => y i s) fun b i => e i b where
  top m h := funext fun i => (c i).top m h
  above v h := funext fun i => (c i).above v h
  free v h := ⟨fun i => ((c i).free v h).1, fun i => ((c i).free v h).2⟩
  line s i := (c i).line s
  sq s := funext fun i => (c i).sq s
  orth _ _ n := funext fun i => (c i).orth n
  apart b := funext fun i => (c i).apart b
  kills b m h := funext fun i => (c i).kills b m h
  rel b := funext fun i => by simpa using (c i).rel b
  room s t i := by simpa using (c i).room s t

end

section
variable (Y : Numbers E n) {H D u : Val E → ℝ} {L : Fin k → Val E → ℝ}

def ample (H : Val E → ℝ) : Submodule ℝ (Chow E) := .span ℝ (of '' {u | Dominates H u})

def beside (H D : Val E → ℝ) : Set (Chow E) :=
  {v | ∃ R R', IsPolytope R ∧ IsPolytope R' ∧ of D * of R = of D * (of H + v) ∧ of D * of R' = of D * (of H - v)}

theorem mem_beside (p : IsPolytope H) (h : Dominates H u) : of u ∈ beside H D :=
  ⟨_, _, h.1, h.2, by rw [Chow.of_add p.toric (isToric_of_dominates p h)], by rw [Chow.of_sub p.toric (isToric_of_dominates p h)]⟩

theorem Summand.mem_beside (p : IsPolytope H) : Summand H D u → of u ∈ beside H D
  | ⟨q, R, r, _, e⟩ => ⟨_, R, p.add q, r, by rw [Chow.of_add p.toric q.toric], by
    have := Chow.of_mul_congr (q.add r).toric p.toric e
    rw [Chow.of_add q.toric r.toric] at this
    linear_combination this⟩

theorem abs_num_le_beside (z : 0 ≤ D) (j : ℕ) (l : ∀ i, IsPolytope (L i)) :
    ∀ m ∈ beside H D ^ j, |Y.num (of D * (∏ i, of (L i)) * m)| ≤ Y.num (of D * (∏ i, of (L i)) * of H ^ j) := by
  induction j generalizing k with
  | zero => simpa using (abs_of_nonneg (Y.nonneg z l)).le
  | succ j ih =>
    rw [pow_succ', pow_succ']
    rintro _ ⟨v, ⟨R, R', r, r', e, e'⟩, m, n, rfl⟩
    have step {R w} (r : IsPolytope R) (e : of D * of R = of D * w) :
        |Y.num (of D * (∏ i, of (L i)) * (w * m))| ≤ Y.num (of D * (∏ i, of (L i)) * (w * of H ^ j)) := by
      simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc, e, mul_right_comm _ w (∏ i, of (L i))] using
        ih (L := Fin.cons R L) (Fin.cases r l) m n
    have a := abs_le.1 (step r e)
    have b := abs_le.1 (step r' e')
    simp only [mul_add, add_mul, mul_sub, sub_mul, map_add, map_sub] at a b
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem degree_nonneg (p : IsPolytope H) (z : 0 ≤ D) (l : ∀ i, IsPolytope (L i)) (j : ℕ) : 0 ≤ Y.num (of D * (∏ i, of (L i)) * of H ^ j) :=
  (abs_nonneg _).trans (abs_num_le_beside Y z j l _ (Set.pow_mem_pow (mem_beside p (.self p))))

end

structure Problem.IsToric {num : Chow E →ₗ[ℝ] ℝ} (P : Problem num k J) (T : Finset (Val E → ℝ)) (H : Val E → ℝ) (D : J → Val E → ℝ)
    (L : J → Fin (k + 1) → Val E → ℝ) : Prop where
  S_eq : P.S = dominated H T
  H_eq : P.H = of H
  L_eq (j) : P.L j = Fin.cons (of (D j)) fun i => of (L j i)
  polytope : IsPolytope H
  effective (j) : IsEffective (D j) ∧ IsPolytope (H - D j)
  free (j i) : Summand H (D j) (L j i)

section
variable {Y : Numbers E (2 * k + 1 + 1)} {P : Problem Y.num k J} {T : Finset (Val E → ℝ)} {H : Val E → ℝ} {D : J → Val E → ℝ}
  {L : J → Fin (k + 1) → Val E → ℝ}

theorem Problem.IsToric.exists_copy (h : P.IsToric T H D L) {N : Nullity U} (rich : N.HasGenericMembers) {f} (copy : N.IsCopy Y f) {a : E} {u : Fin (2 * k + 1) → E}
    (ne : Y.num (fibre a * ∏ i, fibre (u i)) ≠ 0) (z : Bool → U) : ∃ e, Copy P N.cone (N.proj.comp (Chow.map f))
      ((Y.num (fibre a * ∏ i, fibre (u i)))⁻¹ • N.proj (Chow.map f (fibre a * ∏ i, fibre (u i)))) (fun s => N.cl (poles (z s))) e := by
  have cl {D} (t : Grand.IsToric D) : N.proj.comp (Chow.map f) (of D) = N.cl fun G => D (G.comp f) := congrArg N.proj (Chow.map_of f t)
  have top (m) (x : m ∈ P.S ^ (2 * k + 2)) : N.proj.comp (Chow.map f) m =
      Y.num m • (Y.num (fibre a * ∏ i, fibre (u i)))⁻¹ • N.proj (Chow.map f (fibre a * ∏ i, fibre (u i))) := by
    simpa only [← proj_eq_zero, map_sub, map_smul, sub_eq_zero, mul_smul, AlgHom.comp_apply] using copy _ (sub_mem (mem_degree_of_dominated (h.S_eq ▸ x))
      (Submodule.smul_mem _ (Y.num m * (Y.num (fibre a * ∏ i, fibre (u i)))⁻¹) (mul_mem_degree a u))) (by simp [ne])
  have null {D} (t : Grand.IsToric D) :=
    Submodule.smul_of_tower_mem _ (Y.num (fibre a * ∏ i, fibre (u i)))⁻¹ (proj_mem.2 (N.null_of_pinned (copy.pinned ne) t))
  generalize (Y.num (fibre a * ∏ i, fibre (u i)))⁻¹ • N.proj (Chow.map f (fibre a * ∏ i, fibre (u i))) = pt, N.proj.comp (Chow.map f) = F at *
  have mem (j) : ∏ i, of (L j i) ∈ P.S' j ^ (k + 1) := prod_mem_pow fun i => by simpa [h.L_eq] using P.factor_mem j i.succ
  have prod (j) : F (∏ i, of (L j i)) = ∏ i, N.cl fun G => L j i (G.comp f) := by simp only [map_prod, cl (h.free j _).1.toric]
  have p := h.polytope
  obtain ⟨e, orth, apart, kills, rel, room⟩ := exists_exceptional rich (T := F '' (P.S ^ (k + 1) ∪ .range fun j => ∏ i, of (L j i)))
    (by classical rw [h.S_eq, dominated, ← Set.Finite.coe_toFinset ((T.finite_toSet.sep _).image _), ← coe_pow]; exact Set.toFinite _)
    (p.comp f) (fun j => (h.effective j).1.comp f) (fun j => (h.effective j).2.comp f) (L := fun j i G => L j i (G.comp f))
    (fun j i => let ⟨q, _, r, x, y⟩ := h.free j i; ⟨q.comp f, _, r.comp f, fun _ => x _, fun _ => y _⟩)
    (fun j => ⟨_, .inr ⟨j, rfl⟩, prod j⟩) (fun j => Set.forall_mem_image.2 fun m x => by
      replace x : m ∈ Submodule.span ℝ P.S ^ (k + 1) := x.elim (fun x => P.mem_pow (Set.pow_subset_pow_left (P.sub j) x)) fun ⟨j, e⟩ => e ▸ P.mem_pow (mem j)
      replace x := Submodule.mul_mem_mul (P.mem_pow (mem j)) x
      rw [← pow_add, Submodule.span_pow, show k + 1 + (k + 1) = 2 * k + 2 by ring] at x
      rw [← prod, ← map_mul, show F _ = Y.num _ • pt from LinearMap.eqOn_span (f := F.toLinearMap) (g := Y.num.smulRight pt) top x]
      exact Submodule.smul_of_tower_mem _ _ (null (h.effective j).1.toric)) z
  refine ⟨e, top, ?_, ?_, fun _ => cl_mem_cone (isPolytope_poles _), fun _ => cl_poles_sq _, orth, apart, fun b m x => kills b _ ⟨m, .inl x, rfl⟩,
    fun b => ?_, by rwa [h.H_eq, cl p.toric]⟩
  · rw [h.S_eq]
    rintro _ ⟨v, ⟨-, d⟩, rfl⟩
    rw [cl (isToric_of_dominates p d), mul_comm, cl_mul (null (isToric_of_dominates p d))]
  · rw [h.S_eq, h.H_eq]
    rintro _ ⟨v, ⟨-, d⟩, rfl⟩
    rw [← map_add, ← map_sub, ← Chow.of_add p.toric (isToric_of_dominates p d), ← Chow.of_sub p.toric (isToric_of_dominates p d), cl d.1.toric, cl d.2.toric]
    exact ⟨cl_mem_cone (d.1.comp f), cl_mem_cone (d.2.comp f)⟩
  · rw [h.L_eq, Fin.prod_cons, Fin.prod_univ_succ, map_mul, prod]
    simpa only [Fin.cons_zero, Fin.cons_succ, cl (h.free _ _).1.toric, cl (h.effective _).1.toric] using rel b

variable [Module ℝ E] (powers : HasPowers Y) (steady : IsSteady Y)
include powers steady

theorem Problem.IsToric.sign (h : P.IsToric T H D L) :
    -(cost (k + 1) * (k + 1)) * ((Fintype.card J + 1 : ℕ) * ∑ j, P.α j ^ 2 * P.δ j) ≤ (-1) ^ (k + 1) * Y.num (P.x ^ 2) := by
  by_contra! bad
  obtain ⟨a, u, ne⟩ := exists_fibres Y h.polytope (h.H_eq ▸ P.pos)
  choose U _ N f z rich copy real point using fun p : ℕ => powers.exists_curves steady ne (Fin p) (Option (Fin p × Bool × Bool))
  choose e c using fun i : (p : ℕ) × Fin p => h.exists_copy (rich i.1) (copy _ i.2) ne fun s => z _ (some (i.2, false, s))
  obtain ⟨s, ns, seed⟩ := (Copy.pi c).hasSeed (Nat.lt_succ_self _) (w := fun i => (N i.1).cl (poles (z _ (some (i.2, true, false)))))
    (z := fun i => (N i.1).cl (poles (z _ (some (i.2, true, true))))) (funext fun _ => cl_poles_sq _) (fun _ => cl_mem_cone (isPolytope_poles _))
    (funext fun _ => cl_poles_sq _) (fun t p _ => real _ _ t p) bad
  have small : Tendsto (fun p : ℕ => (p / 2 : ℝ)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
  obtain ⟨p, np, ξ, seed, sq⟩ := ((eventually_ne_atTop 0).and (small.eventually seed)).exists
  have string := HasString.prod (N := N p) (ξ := fun i => ξ ⟨p, i⟩)
    (fun i => (seed.map (F' := (N p).cone) (Pi.evalAlgHom ℝ (fun i : (p : ℕ) × Fin p => (N i.1).Ring) ⟨p, i⟩) fun _ m => m ⟨p, i⟩).hasString (rich p)) univ
  rw [card_fin, show p * (p / 2 : ℝ)⁻¹ = 2 by field_simp] at string
  refine point p ((Submodule.smul_mem_iff _ (pow_ne_zero p (mul_ne_zero ns (inv_ne_zero ne)))).1 ?_)
  convert string.mem_kernel (rich p) (z p none) using 1
  have sq' (i) : ξ ⟨p, i⟩ ^ 2 = _ := congrFun sq ⟨p, i⟩
  rw [← prod_pow]
  simp only [sq', Pi.smul_apply, Pi.mul_apply, smul_mul_assoc, smul_smul, prod_smul, card_fin, mul_smul_comm, Fintype.prod_option, Fintype.prod_prod_type,
    Fintype.prod_bool, prod_mul_distrib]
  congr 1
  · simp [mul_pow]
  · ring

variable {x : Chow E} {α : J → ℝ} (p : IsPolytope H) (mem : x ∈ ample H ^ (k + 1))
  (d : ∀ j, 0 ≤ D j ∧ Dominates H (D j)) (l : ∀ j i, Summand H (D j) (L j i) ∧ of (L j i) ∈ ample H) (eq : of H * x = ∑ j, α j • (of (D j) * ∏ i, of (L j i)))
include p mem d l eq

theorem sign_equal : -(cost (k + 1) * (k + 1)) * ((Fintype.card J + 1 : ℕ) * ∑ j, α j ^ 2 * Y.num (of (D j) * (∏ i, of (L j i)) * of H ^ k)) ≤
    (-1) ^ (k + 1) * Y.num (x ^ 2) := by
  have late {v} (h : Dominates H v) : ∀ᶠ T : Finset (Val E → ℝ) in atTop, of v ∈ dominated H T :=
    (eventually_ge_atTop {v}).mono fun T m => ⟨v, ⟨m (mem_singleton_self v), h⟩, rfl⟩
  have span {n : ℕ} {x} (mem : x ∈ ample H ^ n) : ∀ᶠ T : Finset (Val E → ℝ) in atTop, x ∈ Submodule.span ℝ (dominated H T) ^ n := by
    rw [ample, Submodule.span_pow] at mem
    induction mem using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, h, rfl⟩ := Set.mem_pow_iff_prod.1 m
      choose u h e using fun i => (Set.mem_image ..).1 (h i)
      exact (eventually_all.2 fun i => late (h i)).mono fun T m => prod_mem_submodule fun i => Submodule.subset_span (e i ▸ m i)
    | zero => exact .of_forall fun _ => zero_mem _
    | add _ _ _ _ a b => exact (a.and b).mono fun _ h => add_mem h.1 h.2
    | smul c _ _ a => exact a.mono fun _ => Submodule.smul_mem _ c
  obtain ⟨T, span, m₀, mH, mD, mL⟩ := ((span mem).and ((late (.zero p)).and ((late (.self p)).and ((eventually_all.2 fun j => late (d j).2).and
    (eventually_all.2 fun j => eventually_all.2 fun i => span ((pow_one (ample H)).symm ▸ (l j i).2)))))).exists
  obtain flat | pos := le_or_gt (Y.num (of H ^ (2 * k + 2))) 0
  · have m : x ^ 2 ∈ Submodule.span ℝ (dominated H T ^ (2 * k + 2)) := by
      rw [← Submodule.span_pow]
      convert Submodule.mul_mem_mul span span using 1 <;> ring
    rw [Submodule.span_le (p := LinearMap.ker Y.num).2 (fun _ h => abs_nonpos_iff.1 ((abs_num_le_volume Y p h).trans flat)) m, mul_zero, neg_mul, neg_nonpos]
    have := sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (sq_nonneg (α j)) (degree_nonneg Y p (d j).1 (fun i => (l j i).1.1) k)
    unfold cost
    positivity
  have sub (j) : dominated H T ⊆ beside H (D j) ∩ Submodule.span ℝ (dominated H T) :=
    Set.subset_inter (Set.image_subset_iff.2 fun _ h => mem_beside p h.2) Submodule.subset_span
  let P : Problem Y.num k J :=
    { S := dominated H T, H := of H, x, α, zero_mem := by simpa using m₀, mem := mH, mem_span := span, pos, sub
      S' j := beside H (D j) ∩ Submodule.span ℝ (dominated H T)
      sub_span _ := Set.inter_subset_right
      δ j := Y.num (of (D j) * (∏ i, of (L j i)) * of H ^ k)
      L j := Fin.cons (of (D j)) fun i => of (L j i)
      factor_mem j := Fin.cases (sub j (mD j)) fun i => ⟨(l j i).1.mem_beside p, by simpa using mL j i⟩
      eq := by simpa only [Fin.prod_cons] using eq
      degree j m h := by
        rw [Fin.prod_cons]
        exact abs_num_le_beside Y (d j).1 k (fun i => (l j i).1.1) m (Set.pow_subset_pow_left Set.inter_subset_left h)
      le j := by
        refine le_trans ?_ (le_of_abs_le (abs_num_le_volume Y p (mul_mem_succ (Set.pow_mem_pow (n := 2 * k + 1) mH) (mD j))))
        convert le_of_abs_le (abs_num_le_beside (k := 0) (L := 0) Y (d j).1 _ (by simp) _
          (mul_mem_pow (prod_mem_pow fun i => (l j i).1.mem_beside p) (Set.pow_mem_pow (n := k) (sub j mH).1))) using 2 <;> rw [Fin.prod_univ_zero] <;> ring }
  exact Problem.IsToric.sign (P := P) powers steady
    ⟨rfl, rfl, fun _ => rfl, p, fun j => ⟨⟨isToric_of_dominates p (d j).2, (d j).1⟩, (d j).2.2⟩, fun j i => (l j i).1⟩

theorem sign_free : -(cost (k + 1) * (k + 1)) * (∑ j, |α j| * √(Y.num (of (D j) * (∏ i, of (L j i)) * of H ^ k))) ^ 2 ≤ (-1) ^ (k + 1) * Y.num (x ^ 2) := by
  let w (j) := |α j| * √(Y.num (of (D j) * (∏ i, of (L j i)) * of H ^ k))
  have pw (j) : 0 ≤ w j := by positivity
  have sw (j) : α j ^ 2 * Y.num (of (D j) * (∏ i, of (L j i)) * of H ^ k) = w j ^ 2 := by rw [mul_pow, sq_abs, Real.sq_sqrt (degree_nonneg Y p (d j).1 (fun i => (l j i).1.1) _)]
  have c : Continuous fun ε : ℝ => -(cost (k + 1) * (k + 1)) * ((∑ j, (w j + ε) + ε) * ∑ j, w j) := by fun_prop
  refine le_of_tendsto (x := 𝓝[>] 0) ((c.tendsto' 0 _ (by simp [sq, w])).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε (pε : 0 < ε) => ?_)
  have (j : J) : ∃ n : ℕ, 0 < n ∧ w j ≤ n * ε ∧ n * ε ≤ w j + ε := ⟨⌊w j / ε⌋₊ + 1, by simp, (div_le_iff₀ pε).1 (mod_cast (Nat.lt_floor_add_one _).le),
    by simpa [add_mul] using (le_div_iff₀ pε).1 (Nat.floor_le (div_nonneg (pw j) pε.le))⟩
  choose n pn lo hi using this
  refine le_trans ?_ (sign_equal (J := (j : J) × Fin (n j)) (α := fun j => α j.1 / n j.1) powers steady p mem (d ·.1) (l ·.1)
    (by simp only [eq, Fintype.sum_sigma, sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).2 (pn _).ne')]))
  refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 (by unfold cost; positivity))
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma, sum_const, card_fin, div_pow, div_mul_eq_mul_div, sw, nsmul_eq_mul]
  calc _ ≤ (∑ j, n j + 1 : ℕ) * ∑ j, ε * w j := by
        gcongr 2 with j
        have := pn j
        field_simp
        nlinarith [lo j, pw j]
    _ ≤ _ := by
        rw [← mul_sum, ← mul_assoc, Nat.cast_succ, add_one_mul, Nat.cast_sum, sum_mul]
        gcongr with j
        exact hi j

end

end GaussianTensorProducts.Sign
