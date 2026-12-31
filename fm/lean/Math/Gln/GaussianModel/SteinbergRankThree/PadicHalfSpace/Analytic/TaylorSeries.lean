import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Polydiscs
import Mathlib.RingTheory.MvPowerSeries.Inverse

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set

open MvPowerSeries (coeff)

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {f g : P → Cl} {z : P} {F G : MvPowerSeries (Var P) Cl} {ι : Type*}

def expandAt {σ : Type} (x : σ → Cl) : MvPolynomial σ Cl →ₐ[Cl] MvPowerSeries σ Cl := MvPolynomial.aeval fun i => .C (x i) + .X i

open Classical in
@[irreducible] def taylor (z : P) (f : P → Cl) : MvPowerSeries (Var P) Cl :=
  if h : ∃ p : MvPolynomial (Var P) Cl × MvPolynomial (Var P) Cl, p.2.eval (coord z) ≠ 0 ∧ ∀ y, f y * p.2.eval (coord y) = p.1.eval (coord y)
  then expandAt (coord z) h.choose.1 * (expandAt (coord z) h.choose.2)⁻¹ else 0

@[simp] theorem constantCoeff_expandAt {σ : Type} (x : σ → Cl) (p) : (expandAt x p).constantCoeff = p.eval x := by
  unfold expandAt; induction p using MvPolynomial.induction_on <;> simp [MvPowerSeries.algebraMap_apply, *]

def HasTaylor (z : P) (f : P → Cl) (F : MvPowerSeries (Var P) Cl) : Prop :=
  ∃ p q : MvPolynomial (Var P) Cl, q.eval (coord z) ≠ 0 ∧ (∀ y, f y * q.eval (coord y) = p.eval (coord y)) ∧
    F * expandAt (coord z) q = expandAt (coord z) p

theorem hasTaylor_eval (z : P) (p : MvPolynomial (Var P) Cl) : HasTaylor z (fun y => p.eval (coord y)) (expandAt (coord z) p) := ⟨p, 1, by simp⟩
theorem hasTaylor_const (z : P) (c : Cl) : HasTaylor z (fun _ => c) (.C c) := by
  simpa [MvPowerSeries.algebraMap_apply] using hasTaylor_eval z (.C c)

namespace HasTaylor

theorem eq (h : HasTaylor z f F) : taylor z f = F := by
  obtain ⟨p, q, n, e, k⟩ := h
  rw [taylor]; split
  next h =>
    obtain ⟨m, d⟩ := h.choose_spec
    generalize h.choose = u at m d
    have c : u.1 * q = p * u.2 := poly_ext z one_pos fun y _ => by simp only [map_mul, ← e, ← d]; ring
    rw [eq_comm, MvPowerSeries.eq_mul_inv_iff_mul_eq (by simpa)]
    refine ((MvPowerSeries.isUnit_iff_constantCoeff (φ := expandAt (coord z) q)).2 (by simpa)).mul_right_cancel ?_
    rw [mul_right_comm, k, ← map_mul, ← map_mul, c]
  next h => exact (h ⟨(p, q), n, e⟩).elim

theorem constantCoeff (h : HasTaylor z f F) : F.constantCoeff = f z := by
  obtain ⟨p, q, n, e, k⟩ := h
  exact mul_right_cancel₀ n (by simpa [e] using congrArg MvPowerSeries.constantCoeff k)

theorem add (a : HasTaylor z f F) (b : HasTaylor z g G) : HasTaylor z (fun y => f y + g y) (F + G) := by
  obtain ⟨⟨p, q, n, a, c⟩, u, v, m, b, d⟩ := And.intro a b
  refine ⟨p * v + u * q, q * v, by simp [n, m], fun y => ?_, ?_⟩ <;> simp only [map_add, map_mul, ← a, ← b, ← c, ← d] <;> ring

theorem mul (a : HasTaylor z f F) (b : HasTaylor z g G) : HasTaylor z (fun y => f y * g y) (F * G) := by
  obtain ⟨⟨p, q, n, a, c⟩, u, v, m, b, d⟩ := And.intro a b
  refine ⟨p * u, q * v, by simp [n, m], fun y => ?_, ?_⟩ <;> simp only [map_mul, ← a, ← b, ← c, ← d] <;> ring

theorem neg (a : HasTaylor z f F) : HasTaylor z (fun y => -f y) (-F) := by simpa using (hasTaylor_const z (-1)).mul a

theorem sub (a : HasTaylor z f F) (b : HasTaylor z g G) : HasTaylor z (fun y => f y - g y) (F - G) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem smul (a : HasTaylor z f F) (c : Cl) : HasTaylor z (fun y => c * f y) (c • F) :=
  MvPowerSeries.smul_eq_C_mul F c ▸ (hasTaylor_const z c).mul a

theorem pow (a : HasTaylor z f F) : ∀ n : ℕ, HasTaylor z (fun y => f y ^ n) (F ^ n)
  | 0 => by simpa using hasTaylor_const z 1
  | n + 1 => by simpa only [pow_succ] using (a.pow n).mul a

theorem inv (a : HasTaylor z f F) (h : f z ≠ 0) : HasTaylor z (fun y => (f y)⁻¹) F⁻¹ := by
  have i := F.inv_mul_cancel (a.constantCoeff ▸ h)
  obtain ⟨p, q, n, a, c⟩ := a
  refine ⟨p * q, p * p, by simp [← a, h, n], fun y => ?_, ?_⟩ <;> simp only [map_mul, ← a, ← c]
  · obtain e | e := eq_or_ne (f y) 0 <;> [simp [e]; field_simp]
  · linear_combination F * expandAt (coord z) q ^ 2 * i

theorem sum {s : Finset ι} {f : ι → P → Cl} {F : ι → _} (h : ∀ i ∈ s, HasTaylor z (f i) (F i)) :
    HasTaylor z (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasTaylor_const z 0
  | cons i s _ k => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (k h.2)

theorem prod {s : Finset ι} {f : ι → P → Cl} {F : ι → _} (h : ∀ i ∈ s, HasTaylor z (f i) (F i)) :
    HasTaylor z (fun y => ∏ i ∈ s, f i y) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasTaylor_const z 1
  | cons i s _ k => rw [Finset.forall_mem_cons] at h; simpa only [Finset.prod_cons] using h.1.mul (k h.2)

end HasTaylor

theorem taylor_eval (z : P) (p : MvPolynomial (Var P) Cl) : taylor z (fun y => p.eval (coord y)) = expandAt (coord z) p := (hasTaylor_eval z p).eq
@[simp] theorem taylor_const (z : P) (c : Cl) : taylor z (fun _ => c) = .C c := (hasTaylor_const z c).eq
@[simp] theorem taylor_coord (z : P) (i) : taylor z (coord · i) = .C (coord z i) + .X i := by simpa [expandAt] using taylor_eval z (.X i)
@[simp] theorem taylor_zero (z : P) : taylor z 0 = 0 := (taylor_const z 0).trans (map_zero _)
@[simp] theorem taylor_one (z : P) : taylor z 1 = 1 := (taylor_const z 1).trans (map_one _)

theorem taylor_aeval (z : P) (p : MvPolynomial (Var P) 𝕜.field) :
    taylor z (fun y => p.aeval (coord y)) = expandAt (coord z) (p.map (algebraMap _ _)) := by
  simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def] using taylor_eval z (p.map (algebraMap _ _))

theorem isFn_aeval {σ : Type*} (p : MvPolynomial σ 𝕜.field) {x : P → σ → Cl} (h : ∀ i, IsFn 𝕜 (x · i)) : IsFn 𝕜 fun z => p.aeval (x z) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using isFn_field c
  | add p q a b => simpa using a.add b
  | mul_X p i a => simpa using a.mul (h i)

def wallProd (s : Multiset (walls (P := P))) (z : P) : Cl := (s.map fun a => a.1 (coord z)).prod

@[simp] theorem wallProd_ne_zero (s) (z : P) : wallProd s z ≠ 0 :=
  Multiset.prod_ne_zero fun m => let ⟨a, _, e⟩ := Multiset.mem_map.1 m; wall_ne_zero a.2 z e

theorem wallProd_add (s t) (z : P) : wallProd (s + t) z = wallProd s z * wallProd t z := by simp [wallProd]

theorem isFn_wallProd (s : Multiset (walls (P := P))) : IsFn 𝕜 (wallProd s) ∧ IsFn 𝕜 fun z => (wallProd s z)⁻¹ := by
  unfold wallProd
  induction s using Multiset.induction with
  | empty => simpa using isFn_one
  | cons a s h => simpa only [Multiset.map_cons, Multiset.prod_cons, mul_inv] using And.intro ((isFn_wall a.2).mul h.1) ((isFn_wall_inv a.2).mul h.2)

theorem isFn_iff_quotient : IsFn 𝕜 f ↔ ∃ (p : MvPolynomial (Var P) 𝕜.field) (s : Multiset _), ∀ z, f z * wallProd s z = p.aeval (coord z) := by
  refine ⟨fun h => ?_, fun ⟨p, s, e⟩ => by simpa [← e] using (isFn_aeval p isFn_coord).mul (isFn_wallProd s).2⟩
  induction h using IsFn.induction with
  | const c h => exact ⟨.C ⟨c, h⟩, 0, by simp [wallProd]⟩
  | coord i => exact ⟨.X i, 0, by simp [wallProd]⟩
  | wall a h => exact ⟨1, {⟨a, h⟩}, by simp [wallProd, wall_ne_zero h]⟩
  | add f g _ _ a b =>
    obtain ⟨⟨p, s, a⟩, q, t, b⟩ := And.intro a b
    have w (s : Multiset (walls (P := P))) : ∃ p : MvPolynomial (Var P) 𝕜.field, ∀ z, p.aeval (coord z) = wallProd s z := by
      choose c _ e using fun a : walls (P := P) => Leaf.isWall _ a.2
      exact ⟨(s.map fun a => .C (algebraMap _ _ (c a).1) + ∑ i, .C (algebraMap _ _ ((c a).2 i)) * .X i).prod,
        by simp [wallProd, map_multiset_prod, e, Algebra.smul_def]⟩
    choose w e using w
    exact ⟨p * w t + q * w s, s + t, fun z => by simp only [map_add, map_mul, e, ← a, ← b, wallProd_add]; ring⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨p, s, a⟩, q, t, b⟩ := And.intro a b
    exact ⟨p * q, s + t, fun z => by simp only [map_mul, ← a, ← b, wallProd_add]; ring⟩

theorem IsWall.exists_poly {σ : Type} [Fintype σ] {a : (σ → Cl) → Cl} (h : IsWall a) : ∃ p : MvPolynomial σ Cl, a = fun x => p.eval x :=
  let ⟨c, _, e⟩ := h
  ⟨.C (algebraMap _ _ c.1) + ∑ i, .C (algebraMap _ _ (c.2 i)) * .X i, by ext; simp [e, Algebra.smul_def]⟩

namespace IsFn

theorem hasTaylor (a : IsFn 𝕜 f) (z) : HasTaylor z f (taylor z f) := by
  have k {f F} (h : HasTaylor z f F) : HasTaylor z f (taylor z f) := h.eq ▸ h
  induction a using IsFn.induction with
  | const c => exact k (hasTaylor_const z c)
  | coord i => simpa only [MvPolynomial.eval_X] using k (hasTaylor_eval z (.X i))
  | wall a h => obtain ⟨p, rfl⟩ := (Leaf.isWall a h).exists_poly; exact k ((hasTaylor_eval z p).inv (wall_ne_zero h z))
  | add f g _ _ a b => exact k (a.add b)
  | mul f g _ _ a b => exact k (a.mul b)

theorem taylor_add (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (z) : taylor z (f + g) = taylor z f + taylor z g := ((a.hasTaylor z).add (b.hasTaylor z)).eq
theorem taylor_mul (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (z) : taylor z (f * g) = taylor z f * taylor z g := ((a.hasTaylor z).mul (b.hasTaylor z)).eq
theorem taylor_sub (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (z) : taylor z (f - g) = taylor z f - taylor z g := ((a.hasTaylor z).sub (b.hasTaylor z)).eq
theorem taylor_neg (a : IsFn 𝕜 f) (z) : taylor z (-f) = -taylor z f := (a.hasTaylor z).neg.eq
theorem taylor_smul (a : IsFn 𝕜 f) (c : Cl) (z) : taylor z (c • f) = c • taylor z f := ((a.hasTaylor z).smul c).eq
theorem taylor_pow (a : IsFn 𝕜 f) (n : ℕ) (z) : taylor z (f ^ n) = taylor z f ^ n := ((a.hasTaylor z).pow n).eq
theorem taylor_inv (a : IsFn 𝕜 f) (h : f z ≠ 0) : taylor z (fun y => (f y)⁻¹) = (taylor z f)⁻¹ := ((a.hasTaylor z).inv h).eq

theorem taylor_fun_add (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (z) : taylor z (fun y => f y + g y) = taylor z f + taylor z g := a.taylor_add b z
theorem taylor_fun_mul (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (z) : taylor z (fun y => f y * g y) = taylor z f * taylor z g := a.taylor_mul b z
theorem taylor_fun_sub (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (z) : taylor z (fun y => f y - g y) = taylor z f - taylor z g := a.taylor_sub b z
theorem taylor_fun_pow (a : IsFn 𝕜 f) (n : ℕ) (z) : taylor z (fun y => f y ^ n) = taylor z f ^ n := a.taylor_pow n z
theorem taylor_const_mul (a : IsFn 𝕜 f) (c : Cl) (z) : taylor z (fun y => c * f y) = c • taylor z f := a.taylor_smul c z

theorem taylor_sum {s : Finset ι} {f : ι → P → Cl} (h : ∀ i ∈ s, IsFn 𝕜 (f i)) (z) :
    taylor z (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, taylor z (f i) := (HasTaylor.sum fun i m => (h i m).hasTaylor z).eq
theorem taylor_prod {s : Finset ι} {f : ι → P → Cl} (h : ∀ i ∈ s, IsFn 𝕜 (f i)) (z) :
    taylor z (fun y => ∏ i ∈ s, f i y) = ∏ i ∈ s, taylor z (f i) := (HasTaylor.prod fun i m => (h i m).hasTaylor z).eq

theorem constantCoeff_taylor (a : IsFn 𝕜 f) (z) : (taylor z f).constantCoeff = f z := (a.hasTaylor z).constantCoeff

theorem coeff_taylor (a : IsFn 𝕜 f) (α) : IsFn 𝕜 fun z => coeff α (taylor z f) := by
  classical
  have t {p : Prop} [Decidable p] {f g : P → Cl} (a : p → IsFn 𝕜 f) (b : IsFn 𝕜 g) : IsFn 𝕜 fun z => if p then f z else g z := by
    by_cases h : p <;> simp only [h, ↓reduceIte, a, b]
  induction a using IsFn.induction generalizing α with
  | const c h => simpa only [taylor_const, MvPowerSeries.coeff_C] using t (fun _ => isFn_const h) isFn_zero
  | coord i =>
    simp only [taylor_coord, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
    exact (t (fun _ => isFn_coord i) isFn_zero).add (t (fun _ => isFn_one) isFn_zero)
  | wall a h =>
    have w := isFn_wall (𝕜 := 𝕜) h
    have k (α) : IsFn 𝕜 fun z : P => coeff α (taylor z fun y => a (coord y)) := by
      obtain ⟨c, -, e⟩ := Leaf.isWall a h
      have u (i) := (isFn_algebraMap (c.2 i)).mul (isFn_coord (P := P) (𝕜 := 𝕜) i)
      simp only [e, Algebra.smul_def, (isFn_algebraMap c.1).taylor_fun_add (.sum fun i _ => u i), taylor_sum fun i _ => u i,
        (isFn_algebraMap (𝕜 := 𝕜) _).taylor_fun_mul (isFn_coord _), taylor_const, taylor_coord, map_add, map_sum, MvPowerSeries.coeff_C_mul,
        MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
      exact (t (fun _ => isFn_algebraMap _) isFn_zero).add (.sum fun i _ =>
        (isFn_algebraMap _).mul ((t (fun _ => isFn_coord i) isFn_zero).add (t (fun _ => isFn_one) isFn_zero)))
    simp only [w.taylor_inv (wall_ne_zero h _)]
    induction α using WellFoundedLT.induction with | _ α ih
    simp only [MvPowerSeries.coeff_inv α, w.constantCoeff_taylor]
    exact t (fun _ => isFn_wall_inv h) ((isFn_wall_inv h).neg.mul (.sum fun x _ => t (fun l => (k _).mul (ih _ l)) isFn_zero))
  | add f g a b u v => simpa only [a.taylor_fun_add b, map_add] using (u α).add (v α)
  | mul f g a b u v => simp only [a.taylor_fun_mul b, MvPowerSeries.coeff_mul]; exact .sum fun _ _ => (u _).mul (v _)

theorem coeff_mem (a : IsFn 𝕜 f) (h : 𝕜.Has z) (α) : coeff α (taylor z f) ∈ 𝕜 := (a.coeff_taylor α).apply_mem h

theorem eq_zero_of_disc (a : IsFn 𝕜 f) {r : ℝ≥0} (h : 0 < r) (e : ∀ y ∈ disc z r, f y = 0) : f = 0 := by
  obtain ⟨p, s, k⟩ := isFn_iff_quotient.1 a
  simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map] at k
  have e : p.map (algebraMap _ Cl) = 0 := poly_ext z h fun y m => by rw [← k, e y m]; simp
  exact funext (by simpa [e] using k)

end IsFn

variable (𝕜) in
def taylorHom (z : P) : Fn 𝕜 P →+* MvPowerSeries (Var P) Cl where
  toFun f := taylor z f
  map_one' := (taylor_const z 1).trans (map_one _)
  map_zero' := (taylor_const z 0).trans (map_zero _)
  map_mul' f g := (mem_Fn.1 f.2).taylor_mul (mem_Fn.1 g.2) z
  map_add' f g := (mem_Fn.1 f.2).taylor_add (mem_Fn.1 g.2) z

end SteinbergRankThree.Half
