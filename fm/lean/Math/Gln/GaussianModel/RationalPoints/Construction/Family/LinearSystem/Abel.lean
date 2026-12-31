import Gln.GaussianModel.RationalPoints.Construction.Family.LinearSystem.Sections

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finsupp Filter Roch
variable {k : Type} [Field k] [Ground k] {D E : M k →₀ ℤ} {a : ℤ} {f : M k → k} {u : M k} {c : k}

namespace Roch
open Polynomial

theorem exists_norm {d} (h : IsForm d f) : ∃ P : k[X], ∀ᶠ p in cofinite, f p * f (-p) = P.eval (pen p 1) := by
  let : DecidableEq (Idx (M k)) := fun _ _ => isTrue rfl
  obtain ⟨A, B, -, e⟩ := h.exists_polynomials (0 : Unit → M k) ()
  replace e : ∀ x y h, f (.mk x y h) = A.eval x + y * B.eval x := e
  exact ⟨A ^ 2 - (X ^ 3 - X) * B ^ 2, eventually_mk 0 fun x y h _ _ _ => by simp [e, ← h]; ring⟩

theorem eq_C_of_lim {P : k[X]} (h : Lim (fun p : M k => P.eval (pen p 1)) 0 c) : P = C c := by
  induction P using recOnHorner generalizing c with
  | M0 => simp [Lim.unique (f := fun _ => 0) (by simpa using h) (.const (u := 0) (0 : k))]
  | MC P a _ _ ih => rw [ih (by simpa using h.sub (.const a))]; simp
  | MX P n ih => exact (n (by simpa using ih ((h.mul lim_invXCoord).congr (eventually_mk 0 fun x y _ _ n _ => by simp [invXCoord, n])))).elim

theorem exists_polynomial (h : ∀ u, ∃ c, Lim f u c) {P Q : k[X]} (n : Q ≠ 0) (e : ∀ᶠ p in cofinite, Q.eval (pen p 1) * f p = P.eval (pen p 1)) :
    ∃ R : k[X], ∀ᶠ p in cofinite, R.eval (pen p 1) = f p := by
  induction d : Q.natDegree generalizing P Q with
  | zero =>
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 d
    exact ⟨C c⁻¹ * P, e.mono fun p e => by simp [← e, C_ne_zero.1 n]⟩
  | succ j ih =>
    obtain ⟨x, r⟩ := IsAlgClosed.exists_root Q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨y, q⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) two_pos
    have l (P : k[X]) : Lim (fun p : M k => P.eval (pen p 1)) (.mk x y q) (P.eval x) := by
      induction P using Polynomial.induction_on' with
      | add _ _ a b => simpa using a.add b
      | monomial j a => simpa using (Lim.const a).mul ((lim_affine (isForm_pencil 1) (M.mk_ne_zero q)).pow j)
    obtain ⟨c, hc⟩ := h (.mk x y q)
    have r' : P.IsRoot x := by simpa [r.eq_zero] using ((l P).congr e).unique ((l Q).mul hc)
    obtain ⟨P, rfl⟩ := dvd_iff_isRoot.2 r'
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 r
    replace n := right_ne_zero_of_mul n
    refine ih (P := P) n (e.mp (eventually_mk x fun _ _ _ n _ _ => by simp [mul_assoc, sub_eq_zero, n])) ?_
    rw [natDegree_mul (X_sub_C_ne_zero x) n, natDegree_X_sub_C] at d; omega

theorem liouville (h : ∀ u, Lim f u (f u)) (u) : f u = f 0 := by
  have l (u) := (h u).sub (.const (f 0))
  have N (u) := (l u).mul ((l (-u)).comp (-·) rfl neg_injective)
  have t := (neg_injective (G := M k)).tendsto_cofinite
  obtain ⟨d, b, B, n, A⟩ := (l 0).regularAt
  obtain ⟨P, hP⟩ := exists_norm A
  obtain ⟨Q, hQ⟩ := exists_norm B
  replace n := B.eventually_ne_zero n
  obtain ⟨R, e⟩ := exists_polynomial (fun u => ⟨_, N u⟩) (P := P) (Q := Q)
    (fun z => let ⟨p, a, b, c⟩ := (n.and ((t.eventually n).and hQ)).exists; mul_ne_zero a b (by rw [c, z, eval_zero]))
    (by filter_upwards [hP, hQ] with p a b; rw [← a, ← b]; ring)
  obtain rfl := eq_C_of_lim ((N 0).congr e)
  by_contra z
  replace z := (l u).ne_zero (sub_ne_zero.2 z)
  obtain ⟨p, a, b, c⟩ := (z.and ((t.eventually z).and e)).exists
  exact mul_ne_zero a b (by rw [← c]; simp)

end Roch

theorem mem_sec_zero : f ∈ Sec 0 ↔ ∃ c, f = fun _ => c :=
  ⟨fun h => ⟨_, funext (liouville fun u => pole_zero.1 (mem_sec.1 h u))⟩, fun ⟨c, e⟩ => e ▸ const_mem_sec c⟩

theorem sec_zero : Sec (0 : M k →₀ ℤ) = 1 := by ext; rw [mem_sec_zero, Submodule.mem_one]; exact exists_congr fun _ => eq_comm

theorem two_torsion_eq : {p : M k | 2 • p = 0} = {0, .mk 0 0 (by simp), .mk 1 0 (by simp), .mk (-1) 0 (by norm_num)} := by
  ext p; cases p using M.cases <;> simp [two_smul_mk]; grind

theorem ncard_two_torsion : {p : M k | 2 • p = 0}.ncard = 4 := by
  have := Ground.two_ne (k := k)
  rw [two_torsion_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair] <;> simp [eq_comm (a := (0 : M k))]; grind

theorem Roch.zsmul_surjective_of_ne (n : a • u ≠ 0) : Function.Surjective fun p : M k => a • p := fun q => by
  cases q using M.cases with | zero => exact ⟨0, by simp⟩ | mk x y h => ?_
  by_contra! z
  have z' (p : M k) : a • p ≠ -.mk x y h := fun e => z (-p) (by rw [smul_neg, e, neg_neg])
  have (p : M k) : pen (a • p) 1 - x * pen (a • p) 0 ≠ 0 := by
    specialize z p; specialize z' p; generalize a • p = r at z z'
    cases r using M.cases <;> simp at z z' ⊢; grind
  have e := liouville (fun p => lim (RegularAt.comp (φ := fun p : M k => a • p)
    (.of_forms (isForm_pencil 0) ((isForm_pencil 1).sub ((isForm_pencil 0).const_mul x)) (this p)) (by fun_prop))) u
  exact div_ne_zero (pencil_zero_eq_one n ▸ one_ne_zero) (this u) (e.trans (by simp))

theorem zsmul_surjective (h : a ≠ 0) : Function.Surjective fun p : M k => a • p := by
  induction d : a.natAbs using Nat.strong_induction_on generalizing a with | _ j ih
  obtain ⟨b, rfl | rfl⟩ := a.even_or_odd'
  · obtain ⟨u, n⟩ := (eventually_mk (P := fun p : M k => 2 • p ≠ 0) 0 fun _ _ h _ _ => (two_smul_mk h).not.2).exists
    simpa only [mul_smul, Function.comp_def] using (zsmul_surjective_of_ne (a := 2) (u := u) (mod_cast n)).comp (ih _ (by omega) (a := b) (by omega) rfl)
  · have : (2 : ℤ) • M.mk (0 : k) 0 (by simp) = 0 := mod_cast (two_smul_mk _).2 rfl
    exact zsmul_surjective_of_ne (u := .mk 0 0 (by simp)) (by rw [add_smul, mul_comm, mul_smul, this]; simp)

theorem finite_torsion (h : a ≠ 0) : {p : M k | a • p = 0}.Finite := by
  obtain ⟨u, e⟩ := zsmul_surjective h (.mk (0 : k) 0 (by simp))
  obtain ⟨m, d, n, F, -⟩ := Morphism.exists_forms (φ := fun p : M k => a • p) (by fun_prop) u (isForm_pencil 0) (isForm_pencil 0)
  exact (eventually_cofinite.1 (F.eventually_ne_zero (p := u) (by simp_all))).subset (by simp +contextual)

namespace Roch

variable (k) in
def principal : AddSubgroup (M k →₀ ℤ) where
  carrier := {E | ∃ m ∈ Sec E, ∀ p, m p ≠ 0}
  zero_mem' := ⟨_, const_mem_sec 1, by simp⟩
  add_mem' := fun ⟨_, a, n⟩ ⟨_, b, n'⟩ => ⟨_, mul_mem_sec a b, fun p => mul_ne_zero (n p) (n' p)⟩
  neg_mem' := fun ⟨_, a, n⟩ => ⟨_, inv_mem_sec a n, by simpa⟩

theorem opposite_mem_principal (q : M k) : single 0 2 - single q 1 - single (-q) 1 ∈ principal k := by
  classical
  obtain rfl | n := eq_or_ne q 0
  · simp only [neg_zero, ← single_sub]; simp
  suffices ∀ u, ∃ c ≠ 0, Pole (pen · 1 - pen q 1) u ((single 0 2 - single q 1 - single (-q) 1 : M k →₀ ℤ) u) c by
    choose m a b using this; exact ⟨m, (of_poles b).1, a⟩
  intro u
  obtain rfl | z := eq_or_ne u 0
  · exact ⟨1, one_ne_zero, by simpa [Pole, single_apply, n, sub_mul] using lim_x.sub ((Lim.const (pen q 1)).mul (lim_unif.pow 2))⟩
  by_cases e : q = u ∨ q = -u
  · refine (lim_x_sub z).imp fun c h => ⟨h.1, h.2.congr (.of_forall fun p => ?_)⟩
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    obtain rfl | rfl := e <;> simp [single_apply, z.symm] <;> split_ifs <;> simp [div_eq_mul_inv]
  · push Not at e
    refine ⟨pen u 1 - pen q 1, ?_, by simpa [single_apply, z.symm, e, neg_eq_iff_eq_neg, pole_zero] using (lim_affine (isForm_pencil 1) z).sub (.const (pen q 1))⟩
    cases u using M.cases <;> cases q using M.cases <;> simp at n z e ⊢; grind

theorem pair_mem_principal {p q r : M k} (e : p + q = r + r) : single r 2 - single p 1 - single q 1 ∈ principal k := by
  obtain ⟨m, h, n⟩ := opposite_mem_principal (p - r)
  obtain rfl : q = r - p + r := by grind
  exact ⟨fun p => m (p + -r), by simpa [mapDomain_sub] using add_mem_sec h (-r), fun _ => n _⟩

end Roch

theorem exists_unit_sec (h : E.degree = 0) (h' : divSum E = 0) : ∃ m ∈ Sec E, ∀ p, m p ≠ 0 := by
  let c := QuotientAddGroup.mk' (Roch.principal k)
  let ψ := AddMonoidHom.mk' (fun p : M k => c (single p 1) - c (single 0 1)) fun p q => by
    obtain ⟨r, e⟩ := zsmul_surjective two_ne_zero (p + q)
    simp only [two_smul] at e
    have a : c _ = 0 := (QuotientAddGroup.eq_zero_iff _).2 (pair_mem_principal e.symm)
    have b : c _ = 0 := (QuotientAddGroup.eq_zero_iff _).2 (pair_mem_principal ((add_zero _).trans e.symm))
    simp only [map_sub] at a b; grind
  have : c = ψ.comp divSum + (zmultiplesHom _ (c (single 0 1))).comp Finsupp.degree := by ext p; simp [ψ]
  exact (QuotientAddGroup.eq_zero_iff _).1 (show c E = 0 by rw [this]; simp [h, h'])

end GaussianFoundations.Points.Construction
