import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.FormalSheaf
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
namespace FormsAsCovers.Tests
open Grand Grand.GradedComplexes Grand.Variety Grand.Limit FormsAsCovers.Graph Filter Polynomial
open QuaternionForms (Rk)

theorem coeff_logPoly {n : ℕ} (h : 2 ≤ n) : (exists_logPoly n).choose.coeff 0 = 1 := by
  have z : (DualNumber.eps : DualNumber ℝ) ^ 2 = 0 := by simp [sq]
  have := (exists_logPoly n).choose_spec _ _ (pow_eq_zero_of_le h z)
  rw [← neg_sq] at z
  rw [nilLog_eq ⟨_, z⟩ (by simp [IsNilpotent.exp_eq_sum z, Finset.sum_range_succ, sub_eq_add_neg])] at this
  generalize (exists_logPoly n).choose = p at this
  rw [← X_mul_divX_add p, map_add, map_mul, aeval_X, aeval_C] at this
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using congr(($this).snd).symm

theorem Sheaves.todd_const {P : Type} {T : Sheaves P} {Q : T.Ob → Prop} {u t c} (m : u ∈ T.Div) (q : ∀ M, Q M → Q (T.twist (-u) M)) (h : ∀ M, Q M → t M = c) (M) (k : Q M) :
    T.act (T.todd u) t M = c := by
  suffices ∀ p : ℝ[X], T.act (aeval (1 - T.shift (-u)) p) t M = p.coeff 0 * c by rw [todd, this, coeff_logPoly (by have := T.one_le; omega), one_mul]
  intro p
  induction p using Polynomial.induction_on generalizing M with
  | C a => simp [h M k, -AddMonoidAlgebra.coe_algebraMap]
  | add _ _ a b => simp [a M k, b M k, add_mul]
  | monomial n a ih =>
    rw [pow_succ', mul_left_comm, map_mul, map_mul, aeval_X, map_sub, map_one, Module.End.mul_apply, LinearMap.sub_apply, Pi.sub_apply, act_shift (neg_mem m),
      ih _ (q M k), Module.End.one_apply, ih M k]; simp

theorem leading_diff {A : Type} [CommRing A] {p : A[X]} {n : ℕ} (h : p.natDegree ≤ n + 1) (u : A) :
    (p - taylor (-u) p).natDegree ≤ n ∧ (p - taylor (-u) p).coeff n = (n + 1) * u * p.coeff (n + 1) := by
  have e k (l : n ≤ k) : (p - taylor (-u) p).coeff k = (k + 1) * u * p.coeff (k + 1) := by
    rw [coeff_sub, taylor_coeff, eval_eq_sum_range' (n := 2) ((natDegree_hasseDeriv_le ..).trans_lt (by omega))]
    simp [Finset.sum_range_succ, hasseDeriv_coeff, add_comm 1]; ring
  exact ⟨natDegree_le_iff_coeff_eq_zero.2 fun k l => by rw [e k l.le, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero], e n le_rfl⟩

theorem Sheaves.op_top {P G A : Type} [AddCommGroup G] [CommRing A] {T : Sheaves P} (u : G →+ P → ℝ) (m : ∀ g, u g ∈ T.Div) (c : G →+ A) (Λ : A →+ ℝ) {M} (l : List G)
    {t : T.Ob → ℝ} {p : A[X]} (d : p.natDegree ≤ l.length) (h : ∀ g, t (T.twist (u g) M) = Λ (p.eval (c g))) (g) :
    T.op (l.map fun g => .X (u g)).prod t (T.twist (u g) M) = Λ (l.length.factorial * (l.map c).prod * p.coeff l.length) := by
  have tw a g : T.twist (-u a) (T.twist (u g) M) = T.twist (u (g - a)) M := by rw [← T.twist_add (neg_mem (m a)) (m g), map_sub, neg_add_eq_sub]
  have flat (l : List G) {t x} (h : ∀ g, t (T.twist (u g) M) = x) : ∀ g, T.act (l.map fun g => T.todd (u g)).prod t (T.twist (u g) M) = x := by
    induction l with
    | nil => simpa
    | cons a l ih => simpa using todd_const (Q := fun N => ∃ g, T.twist (u g) M = N) (c := x) (m a) (by rintro _ ⟨g, rfl⟩; exact ⟨_, (tw a g).symm⟩) (by simpa using ih)
  rw [op, AlgHom.comp_apply, map_list_prod, List.map_map]
  simp only [Function.comp_def, MvPolynomial.aeval_X, log, List.prod_map_mul]
  rw [mul_comm, map_mul]
  refine flat l ?_ g
  induction l generalizing t p with
  | nil => obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 d); simpa using h
  | cons a l ih =>
    intro g
    rw [List.map_cons, List.prod_cons, mul_comm, map_mul]
    refine (ih (leading_diff d (c a)).1 (fun g => ?_) g).trans (congrArg Λ ?_)
    · simp [act_shift (neg_mem (m a)), tw, h, taylor_eval, -map_sub, map_sub T.act, map_sub Λ, map_sub c, ← sub_eq_add_neg]
    · rw [(leading_diff d _).2]; simp [Nat.factorial_succ]; ring

theorem Sheaves.todd_op_top {P G A : Type} [AddCommGroup G] [CommRing A] {T : Sheaves P} (u : G →+ P → ℝ) (m : ∀ g, u g ∈ T.Div) (c : G →+ A) (Λ : A →+ ℝ) {M} {d : ℕ}
    {t : T.Ob → ℝ} (h : ∀ g, t (T.twist (u g) M) = Λ (c g ^ d)) (z : G) (l : Fin d → G) :
    T.act (T.todd (u z)) (T.op (∏ i, .X (u (l i))) t) M = d.factorial * Λ (∏ i, c (l i)) := by
  refine todd_const (Q := fun N => ∃ g, T.twist (u g) M = N) (m z) ?_ ?_ _ ⟨0, by rw [map_zero, T.twist_zero]⟩ <;> rintro _ ⟨g, rfl⟩
  · exact ⟨-z + g, by rw [map_add, T.twist_add (m _) (m _), map_neg]⟩
  · have := op_top u m c Λ (M := M) (.ofFn l) (t := t) (p := X ^ d) (by simpa using natDegree_X_pow_le d) (by simpa using h) g
    rwa [List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn, List.length_ofFn, coeff_X_pow_self, mul_one, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at this

theorem Cox.chi_twist_isoClass {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
    {𝔸 : RamanujanBound.Axes 𝒜 r} [Module ℝ G] [Ring R] [RamanujanBound.BigLength R] (N : 𝔸.Mod R) (g) : ((ob N).twist g).out.obj.chi 0 = N.obj.chi g := by
  rw [twist_isoClass]; exact (congrFun (chi_congr ((RamanujanBound.isFin _).ι.mapIso (outIso _))) 0).trans ((chi_twist 0).trans (by rw [zero_add]; rfl))

namespace Stage
variable {K P : Type} [GaussianFoundations.Laurent.OpField K] [Algebra ℚ K] {d : ℕ} [Meets d P] {u : P → ℝ} (m : u ∈ units P)

section
include m

theorem cl_poles : cl (u ⊔ 0) = cl (-u ⊔ 0) := sub_eq_zero.1 ((cl_parts u).symm.trans (Meets.cl_unit m))

theorem cl_poles_mul {f : P → ℝ} (h : IsDivisor f) (z : ∀ p, u p ≤ 0 → f p = 0) : cl (u ⊔ 0) * cl f = 0 :=
  cl_poles m ▸ cl_mul_cl ((IsDivisor.of_unit m).neg.max .zero) h fun p => (le_total 0 (u p)).imp (fun _ => by simpa) (z p)

theorem volume_poles (U : P → ℝ) : volume (u ⊔ 0 + U) - volume U = deg (cl (u ⊔ 0) * cl U ^ d) / d.factorial := by
  have z := cl_poles_mul m (f := u ⊔ 0) ((IsDivisor.of_unit m).max .zero) (by simp)
  have e (n : ℕ) : (cl (u ⊔ 0) + cl U) ^ (n + 1) - cl U ^ (n + 1) = (n + 1) • (cl (u ⊔ 0) * cl U ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => linear_combination (cl (u ⊔ 0) + cl U) * ih + (n + 1) * cl U ^ n * z
  rw [volume, volume, ← sub_div, ← map_sub, map_add, e, map_nsmul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]

end

section
variable {A : Set P} {Y : Space A} {B R : Type} [Ring B] {F : Filtration Y (d + 1) B} {H : Y.Convex} [Ring R] [RamanujanBound.BigLength R] (N : (F.axes H).Mod R)
  (Λ : Graph.Cycle P →ₗ[ℝ] ℝ)

def IsPower (g : Y.under H) : Prop := ∀ U : P → ℝ, IsDivisor U → g.1 = U ∘ Subtype.val → N.obj.chi g = Λ (cl U ^ d)

variable {N Λ}

theorem isPower_all {V : P → ℝ} (v : IsDivisor V) (q : V ∘ Subtype.val = H.1) (Z : Y.under H)
    (h : ∀ g : Y.under H, g.1 ∈ Y.Convex → g.1 - Z ∈ Y.Convex → IsPower N Λ g) (g) : IsPower N Λ g := fun U u e => by
  obtain ⟨p, -, w⟩ := RamanujanBound.Axes.exists_chi_poly _ _ N g
  obtain ⟨p', w'⟩ : ∃ p : ℝ[X], ∀ t : ℝ, Λ (cl (t • V + U) ^ d) = p.eval t :=
    ⟨∑ i ∈ .range (d + 1), monomial i (Λ (cl V ^ i * cl U ^ (d - i) * d.choose i)), fun t => by simp [add_pow, _root_.smul_pow, eval_finsetSum, mul_comm (t ^ _)]⟩
  have large (g : Y.under H) : ∀ᶠ j : ℤ in atTop, g.1 + j • H.1 ∈ Y.Convex := let ⟨c, k, _⟩ := g.2
    (tendsto_intCast_atTop_atTop.eventually_ge_atTop c).mono fun j l => by convert add_mem k (Y.Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; module
  obtain ⟨j, l⟩ := eventually_atTop.1 ((large g).and (large (g - Z)))
  have same (i : ℤ) (k : j ≤ i) : p.eval (i : ℝ) = p'.eval (i : ℝ) := by
    rw [← w, ← w']
    refine h _ (l i k).1 (show g.1 + i • H.1 - Z ∈ _ by rw [add_sub_right_comm]; exact (l i k).2) _ ((v.const_mul i).add u) (funext fun p => ?_)
    change g.1 p + i • H.1 p = _
    simp [e, ← q, add_comm]
  obtain rfl := p.eq_of_infinite_eval_eq p' (Set.infinite_of_injective_forall_mem (f := fun i : ℕ => ((j + i : ℤ) : ℝ)) (fun _ _ => by simp) fun i => same _ (by simp))
  simpa using (w 0).trans (w' _).symm

theorem res_top [Algebra ℚ R] (all : ∀ g, IsPower N Λ g) {Z : P → ℝ} (z : IsDivisor Z ∧ Z ∘ Subtype.val ∈ Y.under H) {U : Fin d → P → ℝ}
    (k : ∀ i, IsDivisor (U i) ∧ U i ∘ Subtype.val ∈ Y.under H) : (F.sheaves H R).act ((F.sheaves H R).todd (Z ∘ Subtype.val))
      ((F.sheaves H R).op (∏ i, .X (U i ∘ Subtype.val)) fun M => (Cox.IsomorphismClass.out M).obj.chi 0) (Cox.ob N) = d.factorial * Λ (∏ i, cl (U i)) := by
  let G : AddSubgroup (P → ℝ) := .ofSub {U | IsDivisor U ∧ U ∘ Subtype.val ∈ Y.under H} ⟨0, .zero, zero_mem _⟩
    fun _ a _ b => ⟨a.1.add b.1.neg, (Y.under H).add_mem a.2 ((Y.under H).neg_mem b.2)⟩
  have div (U : G) : U.1 ∘ Subtype.val ∈ (F.sheaves H R).Div := (F.cox H).mem_div.2 ⟨⟨_, U.2.2⟩, rfl⟩
  exact Sheaves.todd_op_top (T := F.sheaves H R) (.mk' (fun U : G => U.1 ∘ Subtype.val) fun _ _ => rfl) div (cl.toAddMonoidHom.comp G.subtype) Λ.toAddMonoidHom
    (fun U => (Cox.chi_twist_isoClass N _).trans (all _ U U.2.1 (congrArg Subtype.val ((F.cox H).deg_ord ⟨_, U.2.2⟩)))) ⟨Z, z⟩ fun i => ⟨U i, k i⟩

end

variable {S : ℕ → Stage K P} (big : ∃ D Q, Near S D Q ∧ 0 < volume (D ⊔ 0)) {φ : ∀ n, (S n).E} (e : ∀ᶠ n in late, ((S n).val · (φ n)) = u) {A : Set P}
  (h : ∀ p, p ∈ A ↔ u p ≤ 0)

omit [Algebra ℚ K] in
include m e in
theorem unit_mem : (fun n => (S n).X.unit (φ n)) ∈ (tower S big).secOn A (u ·) := ⟨u, fun _ => le_rfl, (Tower.mem_sec (T := tower S big) (Q := fun n G => G (φ n))
  ⟨.of_unit m, fun n => ⟨{φ n}, by simp, rfl⟩, .of_eq e⟩).2 (.of_mem fun n => (S n).X.unit_mem fun _ => le_rfl)⟩

theorem vanishes : (isFibre big m e h).filtration.Vanishes fun p => -u p :=
  ⟨(isFibre big m e h).unit, fun p => neg_nonneg.2 ((h p).1 p.2), Filtration.sec_mono _ (fun _ => (neg_neg _).ge) (unit_mem m big e)⟩

theorem N_sub (D : A → ℝ) : (isFibre big m e h).fibreMod.N (D - fun p : A => -u p) =
    ((isFibre big m e h).fibreMod.N D).map (DistribSMul.toLinearMap _ _ (isFibre big m e h).filtration.X.1) := by
  obtain ⟨s, k, o⟩ : ∃ s ∈ (tower S big).secOn A (-u ·), (isFibre big m e h).filtration.X.1 * s = 1 :=
    ⟨_, unit_mem (neg_mem m) big (φ := -φ) (e.mono fun _ e => by ext; simp [← e]),
      funext fun n => show (S n).X.unit (φ n) * (S n).X.unit (-φ n) = 1 by rw [← AddChar.map_add_eq_mul]; simp⟩
  generalize (isFibre big m e h).fibreMod = W
  exact le_antisymm (fun x p => ⟨s • x, W.mono (fun _ => by simp) (W.smul k p), by rw [DistribSMul.toLinearMap_apply, smul_smul, o, one_smul]⟩)
    (Submodule.map_le_iff_le_comap.2 fun _ p => W.mono (neg_add_eq_sub ..).le (W.smul (vanishes m big e h).mem p))

theorem Rk_sub {U : P → ℝ} (div : IsDivisor U) (c : U ∘ Subtype.val ∈ ((tower S big).space.onSet A).Convex) : (Rk ((isFibre big m e h).fibreMod.N (U ∘ Subtype.val))
    ((isFibre big m e h).fibreMod.N (U ∘ Subtype.val - fun p : A => -u p))).toReal = deg (cl (u ⊔ 0) * cl U ^ d) / d.factorial := by
  have f := isFibre big m e h
  obtain ⟨V, ⟨Q, n⟩, q : (fun p : A => V p) = _⟩ := c
  have := congrArg ENNReal.toReal (f.Rk_Γ n)
  rw [ENNReal.toReal_add (f.Rk_ne_top n fun _ => le_rfl) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Tower.vol_nonneg n),
    ENNReal.toReal_ofReal (Tower.vol_nonneg (Tower.add _ f.near n))] at this
  obtain ⟨c, dvd⟩ := sub_dvd_pow_sub_pow (cl V) (cl U) d
  have z := cl_poles_mul m (f := V - U) (n.1.isDivisor.sub div) fun p l => sub_eq_zero.2 (congrFun q ⟨p, (h p).2 l⟩)
  rw [map_sub] at z
  rw [N_sub m big e h, ← q, ← show cl (u ⊔ 0) * cl V ^ d = cl (u ⊔ 0) * cl U ^ d by linear_combination c * z + cl (u ⊔ 0) * dvd, ← volume_poles m]
  exact eq_sub_of_add_eq this

theorem exists_formal (H : ((tower S big).space.onSet A).Convex) (top : ∀ g : Space.under H, ∃ U ∈ ((tower S big).space.onSet A).Convex, g ≤ U)
    (mem : (fun p : A => -u p) ∈ Space.under H) : ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : RamanujanBound.BigLength R)
      (O : ((vanishes m big e h).hat.sheaves H R).Formal fun p => -u p), ∀ U : Fin d → P → ℝ, (∀ i, IsDivisor (U i) ∧ U i ∘ (↑) ∈ Space.under H) →
      O.res (fun p => -u p) (Sheaves.op _ (∏ i, .X (U i ∘ (↑))) fun M => (Cox.IsomorphismClass.out M).obj.chi 0) = deg (cl (-u ⊔ 0) * ∏ i, cl (U i)) := by
  have f := isFibre big m e h
  have v := vanishes m big e h
  obtain ⟨R, _, _, _, O, k⟩ := f.fibreMod.exists_formal v H Rk top (by rintro D _ ⟨U, ⟨Q, u⟩, rfl⟩; exact f.Rk_ne_top u)
  obtain ⟨N, eq, k⟩ := k ⟨⟨_, mem⟩, v.nonneg, 1, by simp⟩
  obtain ⟨V, ⟨_, n⟩, q⟩ := H.2
  have all := isPower_all (N := N) (Λ := (d.factorial : ℝ)⁻¹ • deg ∘ₗ .mulLeft ℝ (cl (u ⊔ 0))) n.1.isDivisor q ⟨_, mem⟩ fun g a b U div w =>
    (k g a b).trans (by rw [w] at a ⊢; exact (Rk_sub m big e h div a).trans (div_eq_inv_mul ..))
  refine ⟨R, _, _, _, O, fun U k => (congrArg (Sheaves.act _ _ _) eq).trans ((res_top all (Z := -u) ⟨(IsDivisor.of_unit m).neg, mem⟩ k).trans ?_)⟩
  simp [cl_poles m, Nat.factorial_ne_zero]

end Stage
end FormsAsCovers.Tests
