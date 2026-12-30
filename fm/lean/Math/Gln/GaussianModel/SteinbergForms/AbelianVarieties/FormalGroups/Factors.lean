import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.NormalCoordinates

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Function Matrix Formal MvPowerSeries
open scoped Classical
set_option linter.unusedSectionVars false

variable {V ι κ M σ : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} {φ : Qbar →+* Qbar} {P : QPlace} {Λ Λ' Λ'' : Submodule ℤ V} {X : Model A Λ P} {Y : Model A Λ' P} {i : ι}

namespace Germ
variable {R S : Type*} [CommRing R] [CommRing S]

def keep (s : Set ι) : Germ ι ι R := ⟨fun i => if i ∈ s then .X i else 0, by simp [apply_ite constantCoeff]⟩

theorem keep_apply (s i) : (keep s : Germ ι ι R) i = if i ∈ s then .X i else 0 := rfl
@[simp] theorem map_keep (j : R →+* S) (s : Set ι) : (keep s).map j = keep s := by ext1; simp [keep_apply, apply_ite (MvPowerSeries.map j)]
theorem keep_comp (s) (x : Germ σ ι R) (i) : (keep s).comp x i = if i ∈ s then x i else 0 := by simp [keep_apply, apply_ite x.pull]
theorem ofMatrix_diagonal (a : ι → R) (i) : ofMatrix (diagonal a) i = a i • .X i := by simp [ofMatrix_apply, diagonal]

theorem coeff_keep {s : Set ι} {f : MvPowerSeries ι R} {d} (h : coeff d ((keep s).pull f) ≠ 0) (m : i ∈ d.support) : i ∈ s := by
  contrapose! h
  rw [pull_eq, show ⇑(keep s : Germ ι ι R) = (fun i => if i ∈ s then (1 : R) else 0) • MvPowerSeries.X by ext1; simp [keep_apply],
    ← rescale_eq_subst, coeff_rescale, Finsupp.prod, Finset.prod_eq_zero m (by simp_all), zero_mul]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {c : ℕ → K}

theorem axis_typical (i : ι) : (proj fun _ => i).pull (typical p c ()) = typical p c i :=
  eq_typical (by simp [coeff_axis, PowerSeries.coeff, coeff_typical]) fun d z => (coeff_axis ..).trans <| ite_eq_right_iff.2 fun e =>
    coeff_typical_eq_zero fun ⟨j, h⟩ => z ⟨j, by rw [Finsupp.single_injective _ h, ← e]⟩

theorem pull_typical {x : Germ σ ι K} {k} (h : x i = .X k) : x.pull (typical p c i) = (proj fun _ => k).pull (typical p c ()) := by
  rw [← axis_typical, ← comp_pull]; congr 2; ext1; simpa

theorem pull_typical_zero {x : Germ σ ι K} (h : x i = 0) : x.pull (typical p c i) = 0 := by
  rw [← axis_typical, ← comp_pull, show (proj fun _ : Unit => i).comp x = 0 by ext1; simpa, zero_pull, ← coeff_zero_eq_constantCoeff_apply,
    coeff_typical_eq_zero (by simp [NeZero.ne p]), map_zero]

end Germ

@[simp] theorem typical_zero {K : Type} [Field K] (p) (i : ι) : typical p (fun _ => (0 : K)) i = 0 := Function.extend_zero _

namespace Model
variable {T U : Matrix ι ι Qbar} {ψ χ : Germ ι ι P.ring}

theorem Lifts.comp {Z : Model A Λ'' P} (a : Y.Lifts Z U χ) (b : X.Lifts Y T ψ) : X.Lifts Z (U * T) (χ.comp ψ) := by
  rw [Lifts, Germ.map_comp, ← Germ.comp_assoc, a, Germ.comp_assoc, b, ← Germ.comp_assoc, Germ.ofMatrix_comp]

variable (X) in
theorem log_cancel {x y : Germ σ ι P.ring} (h : X.log.comp (x.map P.ring.subtype) = X.log.comp (y.map P.ring.subtype)) : x = y :=
  Germ.map_injective P.ring.subtype_injective (Germ.comp_cancel X.isUnit_jacobian h)

theorem Lifts.unique (a : X.Lifts Y T ψ) (b : X.Lifts Y T χ) : ψ = χ := Y.log_cancel (a.trans b.symm)

theorem Lifts.pt (h : X.Lifts Y T ψ) (x : X.law.Pt σ) (k) : (Y.isLog k).pt ⟨ψ.comp x.germ⟩ = ∑ i, T k i • (X.isLog i).pt x := by
  rw [Law.IsLog.pt_apply, ← Germ.comp_apply, Germ.map_comp, ← Germ.comp_assoc, h, Germ.comp_assoc, Germ.ofMatrix_comp_apply]; rfl

theorem Lifts.isHom (h : X.Lifts Y T ψ) : X.law.IsHom Y.law ψ := Law.isHom_of fun x y => Y.log_cancel <| Germ.ext fun k => by
  have : (Y.isLog k).pt ⟨ψ.comp (⟨x⟩ + ⟨y⟩ : X.law.Pt _).germ⟩ = (Y.isLog k).pt (⟨ψ.comp x⟩ + ⟨ψ.comp y⟩) := by
    rw [h.pt, map_add, h.pt ⟨x⟩, h.pt ⟨y⟩]; simp only [map_add, smul_add, Finset.sum_add_distrib]
  simpa only [Law.IsLog.pt_apply, Law.Pt.germ_add, Germ.comp_apply] using this

variable (X) in
theorem lifts_mul (k : ℕ) : X.Lifts X (diagonal fun _ => k) (X.law.mul k) := Germ.ext fun i =>
  (map_zsmul (X.isLog i).pt ..).trans (by simp [Law.IsLog.pt_apply, Germ.ofMatrix_diagonal, Nat.cast_smul_eq_nsmul])

theorem Lifts.isUnit {a : ι → Qbar} (h : X.Lifts X (diagonal a) ψ) (u : ∀ i, P.v (a i) = 1) : IsUnit (jacobian ψ) := by
  have e := congr((jacobian ⇑$h).det)
  simp only [Germ.jacobian_comp, det_mul, mul_comm (jacobian X.log).det, Germ.jacobian_ofMatrix, det_diagonal] at e
  refine (isUnit_iff_isUnit_det _).2 (P.isUnit_iff.2 ((congrArg P.v ((P.ring.subtype.map_det _).trans
    ((X.isUnit_jacobian.map detMonoidHom).mul_right_cancel e))).trans (by simp [u])))

variable (X) in
theorem isUnit_mul {k : ℕ} (c : k.Coprime P.p) : IsUnit (jacobian (X.law.mul k)) := (X.lifts_mul k).isUnit fun _ => P.v_natCast_eq.2 c

end Model

namespace Torus.Power
variable (α : A.Power κ M) {c : (M →+* Qbar) → ℕ → Qbar} {b b' : κ → V}

variable (φ P c) in
def normalLog : Germ ι ι Qbar := ⟨fun i => α.series φ P.p c (α.type i) (α.col i), fun _ => coeff_series_eq_zero (by simp [P.prime.ne_zero]) _⟩

theorem normalLog_apply (i) : α.normalLog φ P c i = α.series φ P.p c (α.type i) (α.col i) := rfl

theorem normal_iff : α.Normal φ X b c ↔ X.log = (Germ.ofMatrix (α.base b)).comp (α.normalLog φ P c) := by
  simp only [Germ.ext_iff, Germ.ofMatrix_comp_apply, sum_base, normalLog_apply, type_idx, col_idx, Normal]

theorem normalLog_sub_mem (i) : α.normalLog φ P c i - c (α.type i) 0 • .X i ∈ deep ι Qbar P.p := mem_deep.2 fun d l => by
  rw [map_sub, coeff_smul, coeff_X, normalLog_apply]
  obtain ⟨k, _ | j, rfl⟩ | z := em (∃ i j, Finsupp.single i (P.p ^ j) = d)
  · rw [coeff_series]; simp only [turn_zero, and_comm (a := α.col k = _), ← index_eq_iff]
    by_cases e : i = k <;> simp [Finsupp.single_eq_single_iff, e, Ne.symm]
  · exact absurd l (by simpa using Nat.le_self_pow j.succ_ne_zero P.p)
  · simp [coeff_series_eq_zero z, show d ≠ .single i 1 from fun e => z ⟨i, 0, e.symm⟩]

theorem normalLog_keep {s : Set ι} (h : ∀ i k j, α.col k = α.col i → turn φ j (α.type k) = α.type i → (k ∈ s ↔ i ∈ s)) :
    (α.normalLog φ P c).comp (.keep s) = (Germ.keep s).comp (α.normalLog φ P c) := Germ.ext fun i => by
  rw [Germ.keep_comp, Germ.comp_apply, normalLog_apply, series, map_sum, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases e : ∃ j, α.col k = α.col i ∧ turn φ j (α.type k) = α.type i
  · obtain ⟨j, a, b⟩ := e
    split_ifs with m
    exacts [(Germ.pull_typical (by simp [Germ.keep_apply, h i k j a b, m])).trans (Germ.axis_typical k),
      Germ.pull_typical_zero (by simp [Germ.keep_apply, h i k j a b, m])]
  · simp [not_exists.1 e]

theorem base_mul (x : κ → M) : α.base (fun k => α.act (x k) (b k)) = α.base b * diagonal fun i => α.type i (x (α.col i)) := by
  ext i j; by_cases e : α.type j = α.type i <;> simp [base, e, mul_comm]

variable {α}

theorem Normal.isUnit (n : α.Normal φ X b c) : IsUnit (α.base b) ∧ IsUnit (jacobian (α.normalLog φ P c)) := by
  simpa [α.normal_iff.1 n] using X.isUnit_jacobian

theorem Normal.lifts_iff (n : α.Normal φ X b c) (m : α.Normal φ Y b' c) {T U ψ} (e : T * α.base b = α.base b' * U) :
    X.Lifts Y T ψ ↔ (α.normalLog φ P c).comp (ψ.map P.ring.subtype) = (Germ.ofMatrix U).comp (α.normalLog φ P c) := by
  rw [Model.Lifts, α.normal_iff.1 n, α.normal_iff.1 m, ← Germ.comp_assoc, Germ.ofMatrix_comp, e, ← Germ.ofMatrix_comp, Germ.comp_assoc, Germ.comp_assoc]
  exact ⟨Germ.comp_cancel (by simpa using m.isUnit.1), congrArg _⟩

theorem Normal.comp_keep (n : α.Normal φ X b c) {s : Set ι} (h : ∀ i k j, α.col k = α.col i → turn φ j (α.type k) = α.type i → (k ∈ s ↔ i ∈ s))
    {ψ : Germ ι ι Qbar} {a} (e : (α.normalLog φ P c).comp ψ = (Germ.ofMatrix (diagonal a)).comp (α.normalLog φ P c)) :
    ψ.comp (.keep s) = (Germ.keep s).comp ψ := Germ.comp_cancel n.isUnit.2 <| by
  rw [← Germ.comp_assoc, ← Germ.comp_assoc, e, Germ.comp_assoc, α.normalLog_keep h, Germ.comp_assoc, e]
  ext1 i; by_cases m : i ∈ s <;> simp [Germ.ofMatrix_diagonal, Germ.keep_apply, m]

variable (α) in
theorem isogeny_sub_mem (nx : α.Normal φ X b c) (ny : α.Normal φ Y b' c) {x : κ → M}
    (e : ∀ k, b k = α.act (x k) (b' k)) {ψ : Germ ι ι P.ring} (l : Y.log.comp (ψ.map P.ring.subtype) = X.log) (i : ι) :
    ∃ r : P.ring, r.1 = α.type i (x (α.col i)) ∧ ∀ d, coeff d (ψ i - r • .X i) ≠ 0 →
      P.p ≤ d.degree ∧ ∀ i' ∈ d.support, α.col i' = α.col i ∧ ∃ j, turn φ j (α.type i') = α.type i := by
  replace l := (nx.lifts_iff ny (T := 1) (ψ := ψ) (by rw [one_mul, funext e, base_mul])).1 (by simpa [Model.Lifts])
  have o := Germ.sub_mem_of_comp nx.isUnit.2 (x := ψ.map P.ring.subtype) (y := .ofMatrix (diagonal fun i => α.type i (x (α.col i)))) (n := P.p) (fun i => by
    have m := α.normalLog_sub_mem (φ := φ) (P := P) (c := c) i
    convert sub_mem (Submodule.smul_of_tower_mem _ (α.type i (x (α.col i))) m) ((Germ.ofMatrix (diagonal fun i => α.type i (x (α.col i)))).pull_deep m) using 1
    rw [l]; simp [Germ.ofMatrix_diagonal, smul_sub, smul_comm (c _ _)]) i
  simp only [Germ.ofMatrix_diagonal, mem_deep, map_sub, coeff_smul, Germ.map_apply, coeff_map, sub_eq_zero] at o
  have r : (coeff (.single i 1) (ψ i)).1 = α.type i (x (α.col i)) := by simpa using o (.single i 1) (by simpa using P.prime.one_lt)
  refine ⟨_, r, fun d z => ?_⟩
  have g : P.p ≤ d.degree := not_lt.1 fun g => z (Subtype.ext (by simpa [r, sub_eq_zero, coeff_X, apply_ite Subtype.val] using o d g))
  refine ⟨g, fun k => Germ.coeff_keep (s := {k | α.col k = α.col i ∧ ∃ j, turn φ j (α.type k) = α.type i}) (f := ψ.map P.ring.subtype i) ?_⟩
  rw [← Germ.comp_apply, nx.comp_keep _ l, Germ.keep_comp, ite_eq_left ⟨rfl, 0, rfl⟩]
  · simpa [coeff_X, show d ≠ .single i 1 by rintro rfl; simp [P.prime.one_lt.not_ge] at g] using z
  · obtain ⟨_ | r, p, t⟩ := exists_turn M φ; · omega
    refine fun k k' j a b => and_congr (by rw [a]) ⟨fun ⟨m, h⟩ => ⟨m + r * j, ?_⟩, fun ⟨m, h⟩ => ⟨m + j, by rwa [turn_add, b]⟩⟩
    rw [← b, ← turn_add, add_assoc, ← add_one_mul, turn_add, turn_mul (t _), h]

def _root_.SteinbergForms.Abelian.Germ.axis {R : Type*} [CommRing R] (i : ι) : Germ Unit ι R := (Germ.keep {i}).comp (.proj fun _ => ())

theorem _root_.SteinbergForms.Abelian.Germ.axis_apply {R : Type*} [CommRing R] (i k : ι) : (Germ.axis i : Germ Unit ι R) k = if k = i then .X () else 0 := by
  rw [Germ.axis, Germ.keep_comp]; simp

theorem Normal.coeffs_axis (n : α.Normal φ X b c) (i) :
    X.coeffs ⟨.axis i⟩ = α.curve φ P (α.type i) (b (α.col i)) fun j => c (α.type i) j * P.p ^ α.steps φ (α.type i) j := by
  have e τ k : ((Germ.axis i).map P.ring.subtype).pull (α.series φ P.p c τ k) =
      typical P.p (fun j => if α.col i = k ∧ turn φ j (α.type i) = τ then c (α.type i) j else 0) () := by
    rw [series, map_sum, Fintype.sum_eq_single i fun l z => Germ.pull_typical_zero (by simp [Germ.axis_apply, z]),
      Germ.pull_typical (k := ()) (by simp [Germ.axis_apply]), Germ.axis_typical]
  ext k d
  simp only [Model.coeffs_apply, Germ.comp_apply, n k, map_sum, map_smul, e, PowerSeries.coeff]
  obtain ⟨j, rfl⟩ | z := em (∃ j, P.p ^ j = d)
  · simp [coeff_typical, curve_pow, ite_and, mul_div_assoc, P.prime.ne_zero]
  · simp [coeff_typical_eq_zero (i := ()) (p := P.p) (d := .single () d) (by simpa [Finsupp.unique_single_eq_iff] using z), curve_eq_zero z]

variable [Λ.IsLattice ℚ] [A.Algebraic]

theorem Normal.top (n : α.Normal φ X b c) (fr : α.Frame Λ P.p b) (s : P.Separates M) (f : P.Frobenius 1 φ) (i) :
    α.Top φ P (α.type i) fun j => c (α.type i) j * P.p ^ α.steps φ (α.type i) j := by
  have e m := (Host.mk Λ b fr X).mem_good (φ := φ) (n := m) (σ := α.type i) (β := fun j => c (α.type i) j * P.p ^ α.steps φ (α.type i) j) (α.col i)
  simp only [← n.coeffs_axis, Model.curves, AddSubgroup.mem_map_iff_mem Model.coeffs_injective] at e
  refine ((Host.mk Λ b fr X).top_iff s f ((e 0).2 fun _ => by simp)).2 fun h => ?_
  simpa [Germ.axis_apply] using (mem_deep_two.1 ((e 2).1 h i)).2 ()

theorem Frame.exists_conductor (h : α.Frame Λ P.p b) : ∃ k : ℕ, k.Coprime P.p ∧ ∀ x : 𝓞 M, ∀ a ∈ Λ, α.act (k * x) a ∈ Λ := by
  let L : Submodule ℤ M := ⨅ a ∈ Λ, Λ.comap (AddMonoidHom.mk' (α.act · a) (by simp)).toIntLinearMap
  obtain ⟨k, c, l⟩ := exists_common (Λ := L) Module.Finite.fg_top (algebraMap (𝓞 M) M).toAddMonoidHom (·.Coprime P.p) (by simp) (fun _ _ => .mul_left)
    fun x _ => by
      refine (exists_common (Λ := Λ) (Submodule.IsLattice.fg (A := ℚ) (M := Λ)) (α.act x).toAddMonoidHom (·.Coprime P.p) (by simp) (fun _ _ => .mul_left)
        fun a m => mk_mem_tame.1 ?_).imp fun k => by simp [L]
      obtain ⟨y, e⟩ := h.exists_eq a
      have i := (h.mem_iff y).1 (mk_mem_tame.2 ⟨1, by simp, by simpa [e]⟩)
      simpa [← e] using (h.mem_iff (x * y ·)).2 fun k => (i k).imp fun n i => ⟨i.1, mul_left_comm (x : M) .. ▸ x.2.mul i.2⟩
  exact ⟨k, c, by simpa [L] using l⟩

variable (α) in
@[simps] def scalar (x : M) : A.Hom A := ⟨α.act x, diagonal (α.type · x), fun a => by ext; simp [α.emb_act, mulVec_diagonal]⟩

end Torus.Power
end SteinbergForms.Abelian
