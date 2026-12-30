import Gln.GaussianModel.FiniteCovers.Hodge.Exponents.ConjugateIndices
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL1

namespace SteinbergForms.Actual.Infinity
open Filter ComplexConjugate FiniteCoverTheory.Forms
open GaussianFoundations.Ideles (Place pnorm)
open Automorphic.Standard (mirror HasType)
open SteinbergRankThree.Statement (charAt)

theorem steps_of_zeta {L Z Z' : ℂ → ℂ} (I J : ℂ → ℂ) {ν κ} {σ : ℝ} (l : Entire L) (z : Entire Z) (d : Differentiable ℂ Z') (ne : κ ≠ 0)
    (direct : ∀ s : ℂ, σ < s.re → Z s = L s * I s ∧ Z' (s + 2) = L (s + 2) * ((stepPoly ν).eval (s + 2) * I s))
    (dual : ∀ s : ℂ, σ < s.re → Z (1 - s) = conj (L (conj s)) * J s ∧ Z' (1 - s) = conj (L (conj s)) * (κ * J (s + 2))) : Steps L (stepPoly ν) := by
  have := l.1; have := z.1; have := l.mirror.1; have := (stepPoly ν).differentiable
  have a : (fun s => Z' (s + 2) * L s) = fun s => (stepPoly ν).eval (s + 2) * L (s + 2) * Z s :=
    eq_of_tail (by fun_prop) (by fun_prop) ((eventually_gt_atTop σ).mono fun s l => by rw [(direct s l).1, (direct s l).2]; ring)
  have b : (fun s => Z' (1 - s) * mirror L (1 - (s + 2))) = fun s => κ * mirror L (1 - s) * Z (1 - (s + 2)) :=
    eq_of_tail (by fun_prop) (by fun_prop) <| (eventually_gt_atTop σ).mono fun s l => by
      rw [(dual s l).2, (dual (s + 2) (by simp; linarith)).1]; simp only [mirror, map_sub, map_one, sub_sub_cancel]; ring
  refine .of_const l (monic_stepPoly ν) ne fun s => sub_eq_zero.1 <| z.shift.cancel
    (g := fun s => L (s - 2) * mirror L s * κ - (stepPoly ν).eval s * (L s * mirror L (s - 2))) (by fun_prop) (fun s => ?_) s
  replace a := congrFun a (s - 2)
  replace b := congrFun b (1 - s)
  simp only [sub_add_cancel, ← sub_sub, sub_sub_cancel] at a b
  linear_combination mirror L (s - 2) * a - L (s - 2) * b

variable {F : Type} [Field F] [NumberField F] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z} {Λ : LanglandsGroupTheory.Labels N F} {ι : QuaternionForms.WeilReal →ₜ* Z} {n d a : ℕ} {α : Place F → Fin n → ℂ} {ν : Multiset ℂ}

variable (α ν) in
def HasGamma : Prop := ∃ (S : Finset (Place F)) (χ l : _), HasType χ 0 ∧ Steps l (stepPoly ν) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - charAt v.1 χ * α v i * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (l s)

theorem HasGamma.hasWeight (h : HasGamma α ν) (U : FiniteCoverTheory.Hodge.Exponents.Usual N ι) {ρ}
    (e : FiniteCoverTheory.Statement.HasEigenvalues (d := d) Λ ρ fun v => Finset.univ.val.map (α v)) (alg : ∀ p ∈ ν, ∃ h ≤ a, p = a / 2 - h) : FiniteCoverTheory.Statement.HasWeight ι ρ a := by
  classical
  obtain ⟨S, χ, l, type, steps, prod⟩ := h
  obtain ⟨m, cover⟩ := U.cover Λ type
  have zero := U.label_spec cover
  obtain ⟨-, ψ, c, w', e'⟩ := cover
  obtain ⟨μ, w, card⟩ := exists_hasExponentsOnCosets ι (φ := (ρ · |>.1.trace)) (d := d)
    ⟨(Submonoid.subtype _).comp ρ.1, continuous_subtype_val.comp ρ.2, fun _ => (ρ _).2, fun _ => rfl⟩
  obtain rfl : ∑ c, μ c = ν := by
    refine sum_eq U.inf (α := fun v => if v ∈ S then 0 else Finset.univ.val.map (charAt v χ * α v ·)) ((LanglandsGroupTheory.Forms.isSpectrum_iff.2 ⟨d, ρ, rfl⟩).twist c) ?_
      (fun g z => ?_) steps fun s l => (Subtype.val_injective.hasProd_iff fun v r => ?_).1 ((prod s l).congr_fun fun v => ?_)
    · filter_upwards [e, e', S.eventually_cofinite_notMem, LanglandsGroupTheory.eventually_charAt χ] with v e e' n k u fr
      simp [e u fr, e' u fr, n, k, mul_comm, -Fin.univ_val_map]
    · simp only [Multiset.sum_map_mul_right, Multiset.map_id', ← w g z, w' g z, ← Matrix.trace_eq_sum_roots_charpoly]; simp [waves_apply, zero, unitaryExpCharacter]
    · simp [show v ∈ S by simpa using r, LanglandsGroupTheory.Forms.euler]
    · simp [v.2, LanglandsGroupTheory.Forms.euler, -Fin.univ_val_map]
  intro g
  obtain ⟨l, eq⟩ : ∃ l : List ℂ, ↑l = μ ↑g⁻¹ := Quot.exists_rep _
  obtain rfl : d = l.length := (card _).symm.trans (congrArg Multiset.card eq.symm)
  choose h le k using fun i => alg (l.get i) (Multiset.mem_sum.2 ⟨↑g⁻¹, Finset.mem_univ _, eq ▸ l.get_mem i⟩)
  refine ⟨(a - h ·), by simp, fun u => ⟨atCoset Λ ι g⁻¹ u, congrArg (· * _ * _) (inv_inv g), ?_⟩⟩
  obtain ⟨z, rfl⟩ := unitExp_surjective u
  rw [show (ρ _).1.trace = _ from w g⁻¹ z, ← eq, waves_apply, Multiset.map_coe, Multiset.sum_coe, ← Fin.sum_univ_fun_getElem, Finset.mul_sum]
  congr! 1 with i
  simp only [show l[i.1] = _ from k i, unitaryExpCharacter, unitExp, Units.val_mk0, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_add,
    Nat.sub_sub_self (le i), Complex.re_eq_add_conj, Nat.cast_sub (le i)]
  simp [map_ofNat]; ring_nf

end SteinbergForms.Actual.Infinity
