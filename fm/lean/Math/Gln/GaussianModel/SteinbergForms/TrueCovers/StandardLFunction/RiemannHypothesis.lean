import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Main
import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Poles

noncomputable section
namespace SteinbergForms.Actual
open Filter Topology Analysis Analysis.Standard
open GaussianFoundations.Ideles (Place pnorm)
open SteinbergRankThree.Statement (charAt)

namespace Linear

theorem IsTempered.entire [Rank] {φ : AdelicMatricesˣ → ℂ} {α} (h : IsTempered φ α) : ∀ᶠ S : Finset (Place F) in atTop, ∀ χ, ∃ L P : ℂ → ℂ,
    Differentiable ℂ L ∧ Differentiable ℂ P ∧ (∀ s, P s = 0 → s.re = 1) ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - charAt v.1 χ * α v i * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (L s / P s) := by
  classical
  filter_upwards [eventually_outside (h.eigen.and h.norm), eventually_outside (GaussianFoundations.Ideles.eventually_unit (Automorphic.Tate.different F))] with S good large χ
  let T := S ∪ (eventually_cofinite.1 (eventually_charAt χ)).toFinset
  have mem {v} : v ∉ T ↔ v ∉ S ∧ charAt v χ ≠ 0 := by simp [T]
  have k := (h.isForm fun v s => good v (mem.1 s).1).twist fun v s => (mem.1 s).2
  obtain ⟨x, ne⟩ := Function.ne_iff.1 h.cusp.ne_zero
  obtain ⟨q, o⟩ := Infinite.exists_notMem_finset T
  obtain ⟨L, d, e⟩ := k.entire (mul_ne_zero ne (Circle.coe_ne_zero _)) (fun v s => large v (mem.1 s).1) o
  have zero (s : ℂ) (z : ∏ i, (1 - (pnorm q : ℂ) ^ (s - 1) / (charAt q χ * α q i)) = 0) : s.re = 1 := by
    obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 z
    replace z := congrArg Norm.norm (sub_eq_zero.1 z).symm
    rw [norm_div, k.norm q o, div_one, norm_one, Complex.norm_natCast_cpow_of_pos (GaussianFoundations.Ideles.one_lt_pnorm q).le, ← Real.rpow_zero (pnorm q)] at z
    exact sub_eq_zero.1 ((Real.rpow_right_inj (GaussianFoundations.Ideles.pnorm_pos q) (GaussianFoundations.Ideles.one_lt_pnorm' q).ne').1 z)
  refine ⟨L, _, d, .fun_finsetProd fun _ _ => (((differentiable_id.sub_const 1).const_cpow (.inl (mod_cast (GaussianFoundations.Ideles.one_lt_pnorm q).ne_bot))).div_const _).const_sub _,
    zero, fun s l => ((Subtype.map_injective (f := id) (p := (· ∉ T)) (fun v s => (mem.1 s).1) Function.injective_id).hasProd_iff fun v r => ?_).1 ?_⟩
  · simp [not_not.1 fun z => r ⟨⟨v, mem.2 ⟨v.2, z⟩⟩, rfl⟩]
  · rw [e s l]; exact (mul_div_cancel_left₀ (euler T _ s) (mt (zero s) l.ne')).symm ▸ (hasProd_euler k.norm l :)

theorem exists_glued {L P M : ℂ → ℂ} (l : Differentiable ℂ L) (p : Differentiable ℂ P) (z : ∀ s, P s = 0 → s.re = 1) (d : DifferentiableOn ℂ M {s | 0 < s.re})
    (e : ∀ s : ℂ, 1 < s.re → L s / P s = M s) : ∃ G, Differentiable ℂ G ∧ ∀ s : ℂ, 0 < s.re → G s = M s := by
  have o := GaussianFoundations.HeckeCharacters₂.isOpen_re 0
  replace e := agree_analytic (fun s _ => l.analyticAt s) ((d.fun_mul p.differentiableOn).analyticOnNhd o) fun s l => (div_eq_iff (mt (z s) l.ne')).1 (e s l)
  refine ⟨fun s => if 0 < s.re then M s else L s / P s, fun s => ?_, fun _ l => ite_eq_left l⟩
  by_cases k : 0 < s.re
  · exact (d.differentiableAt (o.mem_nhds k)).congr_of_eventuallyEq (eventually_of_mem (o.mem_nhds k) fun _ l => ite_eq_left l)
  have ne := mt (z s) (by grind)
  exact ((l s).fun_div (p s) ne).congr_of_eventuallyEq (((p s).continuousAt.eventually_ne ne).mono fun s ne =>
    ite_eq_right_iff.2 fun k => eq_div_of_mul_eq ne (e s k).symm)

end Linear

open GaussianFoundations LanglandsGroupTheory in
theorem riemann_of_strong [KeepsPrimes] [KeepsSteps] [HasSteadyGenerators] [NoNewCovers] [CountablyMany] [HasNeutralRetraction] [ConstantsDecide] {L : Lin} [World L] [Integers.Large L]
    {Θ : Integers.Theta L} {Z} {N : Integers.Cover Θ Z} {Λ : Labels N ℚ} {n : ℕ} {f : SteinbergForms.Statement.CuspForm n} {ρ} (world : Equipped L) (abs : IsAbsolute N)
    (two : 2 ≤ n) (eigen : FiniteCoverTheory.Statement.HasEigenvalues (d := n) Λ ρ f.satake) (strong : IsStrong ρ) : ∀ᶠ S : Finset (Place ℚ) in atTop, ∀ χ, ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - charAt v.1 χ * f.α v i * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (L s)) ∧
      ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' two
  have r : Represents Θ f.satake := ⟨_, _, Λ, _, ρ, eigen⟩
  have unit : ∀ᶠ v in cofinite, ∀ i, ‖f.α v i‖ = 1 := (isUnitary_of_represents r).choose_spec.mono fun v u i => u.2 _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  obtain ⟨_, _, W, carries⟩ := hasWeil ℚ Θ world
  obtain ⟨d, g, char, val⟩ := carries.char r
  obtain rfl : d = n + 2 := Nat.cast_injective (R := ℂ) <| by
    have := val.exists.choose_spec 0
    simp [char.map_one, Forms.powerSum, SteinbergForms.Statement.CuspForm.satake, -Fin.univ_val_map] at this
    push_cast; linear_combination this
  filter_upwards [@Linear.IsTempered.entire ⟨n + 1, ℚ⟩ f.φ f.α ⟨f.cusp, f.eigen, unit⟩, eventually_outside unit] with S entire unit χ
  obtain ⟨L, P, l, p, z, prod⟩ := entire χ
  obtain ⟨ψ, -, same⟩ := SteinbergRankThree.Analysis.exists_primitive χ
  obtain ⟨θ, t, value⟩ := W.hecke ψ
  obtain ⟨M, d, e, zeros⟩ := Poles.exists_continuation W (J := .univ) (t.mul char) (fun v => v ∉ S ∧ charAt v χ ≠ 0) (fun v j => charAt v χ * f.α v j)
    (fun v h j => by simp [norm_charAt h.2, unit v h.1]) <| by
      filter_upwards [S.eventually_cofinite_notMem.and (Standard.eventually_charAt χ), value, val] with v m e r
      exact ⟨m, by simp [t.map_pow, e, r, Finset.mul_sum, mul_pow, same, Forms.powerSum, SteinbergForms.Statement.CuspForm.satake, -Fin.univ_val_map]⟩
  simp only [Poles.poles_eq abs eigen strong carries char (val.mono fun v e => by simpa [Forms.powerSum] using (e 1).symm) t, Multiset.map_zero, Multiset.prod_zero, div_one] at e
  replace e (s l) : HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - charAt v.1 χ * f.α v i * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (M s) :=
    ((Subtype.map_injective (f := id) (fun _ h => h.1) Function.injective_id).hasProd_iff fun v r => by simp [not_not.1 fun z => r ⟨⟨v, v.2, z⟩, rfl⟩]).1 (e s l)
  obtain ⟨G, g, k⟩ := Linear.exists_glued l p z d fun s l => (prod s l).unique (e s l)
  exact ⟨G, g, fun s l => k s (one_pos.trans l) ▸ e s l, fun s l => k s l ▸ zeros s l⟩

end SteinbergForms.Actual
