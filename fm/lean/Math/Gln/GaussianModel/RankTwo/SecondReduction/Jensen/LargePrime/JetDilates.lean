import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.BezoutForCopies
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.DilatedJets
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Circles

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Leaf
open Series (ground fibre)

theorem jets_perm {τ : Scale} {Q : Width τ} {R} [PolyClosed R] [Q.Linear] {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Orbits.Ordinary Q R K} {x : Orbits.Row ℕ 𝒜} {A r}
    (h : x.HasJets A r) {σ : Equiv.Perm Site} (fix : ∀ s ∈ 𝒜.sites, σ s = s) (m : ℕ) : x.jets (Fin m) (fun k => perm σ (A k)) m = perm σ (x.jets (Fin m) A m) := by
  refine (((show Continuous fun X : K.Res.Sub (Fin m) => perm σ X by fun_prop).tendsto _).comp (h.tendsto m.cast_nonneg (by simp))).congr'
    ((Orbits.Row.eventually_le_half_mass ℕ 0).mono fun D pos => ?_) |>.limUnder_eq
  have eq (κ) [Finite κ] : x.relations κ (fun k => perm σ (A k)) D = perm σ (x.relations κ A D) := by
    simp only [Orbits.Row.relations, Acts.cond, Lin.Map.preimage, Hom.map_finsetInf, Hom.map_relPreimage, Lax.map_pow,
      fun k => On.fixed (𝒜.on_oper (κ := κ) (κ' := κ) (x.isMonic_root k (pos.1 k)).rem) fix, Acts.rem, Function.comp_def]
  simp only [Function.comp, Orbits.Row.window, Acts.window, Orbits.Row.fibre, eq, Lin.Map.preimage, Hom.map_relPreimage, Hom.map_sup, On.fixed 𝒜.on_deep fix,
    Acts.raise, On.fixed (𝒜.on_res_oper (.mul (.X_pow (Q.short_len _)))) fix, ValuedField.red.map_perm]

variable {τ : Scale} {L E K : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Points.Far W} [F.Principal] [Countable F.I] {P : F.Chart} {Λ : Levels W} {S : Set Site}
  {A : F.Pt → F.K.Sub Unit} [Tensor E] [Tensor K] [ValuedField K] {𝒜 : Line τ E} {𝓛 : Leaf 𝒜} {V : Place 𝓛.toFunctions K} {X : Marked 𝓛} {B : SubField F.K}
  {emb : PartialFieldEmb (ground P.toPolys B P.c) K} {x : GaussianFoundations.Galois.Point L K}

open Polynomial in
theorem injective_dilate (P : F.Polys) {c : F.I → ℤ} {m} (unit : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i) :
    Function.Injective (P.low.res.oper (Fin m) (Fin m) fun i f => f.comp (C (c i.1 : Motives.Qbar) * .X)) := by
  have op : IsOper F.Integral fun i f => f.comp (C (c i.1 : Motives.Qbar)⁻¹ * .X) := .of_monomials (fun _ => ⟨by simp, by simp⟩) fun _ s => by
    simpa [mul_pow, -inv_pow] using (Planes.IsPoly.const (F.integral_pow (F.inv_mem unit) s)).mul (.X_pow s)
  refine Function.LeftInverse.injective (g := P.low.res.oper _ _ _) fun y => (P.low.res.oper_oper op (Wide.isOper_dilate (F.int_mem c)) (fun _ _ => ?_) y).trans ?_
  · simp +contextual [degree_le_iff_coeff_zero, coeff_eq_zero_of_degree_lt, -map_intCast]
  rw [P.low.res.oper_congr (op.comp (Wide.isOper_dilate (F.int_mem c))) (S := fun _ f => f) (Orbits.eventually_along.2 (unit.mono fun i n => .of_forall fun _ f => ?_))]; simp
  simp [comp_assoc, ← mul_assoc, ← C_mul, -map_mul, -map_intCast, show c i ≠ 0 from fun z => n (z ▸ dvd_zero _)]

abbrev plain (P : F.Polys) : F.Chart := ⟨P, 1, F.eventually_not_dvd one_ne_zero⟩

end RankTwoForms.Integers.Jensen.Far
