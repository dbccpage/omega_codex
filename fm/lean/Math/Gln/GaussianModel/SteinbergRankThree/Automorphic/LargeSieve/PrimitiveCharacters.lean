import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Poisson
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Resolution.Main

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve

open NumberField Finset MeasureTheory ComplexConjugate Poisson
open Automorphic.Fourth.Resolve (pairs mem_pairs)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {𝔮 𝔵 𝔶 : Ideal (𝓞 F)} {k : (InfinitePlace F → ℝ) → ℂ} {ψ φ : Hecke F}

@[simps 𝔪 t n] def lift (h : 𝔵 ≠ ⊥) (ψ : Hecke F) : Hecke F where
  χ := ⟨⟨coprimeRestrict 𝔵 ψ.χ, by simp [coprimeRestrict]⟩, (ite_eq_left isCoprime_one_left).trans (map_one _), fun _ _ => by
    simp only [coprimeRestrict, IsCoprime.mul_left_iff, map_mul, ite_zero_mul_ite_zero]⟩
  𝔪 := 𝔵 * ψ.𝔪
  ne_bot := mul_ne_zero h ψ.ne_bot
  norm_eq 𝔞 n c := (congrArg _ (ite_eq_left c.of_mul_right_left)).trans (ψ.norm_eq _ n c.of_mul_right_right)
  eq_zero 𝔞 n := ite_eq_right_iff.2 fun c => ψ.eq_zero _ (mt c.mul_right n)
  t := ψ.t
  n := ψ.n
  principal a z m := (ite_eq_left (GaussianFoundations.Statement.Hecke.coprime_of_sub (Ideal.mul_le_inf m).1)).trans (ψ.principal a z (Ideal.mul_le_inf m).2)

theorem lift_χ (h : 𝔵 ≠ ⊥) (ψ : Hecke F) (𝔫) : (lift h ψ).χ 𝔫 = if IsCoprime 𝔫 𝔵 then ψ.χ 𝔫 else 0 := rfl

theorem poly_lift (h : 𝔵 ≠ ⊥) (X a ψ t) : poly X a (lift h ψ) t = poly X (coprimeRestrict 𝔵 a) ψ t := by simp [poly, lift_χ, coprimeRestrict]

theorem eq_of_lift {x : 𝔵 ≠ ⊥} {y : 𝔶 ≠ ⊥} (p : ψ.Primitive) (q : φ.Primitive) (e : lift x ψ = lift y φ) : ψ = φ := by
  have m : 𝔵 * ψ.𝔪 = 𝔶 * φ.𝔪 := congr(($e).𝔪)
  have t : ψ.t = φ.t := congr(($e).t)
  have n : ψ.n = φ.n := congr(($e).n)
  have fin {𝔵} (x : 𝔵 ≠ ⊥) (ψ : Hecke F) {a} (c : IsCoprime (.span {a}) (𝔵 * ψ.𝔪)) : (lift x ψ).fin a = ψ.fin a := by
    rw [Automorphic.Fourth.Resolve.fin_eq_induce (ψ := lift x ψ) (φ := ψ) rfl rfl rfl fun _ _ c => (ite_eq_left (IsCoprime.of_mul_right_left c)).symm]
    exact ite_eq_left c.of_mul_right_left
  have z := (lift x ψ).ne_bot
  have le : 𝔵 * ψ.𝔪 ≤ ψ.𝔪 := Ideal.mul_le_inf.trans inf_le_right
  have same := (Automorphic.Fourth.Resolve.eq_of_primitive z p q le (m.trans_le (Ideal.mul_le_inf.trans inf_le_right)) fun a c => by
    rw [← fin x ψ c, e, fin y φ (m ▸ c)]).1
  refine hecke_ext same t n fun 𝔫 b c => ?_
  obtain ⟨a, 𝔟, z, o, c, s⟩ := GaussianFoundations.Statement.Hecke.exists_partner b c z le
  have : ψ.χ 𝔟 = φ.χ 𝔟 := by
    simpa [lift_χ, IsCoprime.of_mul_right_left c, (m ▸ c : IsCoprime 𝔟 (𝔶 * φ.𝔪)).of_mul_right_left] using congr(($e).χ 𝔟)
  refine mul_right_cancel₀ (ψ.ne_zero_iff.2 ⟨(GaussianFoundations.Statement.Hecke.ne_bot_of_mul s z).2, IsCoprime.of_mul_right_right c⟩) ?_
  rw [← map_mul, this, ← map_mul, s, ψ.eq_arch z o, φ.eq_arch z (same ▸ o), t, n]

theorem tsum_lift (q : 𝔮 ≠ ⊥) {e} (f : Hecke F → ℂ) (g : Ideal (𝓞 F) → Hecke F → ℂ) (sum : Summable fun ψ : signed e 𝔮 => f ψ)
    (h : ∀ {𝔵} (x : 𝔵 ≠ ⊥) ψ, f (lift x ψ) = g 𝔵 ψ) :
    ∑' ψ : signed e 𝔮, f ψ = ∑ y ∈ pairs 𝔮, ∑' ψ : {ψ ∈ signed e y.2 | ψ.Primitive}, g y.1 ψ := by
  have mul (y : pairs 𝔮) := (mem_pairs q).1 y.2
  have nz (y : pairs 𝔮) : y.1.1 ≠ ⊥ := left_ne_zero_of_mul ((mul y).trans_ne q)
  let E : (Σ y : pairs 𝔮, {ψ ∈ signed e y.1.2 | ψ.Primitive}) ≃ signed e 𝔮 :=
    .ofBijective (fun x => ⟨lift (nz x.1) x.2, (congrArg _ x.2.2.1.1).trans (mul _), x.2.2.1.2⟩) <| by
      constructor
      · rintro ⟨⟨⟨𝔵, 𝔠⟩, a⟩, ψ, m, p⟩ ⟨⟨⟨𝔶, 𝔠'⟩, b⟩, φ, m', p'⟩ eq
        obtain rfl : ψ.𝔪 = 𝔠 := m.1
        obtain rfl : φ.𝔪 = 𝔠' := m'.1
        obtain rfl : ψ = φ := eq_of_lift (x := nz ⟨_, a⟩) (y := nz ⟨_, b⟩) p p' congr($eq.1)
        obtain rfl : 𝔵 = 𝔶 := mul_right_cancel₀ ψ.ne_bot congr($eq.1.𝔪)
        rfl
      rintro ⟨ψ, m, p, z⟩
      obtain ⟨φ, prim, le, t, n, val⟩ := ψ.exists_primitive
      obtain ⟨𝔵, eq⟩ := exists_eq_mul_left_of_dvd (Ideal.dvd_iff_le.2 le)
      exact ⟨⟨⟨(𝔵, φ.𝔪), (mem_pairs q).2 (eq.symm.trans m)⟩, φ, ⟨rfl, n.trans p, t ▸ z⟩, prim⟩, Subtype.ext <|
        hecke_ext eq.symm t n fun 𝔫 _ c => (ite_eq_left (IsCoprime.of_mul_right_left c)).trans (val _ (eq ▸ c))⟩
  rw [← E.tsum_eq, Summable.tsum_sigma (f := fun x => f (E x)) (E.summable_iff.2 sum), tsum_fintype, ← sum_coe_sort (pairs 𝔮)]
  exact sum_congr rfl fun y _ => tsum_congr fun ψ => h (nz y) ψ

theorem sum_common (q : 𝔮 ≠ ⊥) (𝔫) (z : ℂ) : ∑ x ∈ pairs 𝔮, (if 𝔫 ⊔ 𝔮 = x.1 then z else 0) = z := by
  obtain ⟨𝔯, e⟩ : 𝔫 ⊔ 𝔮 ∣ 𝔮 := Ideal.dvd_iff_le.2 le_sup_right
  rw [sum_eq_single_of_mem (𝔫 ⊔ 𝔮, 𝔯) ((mem_pairs q).2 e.symm), ite_eq_left rfl]
  refine fun x m n => ite_eq_right fun h => n (Prod.ext h.symm ?_)
  exact mul_left_cancel₀ (left_ne_zero_of_mul (e.symm.trans_ne q)) (by rw [← e, h, (mem_pairs q).1 m])

theorem pairBy_mul {𝔡 : Ideal (𝓞 F)} (d : 𝔡 ≠ ⊥) (𝔯 K X) (a b : Ideal (𝓞 F) → ℂ) : pairBy K X a (fun 𝔫 => if 𝔫 ⊔ 𝔡 * 𝔯 = 𝔡 then b 𝔫 else 0) (𝔡 * 𝔯) =
    pairBy K (X / 𝔡.absNorm) (fun 𝔪 => a (𝔡 * 𝔪)) (coprimeRestrict 𝔯 fun 𝔫 => b (𝔡 * 𝔫)) 𝔯 / 𝔡.absNorm := by
  have no {𝔫} (h : ¬𝔡 ∣ 𝔫) : 𝔫 ⊔ 𝔡 * 𝔯 ≠ 𝔡 := fun e => h (Ideal.dvd_iff_le.2 (le_of_le_of_eq le_sup_left e))
  have iff (𝔫) : 𝔡 * 𝔫 ⊔ 𝔡 * 𝔯 = 𝔡 ↔ IsCoprime 𝔫 𝔯 := by simp [← Ideal.mul_sup, d, Ideal.isCoprime_iff_sup_eq]
  simp only [pairBy, sum_div]
  rw [Automorphic.sum_ideals_mul d _ X]; swap
  · refine fun 𝔪 n => sum_eq_zero fun 𝔫 _ => ?_
    split_ifs with e
    · simp [show ∀ γ, ¬Links (𝔡 * 𝔯) 𝔪 𝔫 γ from fun γ l => no n (l.sup_eq.trans e)]
    · simp
  refine sum_congr rfl fun 𝔪 _ => ?_
  rw [Automorphic.sum_ideals_mul d _ X]; swap
  · exact fun 𝔫 n => by simp [no n]
  refine sum_congr rfl fun 𝔫 _ => ?_
  have key (d m n : ℕ) (x y z : ℂ) : x / √(d * m : ℕ) * conj (y / √(d * n : ℕ)) * z = x / √m * conj (y / √n) * z / d := by
    rw [show (d : ℂ) = (√d : ℝ) * (√d : ℝ) by simp [← Complex.ofReal_mul]]; simp; ring
  simp only [iff, links_mul d, coprimeRestrict, map_mul Ideal.absNorm, key]

theorem pairBy_common (q : 𝔮 ≠ ⊥) (K X a b) : pairBy K X a b 𝔮 =
    ∑ x ∈ pairs 𝔮, pairBy K (X / x.1.absNorm) (fun 𝔪 => a (x.1 * 𝔪)) (coprimeRestrict x.2 fun 𝔫 => b (x.1 * 𝔫)) x.2 / x.1.absNorm := by
  have : pairBy K X a b 𝔮 = ∑ x ∈ pairs 𝔮, pairBy K X a (fun 𝔫 => if 𝔫 ⊔ 𝔮 = x.1 then b 𝔫 else 0) 𝔮 := by
    simp only [pairBy, sum_comm (s := pairs 𝔮)]
    refine sum_congr rfl fun 𝔪 _ => sum_congr rfl fun 𝔫 _ => ?_
    rw [← sum_mul, ← mul_sum, ← map_sum conj, ← sum_div, sum_common q]
  refine this.trans (sum_congr rfl fun x m => ?_)
  rw [mem_pairs q] at m
  rw [← m, pairBy_mul (left_ne_zero_of_mul (m.trans_ne q))]

variable [IsTotallyReal F]

theorem hasSum_poly (h : IsTest k) (q : 𝔮 ≠ ⊥) (e X a b) :
    HasSum (fun ψ : signed e 𝔮 => (density F / totient 𝔮 : ℝ) * ∫ t, hat k ψ t * (poly X a ψ t * conj (poly X b ψ t)))
      (pairBy (fun γ => sign e γ * k (logs γ)) X a (coprimeRestrict 𝔮 b) 𝔮) := by
  have int (ψ 𝔪 𝔫) : Integrable fun t => hat k ψ t * (twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫)) := (integrable_hat ψ h).mul_bdd
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => norm_mul_le_of_le (norm_twistedChar_le ..) ((RCLike.norm_conj _).trans_le (norm_twistedChar_le ..)))
  refine HasSum.congr_fun (f := fun ψ => ∑ 𝔪 ∈ ideals F X, ∑ 𝔫 ∈ ideals F X, a 𝔪 / √𝔪.absNorm * conj (b 𝔫 / √𝔫.absNorm) *
    ((density F / totient 𝔮 : ℝ) * ∫ t, hat k ψ.1 t * (twistedChar ψ.1 t 𝔪 * conj (twistedChar ψ.1 t 𝔫)))) (hasSum_sum fun 𝔪 m => hasSum_sum fun 𝔫 n => ?_) fun ψ => ?_
  · by_cases c : IsCoprime 𝔫 𝔮
    · rw [coprimeRestrict, ite_eq_left c]; exact (hasSum_signed e h q (mem_ideals.1 m).1 (mem_ideals.1 n).1 c).mul_left _
    · simp [coprimeRestrict, c, twistedChar, fun ψ : signed e 𝔮 => ψ.1.eq_zero 𝔫 (ψ.2.1.symm ▸ c)]
  simp only [← integral_const_mul, ← integral_finsetSum _ fun _ _ => ((int ..).const_mul _).const_mul _]
  rw [← integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => ((int ..).const_mul _).const_mul _]
  simp only [poly_eq, map_sum, sum_mul]
  simp only [mul_sum, map_mul]
  congr! 4; ring

theorem pairBy_eq (e X a b) (h : IsTest k) (q : 𝔮 ≠ ⊥) : pairBy (fun γ => sign e γ * k (logs γ)) X a b 𝔮 = ∑ x ∈ triples 𝔮,
    (density F / (x.1.1.absNorm * totient (x.1.2 * x.2)) : ℝ) *
      ∑' ψ : {ψ ∈ signed e x.2 | ψ.Primitive}, ∫ t, hat k ψ t * (part X a x.1.1 x.1.2 ψ t * conj (part X b x.1.1 x.1.2 ψ t)) := by
  rw [pairBy_common q, Automorphic.Fourth.Resolve.sum_triples q]
  refine sum_congr rfl fun ⟨𝔡, 𝔯⟩ m => ?_
  have r : 𝔯 ≠ ⊥ := right_ne_zero_of_mul (((mem_pairs q).1 m).trans_ne q)
  have sum := hasSum_poly h r e (X / 𝔡.absNorm) (fun 𝔪 => a (𝔡 * 𝔪)) fun 𝔫 => b (𝔡 * 𝔫)
  rw [← sum.tsum_eq, tsum_mul_left, tsum_lift r (fun ψ => ∫ t, hat k ψ t * (poly _ _ ψ t * conj (poly _ _ ψ t)))
    (fun 𝔵 ψ => ∫ t, hat k ψ t * (part X a 𝔡 𝔵 ψ t * conj (part X b 𝔡 𝔵 ψ t)))
    ((summable_mul_left_iff (Complex.ofReal_ne_zero.2 (div_pos (density_spec F).1 (totient_pos r)).ne')).1 sum.summable)
    (by simp [poly_lift, part, hat]), mul_sum, sum_div]
  refine sum_congr rfl fun y m => ?_
  simp only [(mem_pairs r).1 m]; push_cast; ring

instance : HasSigned F := ⟨pairBy_eq⟩

omit [IsTotallyReal F] in
theorem pair_eq_pairBy : pair k = pairBy fun γ : F => sign 0 γ * k (logs γ) := by simp [sign]; rfl

instance : HasExpansion F where
  density_pos := (density_spec F).1
  hat_le N h := (hat_le N h).imp fun _ => And.right
  continuous_hat {k} ψ h := funext (hat_eq k ψ) ▸ (continuous_transform h).comp (by fun_prop)
  integrable_hat := integrable_hat
  summable_hat 𝔮 h := summable_signed h 0 𝔮
  exists_kernel := exists_kernel
  mean_twistedChar h := (density_spec F).2 _ h _ _ _
  hasSum_signed := hasSum_signed
  link_short := link_short
  mean_poly X a b h q := by rw [pair_eq_pairBy, ← (hasSum_poly h q 0 X a b).tsum_eq, tsum_mul_left]; rfl
  pair_bot := pair_bot
  pair_eq X a b h q := by rw [pair_eq_pairBy]; exact pairBy_eq 0 X a b h q

end SteinbergRankThree.Analysis.Sieve
