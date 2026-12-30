import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.Families.Patching.AdicCompletenessLocalBase
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.ProductPointApproximation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
section

open LocalLiftingRing PolarisedDeformation AutomorphyLiftingStatement Filter IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CurveDefsAssembly

def BaseCh : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) (T : Type) [CommRing T] (α : PS E h →+* T)
  (𝔮 : Ideal T) (z : T →+* Ql l), FiniteDimensional ℚ_[l] E → 𝔮.IsPrime → ((Ideal.Quotient.mk 𝔮).comp α).Finite →
  IsIntegralPoint₂ (α.comp MvPowerSeries.C) z → 𝔮 ≤ RingHom.ker z →
  ∃ (E' : Cf l) (A : CompleteNoetherianLocalAlgebra E') (π : T →+* A.R) (z' : FramedDeformation.OPt A), FiniteDimensional ℚ_[l] E' ∧ IsDomain A.R ∧
    RingHom.ker π = 𝔮 ∧
    (∀ c : OE E, ∃ c' : OE E', (c' : Ql l) = c ∧ π (α (MvPowerSeries.C c)) = algebraMap (OE E') A.R c') ∧
    ∀ t, (z' (π t) : Ql l) = z t

def DilInj : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (A : CompleteNoetherianLocalAlgebra E) (z : FramedDeformation.OPt A) (s : A.R) (M : ℕ),
  FiniteDimensional ℚ_[l] E → FramedDeformation.Unif ϖ → IsDomain A.R → z s = 0 → s ≠ 0 →
  ∃ (B : CompleteNoetherianLocalAlgebra E) (ι : A.R →ₐ[OE E] B.R) (z' : FramedDeformation.OPt B), IsDomain B.R ∧ z'.comp ι = z ∧
    Function.Injective ι ∧ ∀ a, z a = 0 → ι a ∈ FramedDeformation.spanAlgebraMapPow ϖ M B.R

def TakesPrimePowerValues : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (B : CompleteNoetherianLocalAlgebra E) (z : FramedDeformation.OPt B) (s : B.R),
  FiniteDimensional ℚ_[l] E → IsDomain B.R → z s = 0 → s ≠ 0 →
  ∀ᶠ k in atTop, ∃ y : Pt B, y s = (l : Ql l) ^ k ∧
    ∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ b, y b ∈ OE E'

def PtInt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (y : Pt A), FiniteDimensional ℚ_[l] E →
  ∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ a, y a ∈ OE E'

def PrimeAvoidingResidueChar : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (B : CompleteNoetherianLocalAlgebra E) (z : FramedDeformation.OPt B) (s : B.R),
  FiniteDimensional ℚ_[l] E → IsDomain B.R → z s = 0 → s ≠ 0 →
  ∀ᶠ k in atTop, ∃ Q : Ideal B.R, Q.IsPrime ∧ s - (l : B.R) ^ k ∈ Q ∧ (l : B.R) ∉ Q

end CurveDefsAssembly
end Classicality

namespace Classicality
namespace CurveDefsAssembly

theorem curve_of (h1 : BaseCh) (h2 : DilInj) (h3 : TakesPrimePowerValues) : T.Curve := by
  intro l _ E h T _ α s 𝔮 z fd hq hfin hz hqz hs hsq N
  obtain ⟨E', A, π, z', fd', hA, hker, hC, hzz⟩ := h1 l E h T α 𝔮 z fd hq hfin hz hqz
  obtain ⟨ϖ, -, hϖ1, hϖ2⟩ := LocalLiftingRing.unif (l := l) (E := E') fd'
  have hϖ : FramedDeformation.Unif ϖ := ⟨hϖ1, hϖ2⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ‖(ϖ : Ql l)‖ ^ M ≤ ‖(l : Ql l)‖ ^ N := by
    have hp : 0 < ‖(l : Ql l)‖ ^ N := pow_pos (norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)) N
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hp hϖ1
    exact ⟨M, hM.le⟩
  have hs' : z' (π (α s)) = 0 := Subtype.ext (by rw [hzz]; simpa using hs)
  have hs0 : π (α s) ≠ 0 := fun h0 => hsq (hker ▸ RingHom.mem_ker.2 h0)
  obtain ⟨B, ι, zB, hB, hzι, hinj, hpw⟩ := h2 l E' ϖ A z' (π (α s)) M fd' hϖ hA hs' hs0
  have hιs : ι (π (α s)) ≠ 0 := fun h0 => hs0 (hinj (h0.trans (map_zero ι).symm))
  have hzs : zB (ι (π (α s))) = 0 := by rw [← AlgHom.comp_apply, hzι, hs']
  filter_upwards [h3 l E' B zB _ fd' hB hzs hιs] with k hk
  obtain ⟨y, hy, E'', fd'', hint⟩ := hk
  refine ⟨(y : B.R →+* Ql l).comp ((ι : A.R →+* B.R).comp π), ⟨fun c => ?_, ⟨E'', fd'', fun t => hint _⟩⟩, ?_, hy, fun t => ?_⟩
  · obtain ⟨c', hc', hπ⟩ := hC c
    simp only [RingHom.comp_apply, hπ, RingHom.coe_coe, AlgHom.commutes]
    rw [← hc']; rfl
  · intro t ht
    rw [← hker] at ht
    simp [RingHom.mem_ker.1 ht]
  · set a := π t
    have ha : z' (a - algebraMap (OE E') A.R (z' a)) = 0 := by simp
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (hpw _ ha)
    have key : y (ι a) - z t = (ϖ : Ql l) ^ M * y b := by
      have e1 := congrArg y hb
      rw [map_sub, AlgHom.commutes, map_sub, AlgHom.commutes, map_mul, map_pow, AlgHom.commutes] at e1
      rw [← hzz t]
      exact e1
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [key, norm_mul, norm_pow]
    calc ‖(ϖ : Ql l)‖ ^ M * ‖y b‖ ≤ ‖(ϖ : Ql l)‖ ^ M * 1 :=
          mul_le_mul_of_nonneg_left (LocalLiftingRing.mem_coefficientRing_iff.1 (hint b)).2 (pow_nonneg (norm_nonneg _) _)
      _ ≤ _ := by rw [mul_one]; exact hM

end CurveDefsAssembly
end Classicality
end
end
section

open LocalLiftingRing PolarisedDeformation AutomorphyLiftingStatement Filter IsLocalRing

noncomputable section
namespace Classicality
namespace CurveDescentInduction

theorem stab {B : Type} [CommRing B] [IsNoetherianRing B] (s p : B) :
    ∃ N : ℕ, ∀ x, s ∣ p ^ (N + 1) * x → s ∣ p ^ N * x := by
  let F : ℕ →o Ideal B :=
    { toFun := fun n =>
        { carrier := {x | s ∣ p ^ n * x}
          add_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq, mul_add] at *
            exact dvd_add ha hb
          zero_mem' := by simp
          smul_mem' := fun c x hx => by
            simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
            rw [mul_left_comm]; exact hx.mul_left c }
      monotone' := monotone_nat_of_le_succ fun n x hx => by
        change s ∣ p ^ n * x at hx
        change s ∣ p ^ (n + 1) * x
        rw [pow_succ', mul_assoc]; exact hx.mul_left p }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian B B) F
  refine ⟨N, fun x hx => ?_⟩
  have h1 : x ∈ F (N + 1) := hx
  rw [← hN (N + 1) (Nat.le_succ N)] at h1
  exact h1

theorem step {B : Type} [CommRing B] [IsDomain B] {s p : B} (hs : s ≠ 0) {N : ℕ}
    (hN : ∀ x, s ∣ p ^ (N + 1) * x → s ∣ p ^ N * x) (j : ℕ) (x : B)
    (hx : s - p ^ (N + 1 + j) ∣ p ^ (N + 1) * x) : s - p ^ (N + 1 + j) ∣ p ^ N * x := by
  obtain ⟨y, hy⟩ := hx
  have h1 : p ^ (N + 1) * (x + p ^ j * y) = s * y := by linear_combination hy
  obtain ⟨w, hw⟩ := hN _ ⟨y, h1⟩
  have h2 : y = p * w := mul_left_cancel₀ hs (by linear_combination p * hw - h1)
  exact ⟨w, by rw [h2] at hw; linear_combination hw⟩

theorem descend {B : Type} [CommRing B] {f p : B} {N : ℕ}
    (hN : ∀ x, f ∣ p ^ (N + 1) * x → f ∣ p ^ N * x) (m : ℕ) (h : f ∣ p ^ (N + m)) : f ∣ p ^ N := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    rw [pow_add]
    apply hN
    rwa [← pow_add, add_assoc, add_comm 1 m]

theorem main {B : Type} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsLocalRing B] {s p : B}
    (P : Ideal B) (hP : P.IsPrime) (hs : s ≠ 0) (hsP : s ∈ P) (hpP : p ∉ P) (hp : p ∈ maximalIdeal B) :
    ∀ᶠ k in atTop, ∃ Q : Ideal B, Q.IsPrime ∧ s - p ^ k ∈ Q ∧ p ∉ Q := by
  obtain ⟨N, hN⟩ := stab s p
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  by_contra hc
  push Not at hc
  have hr : p ∈ (Ideal.span {s - p ^ (N + 1 + j)}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro Q ⟨h1, h2⟩
    exact hc Q h2 (h1 (Ideal.mem_span_singleton_self _))
  obtain ⟨m, hm⟩ := hr
  rw [Ideal.mem_span_singleton] at hm
  obtain ⟨u, hu⟩ := descend (step hs hN j) m (by rw [pow_add p N m]; exact hm.mul_left _)
  have hun : IsUnit (1 + p * (p ^ j * u)) := by
    have := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(p * (p ^ j * u)))
      ((mem_maximalIdeal _).1 (neg_mem (Ideal.mul_mem_right _ _ hp)))
    simpa using this
  have h3 : p ^ N * (1 + p * (p ^ j * u)) ∈ P := by
    have : p ^ N * (1 + p * (p ^ j * u)) = s * u := by linear_combination hu
    rw [this]; exact P.mul_mem_right _ hsP
  rcases hP.mem_or_mem h3 with h | h
  · exact hpP (hP.mem_of_pow_mem _ h)
  · exact hP.ne_top (P.eq_top_of_isUnit_mem h hun)

end CurveDescentInduction

theorem primeAvoidingResidueChar_holds : CurveDefsAssembly.PrimeAvoidingResidueChar := by
  intro l _ E B z s _ hB hz hs
  refine CurveDescentInduction.main (RingHom.ker (z : B.R →+* OE E)) (RingHom.ker_isPrime _) hs hz ?_ ?_
  · intro h
    rw [RingHom.mem_ker, map_natCast] at h
    have h2 := congrArg (fun o : OE E => (o : Ql l)) h
    exact LocalLiftingRing.l_ne (l := l) (by simpa using h2)
  · have := B.lam (l : OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    rwa [map_natCast] at this

end Classicality

end
end
section

open LocalLiftingRing PolarisedDeformation AutomorphyLiftingStatement Filter

noncomputable section
namespace Classicality
namespace CurveHitting

theorem curveMeetsPoint_of (h1 : CurveDefsAssembly.PtInt) (h2 : CurveDefsAssembly.PrimeAvoidingResidueChar) : CurveDefsAssembly.TakesPrimePowerValues := by
  intro l _ E B z s fd hB hzs hs0
  filter_upwards [h2 l E B z s fd hB hzs hs0] with k hk
  obtain ⟨Q, hQ, hsQ, hlQ⟩ := hk
  obtain ⟨y, hy⟩ := ChangeOfWeight.LocalDimensionBounds.ptUnder fd B Q hQ hlQ
  refine ⟨y, ?_, h1 l E B y fd⟩
  have h0 : y (s - (l : B.R) ^ k) = 0 := hy hsQ
  rw [map_sub, map_pow, map_natCast, sub_eq_zero] at h0
  exact h0

end CurveHitting
end Classicality
end
end
section

open LocalLiftingRing PolarisedDeformation AutomorphyLiftingStatement

noncomputable section
namespace Classicality
namespace CurvePointIntegral

theorem span_mem {l : ℕ} [Fact l.Prime] {E : Cf l} (K : Cf l) (hE : E ≤ K) {Rg : Subalgebra (OE E) (Ql l)}
    (S : Set Rg) (hS : ∀ x ∈ S, (x : Ql l) ∈ K) :
    ∀ x ∈ Submodule.span (OE E) S, (x : Ql l) ∈ K := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
      have hc : (c : Ql l) ∈ K := hE (LocalLiftingRing.mem_coefficientRing_iff.1 c.2).1
      have e : ((c • x : Rg) : Ql l) = (c : Ql l) * (x : Ql l) := rfl
      rw [e]
      exact mul_mem hc hx

theorem ptInt : CurveDefsAssembly.PtInt := by
  intro l _ E A y fd
  obtain ⟨S, hS⟩ := (PolarisedDeformation.ca1.fin_pt fd A y).fg_top
  let T : Set (Ql l) := (fun b : y.range => (b : Ql l)) '' (S : Set y.range)
  have : Finite T := (S.finite_toSet.image _).to_subtype
  let F := IntermediateField.adjoin ℚ_[l] T
  have fF : FiniteDimensional ℚ_[l] F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E ⊔ F, IntermediateField.finiteDimensional_sup E F, fun a => ?_⟩
  rw [LocalLiftingRing.mem_coefficientRing_iff]
  refine ⟨?_, LocalLiftingRing.pt_le A y a⟩
  have ha : (⟨y a, a, rfl⟩ : y.range) ∈ Submodule.span (OE E) (S : Set y.range) := hS ▸ Submodule.mem_top
  exact span_mem (E ⊔ F) le_sup_left _ (fun x hx => (le_sup_right : F ≤ E ⊔ F)
    (IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩)) _ ha

end CurvePointIntegral
end Classicality
end
end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UltrametricSmallness
variable {l : ℕ} [Fact l.Prime]

theorem sum_lt {s : Finset ℕ} (f : ℕ → Ql l) {C : ℝ} (hC : 0 < C) (h : ∀ k ∈ s, ‖f k‖ < C) :
    ‖∑ k ∈ s, f k‖ < C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_lt_of_lt_of_lt₂ (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem root_small {x : Ql l} {r : ℝ} (hr : 0 ≤ r) (d : ℕ) (c : ℕ → Ql l)
    (hc : ∀ k < d, ‖c k‖ ≤ r ^ (d - k)) (h0 : x ^ d + ∑ k ∈ Finset.range d, c k * x ^ k = 0) : ‖x‖ ≤ r := by
  by_contra hx
  push Not at hx
  have hx0 : 0 < ‖x‖ := lt_of_le_of_lt hr hx
  have hs : ‖∑ k ∈ Finset.range d, c k * x ^ k‖ < ‖x‖ ^ d := by
    refine sum_lt _ (pow_pos hx0 d) fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [norm_mul, norm_pow]
    calc ‖c k‖ * ‖x‖ ^ k ≤ r ^ (d - k) * ‖x‖ ^ k := by gcongr; exact hc k hk'
      _ < ‖x‖ ^ (d - k) * ‖x‖ ^ k := by
          gcongr
          omega
      _ = ‖x‖ ^ d := by rw [← pow_add]; congr 1; omega
  have he : x ^ d = -∑ k ∈ Finset.range d, c k * x ^ k := eq_neg_of_add_eq_zero_left h0
  rw [← norm_neg, ← he, norm_pow] at hs
  exact lt_irrefl _ hs

theorem add_le {x y : Ql l} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  le_of_forall_gt fun d hd => norm_add_lt_of_lt_of_lt₂ (hx.trans_lt hd) (hy.trans_lt hd)

theorem unit_norm {A : Type} [CommRing A] {E' : Cf l} (β : A →+* Ql l) (hβ : ∀ a, β a ∈ OE E') {u : A}
    (hu : IsUnit u) : ‖β u‖ = 1 := by
  obtain ⟨v, rfl⟩ := hu
  have h1 : ‖β v‖ * ‖β ↑v⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have a1 := (mem_coefficientRing_iff.1 (hβ v)).2
  have a2 := (mem_coefficientRing_iff.1 (hβ ↑v⁻¹)).2
  exact le_antisymm a1 (by nlinarith [norm_nonneg (β v), norm_nonneg (β ↑v⁻¹)])

theorem max_small {A : Type} [CommRing A] [IsLocalRing A] {E' : Cf l} (fd : FiniteDimensional ℚ_[l] E')
    (β : A →+* Ql l) (hβ : ∀ a, β a ∈ OE E') {a : A} (ha : a ∈ IsLocalRing.maximalIdeal A) : ‖β a‖ < 1 := by
  by_contra h
  have h1 : ‖β a‖ = 1 := le_antisymm (mem_coefficientRing_iff.1 (hβ a)).2 (not_lt.1 h)
  obtain ⟨T, hT⟩ := net fd one_pos
  choose g hgT hg using fun k : ℕ => hT ⟨β (a ^ k), hβ _⟩
  let g' : ℕ → T := fun k => ⟨g k, hgT k⟩
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite g'
  have key : ∀ i j, i < j → g i = g j → False := by
    intro i j hij he
    have hd : ‖β (a ^ i) - β (a ^ j)‖ < 1 := by
      have e1 := hg i
      have e2 := hg j
      rw [he] at e1
      push_cast at e1 e2
      have := norm_add_lt_of_lt_of_lt₂ e1 (show ‖(g j : Ql l) - β (a ^ j)‖ < 1 by rw [norm_sub_rev]; exact e2)
      convert this using 2
      ring
    have hu : IsUnit (1 - a ^ (j - i)) := by
      have hm : a ^ (j - i) ∈ IsLocalRing.maximalIdeal A := Ideal.pow_mem_of_mem _ ha _ (by omega)
      by_contra hnu
      have h1m : 1 - a ^ (j - i) ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).2 hnu
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem h1m hm))
    have hn := unit_norm β hβ hu
    have e : β (a ^ i) - β (a ^ j) = β (a ^ i) * β (1 - a ^ (j - i)) := by
      rw [← map_mul, ← map_sub]
      congr 1
      rw [mul_sub, mul_one, ← pow_add]
      congr 2
      omega
    rw [e, norm_mul, hn, map_pow, norm_pow, h1] at hd
    simp at hd
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (congrArg Subtype.val he)
  · exact key j i h (congrArg Subtype.val he).symm

theorem pow_small {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {E' : Cf l}
    (fd : FiniteDimensional ℚ_[l] E') (β : A →+* Ql l) (hβ : ∀ a, β a ∈ OE E') :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ m : ℕ, ∀ a ∈ IsLocalRing.maximalIdeal A ^ m, ‖β a‖ ≤ ρ ^ m := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal A) : (IsLocalRing.maximalIdeal A).FG)
  let ρ : NNReal := s.sup fun g => ⟨‖β g‖, norm_nonneg _⟩
  have hρ1 : ρ < 1 := (Finset.sup_lt_iff (show (⊥ : NNReal) < 1 from zero_lt_one)).2 fun g hg =>
    show ‖β g‖ < 1 from max_small fd β hβ (hs ▸ Ideal.subset_span hg)
  have hle1 : ∀ t, ‖β t‖ ≤ 1 := fun t => (mem_coefficientRing_iff.1 (hβ t)).2
  have hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ‖β a‖ ≤ (ρ : ℝ) := by
    intro a ha
    rw [← hs] at ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun g => (⟨‖β g‖, norm_nonneg _⟩ : NNReal)) hx))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_le hx hy
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul, norm_mul]
      calc ‖β r‖ * ‖β x‖ ≤ 1 * ρ := mul_le_mul (hle1 r) hx (norm_nonneg _) zero_le_one
        _ = ρ := one_mul _
  refine ⟨ρ, ρ.2, hρ1, fun m => ?_⟩
  induction m with
  | zero => intro a _; simpa using hle1 a
  | succ k ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih x hx) (hm y hy) (norm_nonneg _) (pow_nonneg ρ.2 _)
    · rw [map_add]; exact add_le hx hy
end UltrametricSmallness
end Classicality
end
end
section

open Polynomial

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace KilledImageComposition
variable {A T M : Type} [CommRing A] [CommRing T] [AddCommGroup M] [Module T M] [Module A M]

theorem mem_smul_sub (I : Ideal A) (P : Submodule A M) (w : P) :
    (w : M) ∈ I • P ↔ w ∈ (I • ⊤ : Submodule A P) := by
  have e : Submodule.map P.subtype (I • ⊤) = I • P := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
  rw [← e, Submodule.mem_map]
  constructor
  · rintro ⟨w', hw', h⟩
    exact (Subtype.ext h : w' = w) ▸ hw'
  · exact fun h => ⟨w, h, rfl⟩

def preS (I : Ideal A) (W : Submodule A M) (q : T) : AddSubgroup M :=
  (I • W).toAddSubgroup.comap (DistribSMul.toAddMonoidHom M q)

theorem mem_preS {I : Ideal A} {W : Submodule A M} {q : T} {x : M} : x ∈ preS I W q ↔ q • x ∈ I • W := Iff.rfl

theorem preS_fin (I : Ideal A) (hI : Finite (A ⧸ I)) (W : Submodule A M) (hW : W.FG) (q : T)
    (hq : ∀ x : M, q • x ∈ W) : (preS I W q).FiniteIndex := by
  classical
  obtain ⟨s, z, hz⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hW
  let φ : M →+ M ⧸ (I • W) := (I • W).mkQ.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom M q)
  let F : (Fin s → A ⧸ I) → M ⧸ (I • W) := fun a => Submodule.Quotient.mk (∑ k, (a k).out • z k)
  have hsub : Set.range φ ⊆ Set.range F := by
    rintro _ ⟨x, rfl⟩
    have hx : q • x ∈ Submodule.span A (Set.range z) := hz ▸ hq x
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hx
    refine ⟨fun k => Ideal.Quotient.mk I (a k), ?_⟩
    show Submodule.Quotient.mk (∑ k, (Ideal.Quotient.mk I (a k)).out • z k) = Submodule.Quotient.mk (q • x)
    rw [Submodule.Quotient.eq, ← ha, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← sub_smul]
    refine Submodule.smul_mem_smul ?_ (hz ▸ Submodule.subset_span ⟨k, rfl⟩)
    rw [← Ideal.Quotient.eq]
    simp
  have : Finite φ.range := (Set.Finite.subset (Set.finite_range F) hsub).to_subtype
  have hk : φ.ker = preS I W q := by
    ext x
    simp [φ, mem_preS, Submodule.Quotient.mk_eq_zero]
  rw [← hk]
  exact AddSubgroup.finiteIndex_ker φ

theorem artin_rees_submodule [IsNoetherianRing A] (I : Ideal A) (W Λ : Submodule A M) (hW : W.FG) :
    ∃ k, ∀ n, ∀ x ∈ Λ, x ∈ I ^ (n + k) • W → x ∈ I ^ n • Λ := by
  have : Module.Finite A W := Module.Finite.iff_fg.2 hW
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (Λ.comap W.subtype)
  refine ⟨k, fun n x hx hxI => ?_⟩
  have hxW : x ∈ W := Submodule.smul_le_right hxI
  let w : W := ⟨x, hxW⟩
  have h1 : w ∈ (I ^ (n + k) • ⊤ : Submodule A W) := (mem_smul_sub _ W w).1 hxI
  have h3 : w ∈ (I ^ (n + k) • ⊤ : Submodule A W) ⊓ Λ.comap W.subtype := ⟨h1, hx⟩
  rw [hk (n + k) (Nat.le_add_left k n), Nat.add_sub_cancel] at h3
  have h4 := Submodule.mem_map_of_mem (f := W.subtype) h3
  rw [Submodule.map_smul''] at h4
  exact Submodule.smul_mono (le_refl _) (le_trans (Submodule.map_mono inf_le_right) (Submodule.map_comap_le _ _)) h4

theorem ch (α : A →+* T) (hα : ∀ (a : A) (x : M), a • x = α a • x) (I : Ideal A) (Λ : Submodule A M) (hΛ : Λ.FG)
    (b : T) (hb : ∀ x ∈ Λ, b • x ∈ I • Λ) :
    ∃ p : A[X], p.Monic ∧ (∀ k, p.coeff k ∈ I ^ (p.natDegree - k)) ∧ ∀ x ∈ Λ, p.eval₂ α b • x = 0 := by
  have : Module.Finite A Λ := Module.Finite.iff_fg.2 hΛ
  have hbΛ : ∀ x ∈ Λ, b • x ∈ Λ := fun x hx => Submodule.smul_le_right (hb x hx)
  let φ : Module.End A Λ :=
    { toFun := fun x => ⟨b • (x : M), hbΛ _ x.2⟩
      map_add' := fun x y => Subtype.ext (smul_add b (x : M) y)
      map_smul' := fun a x => Subtype.ext (by
        show b • (a • (x : M)) = a • (b • (x : M))
        rw [hα, hα, smul_comm]) }
  obtain ⟨p, hp, -, hc, h0⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero (R := A) (M := Λ) (f := φ) (I := I)
    (hI := by rintro _ ⟨x, rfl⟩; exact (mem_smul_sub I Λ _).1 (hb x x.2))
  refine ⟨p, hp, hc, fun x hx => ?_⟩
  have key : ∀ (q : A[X]) (y : Λ), ((aeval φ q) y : M) = q.eval₂ α b • (y : M) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => intro y; simp [hα]
    | add p q hp hq => intro y; simp [hp, hq, add_smul]
    | monomial n a ih =>
      intro y
      rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, ih, aeval_X,
        show eval₂ α b (C a * X ^ n * X) = eval₂ α b (C a * X ^ n) * b by rw [eval₂_mul, eval₂_X], mul_smul]
      rfl
  rw [← key p ⟨x, hx⟩, h0]
  rfl

def scalarImageSubmodule₂ (α : A →+* T) (hα : ∀ (a : A) (x : M), a • x = α a • x) (q : T) (P : Submodule T M) : Submodule A M where
  carrier := {y | ∃ x ∈ P, y = q • x}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
    exact ⟨x + x', P.add_mem hx hx', (smul_add q x x').symm⟩
  zero_mem' := ⟨0, P.zero_mem, (smul_zero q).symm⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    exact ⟨α a • x, P.smul_mem _ hx, by rw [hα, smul_comm]⟩

theorem span_set (α : A →+* T) (hα : ∀ (a : A) (x : M), a • x = α a • x) {s : ℕ} (z : Fin s → M) :
    {x | ∃ a : Fin s → A, x = ∑ k, α (a k) • z k} = (Submodule.span A (Set.range z) : Set M) := by
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun, hα]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem core [IsNoetherianRing A] (α : A →+* T) (hα : ∀ (a : A) (x : M), a • x = α a • x) (I : Ideal A)
    (hfin : ∀ n, Finite (A ⧸ I ^ n)) (q : T) (W0 : Submodule A M) (hW0 : W0.FG) (hq : ∀ x : M, q • x ∈ W0)
    (H : Submodule T M) (Clo : Set M → Prop) (N : ℕ → Set M)
    (hspan : ∀ (s : ℕ) (z : Fin s → M), Clo {x | ∃ a : Fin s → A, x = ∑ k, α (a k) • z k})
    (hpre : ∀ (b : T) (S : AddSubgroup M), Clo S → Clo ((b • ·) ⁻¹' S))
    (hdep : ∀ S : AddSubgroup M, Clo S → S.FiniteIndex → ∃ i, ∀ x ∈ N i, x ∈ S) (n : ℕ) :
    ∃ i, ∀ b : T, (∀ x ∈ H, b • x ∈ N i) → ∃ p : A[X], p.Monic ∧ (∀ k, p.coeff k ∈ (I ^ n) ^ (p.natDegree - k)) ∧
      ∀ x ∈ H, (q * p.eval₂ α b) • x = 0 := by
  let W := scalarImageSubmodule₂ α hα q ⊤
  let Λ := scalarImageSubmodule₂ α hα q H
  have hW : W.FG := Submodule.FG.of_le hW0 (by rintro _ ⟨x, -, rfl⟩; exact hq x)
  have hΛ : Λ.FG := Submodule.FG.of_le hW (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, trivial, rfl⟩)
  obtain ⟨k, hk⟩ := artin_rees_submodule I W Λ hW
  have hIW : (I ^ (n + k) • W).FG := Submodule.FG.of_le hW Submodule.smul_le_right
  obtain ⟨s, z, hz⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hIW
  have hC0 : Clo ((I ^ (n + k) • W).toAddSubgroup : Set M) := by
    have := hspan s z
    rwa [span_set α hα z, hz] at this
  obtain ⟨i, hi⟩ := hdep (preS (I ^ (n + k)) W q) (hpre q _ hC0)
    (preS_fin _ (hfin _) W hW q fun x => ⟨x, trivial, rfl⟩)
  refine ⟨i, fun b hb => ?_⟩
  have hbΛ : ∀ y ∈ Λ, b • y ∈ I ^ n • Λ := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : q • (b • x) ∈ I ^ (n + k) • W := mem_preS.1 (hi _ (hb x hx))
    rw [smul_comm]
    exact hk n _ ⟨b • x, H.smul_mem b hx, rfl⟩ h1
  obtain ⟨p, hp, hc, h0⟩ := ch α hα (I ^ n) Λ hΛ b hbΛ
  refine ⟨p, hp, hc, fun x hx => ?_⟩
  rw [mul_comm, mul_smul]
  exact h0 _ ⟨x, hx, rfl⟩

open ChangeOfWeight Filter in
theorem smul_coe_eq_zero_of_killsCohomologyImage {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) {T' T : ComplexTower₂ R} (f : T'.Hom T) (j i : ℕ)
    (b : ∀ n, R n) (hK : ∀ᶠ n in (U : Filter ℕ), KillsCohomologyImage f j i n (b n)) (x : T.L U j)
    (hx : x ∈ LinearMap.range (f.lm U j)) : (b • x).1 i = 0 := by
  obtain ⟨z, rfl⟩ := hx
  show b • upH U (fun n => f.f n i) j (z.1 (f.σ i)) = 0
  induction z.1 (f.σ i) using Submodule.Quotient.induction_on with
  | H v =>
    change b • (Submodule.Quotient.mk (fun n => hm (f.f n i) j (v n)) : UPr U R fun n => ComplexCohomology (T.X n i) j) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show ∀ᶠ n in (U : Filter ℕ), b n • hm (f.f n i) j (v n) = 0
    exact hK.mono fun n hn => hn (v n)
end KilledImageComposition
end Classicality
end
end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace Classicality
namespace LyingOverUnitTorsion

theorem curve_substatement : T.LyingOverForSupports := by
  intro l _ T₀ T M _ _ _ _ φ S z x hS hz
  obtain ⟨z', h1, h2⟩ := LyingOverPointExistence.exists_point (K := Ql l) φ S z x hS hz
  exact ⟨z', fun b _ => h1 b, h2⟩

theorem unitTors (hFinQ : T.OperatorQuotientFinite) : T.UnitTors := by
  intro l _ E h T₀ T M _ _ _ _ ρ α r k z f g s t hE hfin hz ht hf hu hg x
  classical
  haveI : IsNoetherianRing (PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal hE (Fin h)).noeth
  obtain ⟨I, c, hIfin, hI1, hI2⟩ := hFinQ (PS E h) T M (ρ.comp α) l hfin
  haveI : IsNoetherianRing (T ⧸ I) := by
    letI := ((Ideal.Quotient.mk I).comp (ρ.comp α)).toAlgebra
    haveI : Module.Finite (PS E h) (T ⧸ I) := hIfin
    exact IsNoetherianRing.of_finite (PS E h) _
  have hint : ∀ y : T, ∃ P : Polynomial T₀, P.Monic ∧ P.eval₂ ρ y ∈ I := by
    intro y
    obtain ⟨P, hP, hPy⟩ := RingHom.IsIntegral.of_finite hIfin (Ideal.Quotient.mk I y)
    refine ⟨P.map α, hP.map α, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    exact hPy
  obtain ⟨E', -, hE'⟩ := hz.fin
  have hz1 : ∀ b, ‖z b‖ ≤ 1 := fun b => LocalLiftingRing.nle (E := E') ⟨z b, hE' b⟩
  have hp : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  have hu' : ∀ i, ρ (α s) ^ k * ρ (α t) ∈ Ideal.span (Set.range g) ^ i ⊔ I := by
    intro i
    obtain ⟨y, hy, hyM⟩ := hu i
    have hI : ρ (α (s ^ k * t)) + y ∈ I := hI2 _ fun m => ⟨0, by
      rw [pow_zero, one_mul]
      have : ρ (α (s ^ k * t)) + y = f - (f - ρ (α (s ^ k * t)) - y) := by ring
      rw [this, sub_smul, hyM m, hf m, sub_zero]⟩
    have : ρ (α s) ^ k * ρ (α t) = -y + (ρ (α (s ^ k * t)) + y) := by
      simp only [map_mul, map_pow]; ring
    rw [this]
    exact Submodule.add_mem_sup (Submodule.neg_mem _ hy) hI
  obtain ⟨b, hb, e', hbe⟩ := TorsionAnnihilatorNormBound.core ρ z l hp I c hI1 hI2 hint hz1 (α s) (α t) k g hu' ht hg x
  exact ⟨b, by rwa [RingHom.mem_ker], e', hbe⟩

end LyingOverUnitTorsion

theorem curve_substatement_holds : T.LyingOverForSupports := LyingOverUnitTorsion.curve_substatement

theorem unitTors_holds (hFinQ : T.OperatorQuotientFinite) : T.UnitTors := LyingOverUnitTorsion.unitTors hFinQ

end Classicality
end
end
