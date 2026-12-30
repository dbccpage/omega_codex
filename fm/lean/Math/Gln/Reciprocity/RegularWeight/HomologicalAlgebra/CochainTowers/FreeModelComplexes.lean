import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.LongExactSequences
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.Families.Classicality.FreeModelExactness
section

open ChangeOfWeight CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace CochainShortExact
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem coefficientChangeMap_apply {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (v : (cyC 𝒜 ℬ N).X j) (y : Fin (j + 1) → Γ × Y) :
    ((coefficientChangeMap 𝒜 ℬ u).f j v).1 y = u.hom (v.1 y) := by
  show (if 𝒜.fr.mem (Set.range y) then u.hom (v.1 y) else 0) = u.hom (v.1 y)
  split_ifs with h
  · rfl
  · rw [v.2.2 y (Or.inl h), map_zero]

variable {𝒜 ℬ}

theorem coefficientChangeMap_injective₃ {N N' : Rep.{0} T Γ} {u : N ⟶ N'} (hu : Function.Injective u.hom) (j : ℕ) :
    Function.Injective ((coefficientChangeMap 𝒜 ℬ u).f j) := by
  intro v v' h
  refine Subtype.ext (funext fun y => hu ?_)
  rw [← coefficientChangeMap_apply 𝒜 ℬ u j v y, ← coefficientChangeMap_apply 𝒜 ℬ u j v' y, h]

theorem range_coefficientChangeMap_eq_ker {N₁ N₂ N₃ : Rep.{0} T Γ} {u : N₁ ⟶ N₂} {w : N₂ ⟶ N₃} (hu : Function.Injective u.hom)
    (hx : Function.Exact u.hom w.hom) (j : ℕ) :
    LinearMap.range ((coefficientChangeMap 𝒜 ℬ u).f j) = LinearMap.ker ((coefficientChangeMap 𝒜 ℬ w).f j) := by
  ext c
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨v, rfl⟩
    refine Subtype.ext (funext fun y => ?_)
    rw [coefficientChangeMap_apply, coefficientChangeMap_apply]
    exact (hx _).2 ⟨_, rfl⟩
  · intro h
    have hy : ∀ y, ∃ x, u.hom x = c.1 y := fun y => (hx _).1 (by
      rw [← coefficientChangeMap_apply 𝒜 ℬ w j c y, h]; rfl)
    choose p hp using hy
    refine ⟨⟨p, fun γ y => hu ?_, fun y hy' => hu ?_⟩, Subtype.ext (funext fun y => ?_)⟩
    · rw [hp, c.2.1 γ y, ← hp y]
      exact (Rep.hom_comm_apply u γ (p y)).symm
    · rw [hp, c.2.2 y hy', map_zero]
    · exact (coefficientChangeMap_apply 𝒜 ℬ u j _ y).trans (hp y)

theorem coefficientChangeMap_surjective₂ {N₂ N₃ : Rep.{0} T Γ} {w : N₂ ⟶ N₃} (hw : Function.Surjective w.hom) (j : ℕ) :
    Function.Surjective ((coefficientChangeMap 𝒜 ℬ w).f j) := by
  intro c
  let s : N₃.V → N₂.V := fun x => if x = 0 then 0 else Function.surjInv hw x
  have hs : ∀ x, w.hom (s x) = x := fun x => by
    by_cases h : x = 0
    · subst h; simp only [s, if_pos rfl]; exact map_zero _
    · simp only [s, if_neg h]; exact Function.surjInv_eq hw x
  have hs0 : s 0 = 0 := if_pos rfl
  let g0 : (Fin (j + 1) → Γ × Y) → Γ := fun y => (y 0).1
  have hg0 : ∀ (γ : Γ) y, g0 (γ • y) = γ * g0 y := fun γ y => rfl
  have hr : ∀ (γ : Γ) y, (g0 (γ • y))⁻¹ • (γ • y) = (g0 y)⁻¹ • y := fun γ y => by
    rw [hg0, smul_smul, mul_inv_rev, inv_mul_cancel_right]
  refine ⟨⟨fun y => N₂.ρ (g0 y) (s (c.1 ((g0 y)⁻¹ • y))), fun γ y => ?_, fun y hy => ?_⟩,
    Subtype.ext (funext fun y => ?_)⟩
  · show N₂.ρ (g0 (γ • y)) (s (c.1 ((g0 (γ • y))⁻¹ • (γ • y)))) = N₂.ρ γ (N₂.ρ (g0 y) (s (c.1 ((g0 y)⁻¹ • y))))
    rw [hr, hg0, map_mul]; rfl
  · show N₂.ρ (g0 y) (s (c.1 ((g0 y)⁻¹ • y))) = 0
    rw [c.2.2 _ (by rwa [𝒜.fr.smul_iff, ℬ.fr.smul_iff]), hs0, map_zero]
  · refine (coefficientChangeMap_apply 𝒜 ℬ w j _ y).trans ?_
    show w.hom (N₂.ρ (g0 y) (s (c.1 ((g0 y)⁻¹ • y)))) = c.1 y
    rw [Rep.hom_comm_apply, hs, ← c.2.1, smul_inv_smul]

theorem coefficientChangeMap_shortExact₂ {N₁ N₂ N₃ : Rep.{0} T Γ} {u : N₁ ⟶ N₂} {w : N₂ ⟶ N₃} (hu : Function.Injective u.hom)
    (hw : Function.Surjective w.hom) (hx : Function.Exact u.hom w.hom) :
    KillingAlongLongExactSequence.IsShortExactComplexes (coefficientChangeMap 𝒜 ℬ u) (coefficientChangeMap 𝒜 ℬ w) :=
  fun j => ⟨coefficientChangeMap_injective₃ hu j, coefficientChangeMap_surjective₂ hw j, range_coefficientChangeMap_eq_ker hu hx j⟩

end CochainShortExact
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace InductionExactness
open VanishingShiftDefs
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : FiniteCoefficientModule A P.Δ)
  {F₁ F₂ : ModuleCat.{0} A ⥤ Rep.{0} R Γ}

theorem natural_comm_functorMap {a : F₁.obj (ModuleCat.of A M.X) ⟶ F₂.obj (ModuleCat.of A M.X)} (ha : NatAt a) (φ : M.X →ₗ[A] M.X) (v) :
    a.hom (fm F₁ φ v) = fm F₂ φ (a.hom v) :=
  ha (ModuleCat.ofHom φ) v

variable {P M}

def inducedLinearMap₂ {a : F₁.obj (ModuleCat.of A M.X) ⟶ F₂.obj (ModuleCat.of A M.X)} (ha : NatAt a) : IndS P F₁ M →ₗ[R] IndS P F₂ M where
  toFun f := ⟨fun g => a.hom (f.1 g), fun k hk g => by
    show fm F₂ _ (a.hom (f.1 (g * k))) = a.hom (f.1 g)
    rw [← natural_comm_functorMap P M ha, f.2 k hk g]⟩
  map_add' f f' := Subtype.ext (funext fun g => map_add a.hom _ _)
  map_smul' c f := Subtype.ext (funext fun g => a.hom.toLinearMap.map_smul c _)

theorem inducedLinearMap_apply {a : F₁.obj (ModuleCat.of A M.X) ⟶ F₂.obj (ModuleCat.of A M.X)} (ha : NatAt a) (f : IndS P F₁ M) (g : 𝒢) :
    (inducedLinearMap₂ ha f).1 g = a.hom (f.1 g) := rfl

def indLin2 (φ : IndS P F₁ M →ₗ[R] IndS P F₂ M) (h : ∀ a f, φ (indU P F₁ M a f) = indU P F₂ M a (φ f)) :
    Ind P F₁ M →ₗ[MvPolynomial σ R] Ind P F₂ M where
  toFun := φ
  map_add' := φ.map_add
  map_smul' c f := by
    suffices H : ∀ f : IndS P F₁ M, φ (indA P F₁ M c f) = indA P F₂ M c (φ f) from H f
    intro f
    induction c using MvPolynomial.induction_on generalizing f with
    | C r => simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p a hp => simp [indA_X, hp, h]

def inducedRepHom₂ {a : F₁.obj (ModuleCat.of A M.X) ⟶ F₂.obj (ModuleCat.of A M.X)} (ha : NatAt a) : indRep P F₁ M ⟶ indRep P F₂ M :=
  Rep.ofHom ⟨indLin2 (inducedLinearMap₂ (F₁ := F₁) (F₂ := F₂) ha) fun c f => Subtype.ext (funext fun g => by
      show a.hom (∑ x ∈ P.rep c, fm F₁ (M.act x) (f.1 (g * x))) = ∑ x ∈ P.rep c, fm F₂ (M.act x) (a.hom (f.1 (g * x)))
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ => natural_comm_functorMap P M ha _ _),
    fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show a.hom ((F₁.obj (ModuleCat.of A M.X)).ρ γ (f.1 (P.ι γ⁻¹ * g))) = (F₂.obj (ModuleCat.of A M.X)).ρ γ (a.hom (f.1 (P.ι γ⁻¹ * g)))
      exact Rep.hom_comm_apply a γ _)⟩

theorem inducedRepHom_apply {a : F₁.obj (ModuleCat.of A M.X) ⟶ F₂.obj (ModuleCat.of A M.X)} (ha : NatAt a) (f : indRep P F₁ M) (g : 𝒢) :
    ((inducedRepHom₂ ha).hom f).1 g = a.hom (f.1 g) := rfl

variable {F₃ : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {a : F₁.obj (ModuleCat.of A M.X) ⟶ F₂.obj (ModuleCat.of A M.X)}
  {b : F₂.obj (ModuleCat.of A M.X) ⟶ F₃.obj (ModuleCat.of A M.X)}

theorem ind_inj (ha : NatAt a) (hi : Function.Injective a.hom) : Function.Injective (inducedRepHom₂ ha).hom := fun f f' h =>
  Subtype.ext (funext fun g => hi (by rw [← inducedRepHom_apply ha f g, ← inducedRepHom_apply ha f' g, h]))

theorem ind_exact (ha : NatAt a) (hb : NatAt b) (hi : Function.Injective a.hom) (hx : Function.Exact a.hom b.hom) :
    Function.Exact (inducedRepHom₂ ha).hom (inducedRepHom₂ hb).hom := by
  intro f
  constructor
  · intro h
    have hy : ∀ g, ∃ x, a.hom x = f.1 g := fun g => (hx _).1 (by rw [← inducedRepHom_apply hb f g, h]; rfl)
    choose p hp using hy
    refine ⟨⟨p, fun k hk g => hi ?_⟩, Subtype.ext (funext fun g => hp g)⟩
    rw [natural_comm_functorMap P M ha, hp, hp]; exact f.2 k hk g
  · rintro ⟨f₁, rfl⟩
    refine Subtype.ext (funext fun g => ?_)
    rw [inducedRepHom_apply, inducedRepHom_apply]; exact (hx _).2 ⟨_, rfl⟩

theorem ind_surj (hb : NatAt b) (hs : Function.Surjective b.hom) : Function.Surjective (inducedRepHom₂ hb).hom := by
  intro f
  let s := Function.surjInv hs
  let rp : 𝒢 → 𝒢 := fun g => (QuotientGroup.mk g : 𝒢 ⧸ P.K).out
  have hrp : ∀ g, g⁻¹ * rp g ∈ P.K := fun g => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul P.K g
    show g⁻¹ * (QuotientGroup.mk g : 𝒢 ⧸ P.K).out ∈ P.K
    rw [hh, inv_mul_cancel_left]; exact h.2
  have hrpk : ∀ g k, k ∈ P.K → rp (g * k) = rp g := fun g k hk => by
    have e : (QuotientGroup.mk (g * k) : 𝒢 ⧸ P.K) = QuotientGroup.mk g :=
      QuotientGroup.eq.2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact inv_mem hk)
    show (QuotientGroup.mk (g * k) : 𝒢 ⧸ P.K).out = (QuotientGroup.mk g : 𝒢 ⧸ P.K).out
    rw [e]
  let kd : 𝒢 → P.Δ := fun g => ⟨g⁻¹ * rp g, P.le _ (hrp g)⟩
  refine ⟨⟨fun g => fm F₂ (M.act (kd g)) (s (f.1 (rp g))), fun k hk g => ?_⟩, Subtype.ext (funext fun g => ?_)⟩
  · have e : (⟨k, P.le k hk⟩ : P.Δ) * kd (g * k) = kd g := Subtype.ext (by
      show k * ((g * k)⁻¹ * rp (g * k)) = g⁻¹ * rp g
      rw [hrpk g k hk]; group)
    show fm F₂ (M.act ⟨k, P.le k hk⟩) (fm F₂ (M.act (kd (g * k))) (s (f.1 (rp (g * k))))) =
      fm F₂ (M.act (kd g)) (s (f.1 (rp g)))
    rw [functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul, e, hrpk g k hk]
  · show b.hom (fm F₂ (M.act (kd g)) (s (f.1 (rp g)))) = f.1 g
    rw [natural_comm_functorMap P M hb, Function.surjInv_eq hs]
    have := f.2 _ (hrp g) g
    rwa [mul_inv_cancel_left] at this

end InductionExactness
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory

namespace Classicality
namespace InducedCochainExactness

theorem inducedCochainExact_holds : VanishingShiftDefs.InducedCochainExact := by
  intro A R Γ 𝒢 σ Y _ _ _ _ _ P 𝒜 ℬ F₁ F₂ F₃ M a b ha hb hab
  exact ⟨coefficientChangeMap 𝒜 ℬ (InductionExactness.inducedRepHom₂ ha), coefficientChangeMap 𝒜 ℬ (InductionExactness.inducedRepHom₂ hb),
    CochainShortExact.coefficientChangeMap_shortExact₂ (InductionExactness.ind_inj ha hab.1) (InductionExactness.ind_surj hb hab.2.1) (InductionExactness.ind_exact ha hb hab.1 hab.2.2)⟩

end InducedCochainExactness

theorem vShiftR_holds : VanishingShiftDefs.VShiftR :=
  VanishingShiftAssembly.vShiftR_of InducedCochainExactness.inducedCochainExact_holds OneRelationExactSequence.oneRelationShortExact_holds NoRelationExactSequence.noRelationShortExact_holds

end Classicality

end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace KillingLimitModules
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem kil_of_top_of_lt {T : ComplexTower₂ R} {D : ℕ} (hT : T.Top U D) {j : ℕ} (hj : D < j) (b : ∀ n, R n) : T.KillsCohomology₂ U j b := fun i =>
  (hT i j hj).mono fun n hn x => Subsingleton.elim _ _

theorem smul_limit_eq_zero_of_kil {T : ComplexTower₂ R} {j : ℕ} {b : ∀ n, R n} (h : T.KillsCohomology₂ U j b) (x : T.L U j) : b • x = 0 :=
  (Classicality.twLaw_holds R U).2.2.2.1 T j b h x

theorem exists_monic_pow_mul_kills_limit {O : Type} [CommRing O] [IsNoetherianRing O] (α : O →+* ∀ n, R n) (p : ℕ) (T : ComplexTower₂ R) (D : ℕ)
    (hT : T.Top U D) (hF : ∀ j, IsFiniteUpToPower α p (T.L U j)) :
    ∃ K : ℕ, ∀ b : ∀ n, R n, ∃ Ψ : Polynomial O, Ψ.Monic ∧
      ∀ j (x : T.L U j), (α ((p : O) ^ K) * Ψ.eval₂ α b) • x = 0 := by
  have hQ := fun j => Classicality.finiteQuotient_holds O (∀ n, R n) (T.L U j) α p (hF j)
  choose I c hfin hkill hI using hQ
  refine ⟨∑ j ∈ Finset.range (D + 1), c j, fun b => ?_⟩
  have hint : ∀ j, ∃ Φ : Polynomial O, Φ.Monic ∧ Φ.eval₂ α b ∈ I j := by
    intro j
    obtain ⟨Φ, hm, he⟩ := (hfin j).to_isIntegral (Ideal.Quotient.mk (I j) b)
    refine ⟨Φ, hm, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]
    exact he
  choose Φ hm hΦ using hint
  refine ⟨∏ j ∈ Finset.range (D + 1), Φ j, Polynomial.monic_prod_of_monic _ _ fun j _ => hm j, fun j x => ?_⟩
  rcases lt_or_ge D j with hj | hj
  · exact smul_limit_eq_zero_of_kil (kil_of_top_of_lt hT hj _) x
  · have hmem : j ∈ Finset.range (D + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem Φ hmem
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hmem)
    have key : α ((p : O) ^ (∑ j ∈ Finset.range (D + 1), c j)) * (∏ j ∈ Finset.range (D + 1), Φ j).eval₂ α b =
        ((p : ∀ n, R n) ^ e * q.eval₂ α b) * ((p : ∀ n, R n) ^ c j * (Φ j).eval₂ α b) := by
      rw [hq, he, Polynomial.eval₂_mul, map_pow, map_natCast]; ring
    rw [key, mul_smul, hkill j _ (hΦ j), smul_zero]

theorem exists_monic_poly_kills_cohomology {O : Type} [CommRing O] [IsNoetherianRing O] (α : O →+* ∀ n, R n) (p : ℕ) (T : ComplexTower₂ R) (c : O) (D : ℕ)
    (hT : T.Top U D) (hF : ∀ j, IsFiniteUpToPower α p (T.L U j)) (hL : LevAt T U (α c)) :
    ∃ K : ℕ, ∀ b : ∀ n, R n, ∃ Ψ : Polynomial O, Ψ.Monic ∧ ∀ j, T.KillsCohomology₂ U j (α ((p : O) ^ K * c) * Ψ.eval₂ α b) := by
  obtain ⟨K, hK⟩ := exists_monic_pow_mul_kills_limit α p T D hT hF
  refine ⟨2 * K, fun b => ?_⟩
  obtain ⟨Ψ, hm, hk⟩ := hK b
  refine ⟨Ψ ^ 2, hm.pow 2, fun j => ?_⟩
  have h2 := hL _ hk j
  convert h2 using 1
  rw [Polynomial.eval₂_pow, map_mul, map_pow, map_pow]; ring

theorem part2 {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] (α : O →+* ∀ n, R n) (p : ℕ) (T : ComplexTower₂ R)
    (c : O) (D : ℕ) (hT : T.Top U D) (hF : ∀ j, IsFiniteUpToPower α p (T.L U j)) (hL : LevAt T U (α c)) (hp : (p : O) ≠ 0)
    (hc : c ≠ 0) (a : ∀ n, R n) : ∃ Φ : Polynomial O, Φ ≠ 0 ∧ ∀ j, T.KillsCohomology₂ U j (Φ.eval₂ α a) := by
  obtain ⟨K, hK⟩ := exists_monic_poly_kills_cohomology α p T c D hT hF hL
  obtain ⟨Ψ, hm, hk⟩ := hK a
  refine ⟨Polynomial.C ((p : O) ^ K * c) * Ψ,
    mul_ne_zero (Polynomial.C_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hp) hc)) hm.ne_zero, fun j => ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
  exact hk j

theorem part1 {O : Type} [CommRing O] (α : O →+* ∀ n, R n) (p : ℕ) (T : ComplexTower₂ R) (c : O) (D : ℕ)
    (hT : T.Top U D) (hF : ∀ j, IsFiniteUpToPower α p (T.L U j)) (hL : LevAt T U (α c)) (z : Ideal (∀ n, R n)) (hz : z.IsPrime)
    (hp : (p : ∀ n, R n) ∉ z) (hc : α c ∉ z) : T.OccursInCohomology U z ↔ ∃ j, ¬ ZeroAt z (T.L U j) := by
  constructor
  · intro hO
    by_contra hne
    push Not at hne
    have hB : ∀ j, ∃ B ∉ z, ∀ x : T.L U j, B • x = 0 := by
      intro j
      obtain ⟨e, r, y, hy⟩ := hF j
      choose b hb hby using fun k => hne j (y k)
      refine ⟨(p : ∀ n, R n) ^ e * ∏ k, b k, fun h => ?_, fun x => ?_⟩
      · rcases hz.mem_or_mem h with h' | h'
        · exact hp (hz.mem_of_pow_mem _ h')
        · obtain ⟨k, -, hk⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hz)).1 h'
          exact hb k hk
      · obtain ⟨a, ha⟩ := hy x
        rw [mul_comm, mul_smul, ha, Finset.smul_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ k)
        rw [smul_comm, hq, mul_comm, mul_smul, hby k, smul_zero, smul_zero]
    choose B hBz hBk using hB
    have hPz : ∏ j ∈ Finset.range (D + 1), B j ∉ z := fun h => by
      obtain ⟨k, -, hk⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hz)).1 h
      exact hBz k hk
    have hPk : ∀ j (x : T.L U j), (∏ j ∈ Finset.range (D + 1), B j) • x = 0 := by
      intro j x
      rcases lt_or_ge D j with hj | hj
      · exact smul_limit_eq_zero_of_kil (kil_of_top_of_lt hT hj _) x
      · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem B (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
        rw [hq, mul_comm, mul_smul, hBk j x, smul_zero]
    rcases hz.mem_or_mem (hO _ (hL _ hPk)) with h | h
    · exact hPz (hz.mem_of_pow_mem _ h)
    · exact hc h
  · rintro ⟨j, hj⟩ b hb
    by_contra hbz
    exact hj fun x => ⟨b, hbz, smul_limit_eq_zero_of_kil (hb j) x⟩

end KillingLimitModules
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CohomologyAnnihilatorIdeal
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

def cohomologyAnnihilator (T : ComplexTower₂ R) : Ideal (∀ n, R n) where
  carrier := {b | ∀ j, T.KillsCohomology₂ U j b}
  add_mem' := fun {x y} hx hy j i => ((hx j i).and (hy j i)).mono fun n h v => by
    rw [Pi.add_apply, add_smul, h.1, h.2, add_zero]
  zero_mem' := fun j i => Filter.Eventually.of_forall fun n v => zero_smul _ _
  smul_mem' := fun a x hx j i => (hx j i).mono fun n h v => by
    rw [smul_eq_mul, Pi.mul_apply, mul_smul, h, smul_zero]

theorem mem_cohomologyAnnihilator₂ {T : ComplexTower₂ R} {b : ∀ n, R n} : b ∈ cohomologyAnnihilator (U := U) T ↔ ∀ j, T.KillsCohomology₂ U j b := Iff.rfl

def rhoP {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] (ρ : ∀ n, R₀ n →+* R n) : (∀ n, R₀ n) →+* ∀ n, R n :=
  RingHom.pi fun n => (ρ n).comp (Pi.evalRingHom _ n)

theorem coordwiseRingHom_apply {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] (ρ : ∀ n, R₀ n →+* R n) (b : ∀ n, R₀ n) :
    rhoP ρ b = fun n => ρ n (b n) := rfl

theorem part3 {O : Type} [CommRing O] (α : O →+* ∀ n, R n) (T : ComplexTower₂ R) (s : O)
    (hK : ∀ b : ∀ n, R n, ∃ Ψ : Polynomial O, Ψ.Monic ∧ ∀ j, T.KillsCohomology₂ U j (α s * Ψ.eval₂ α b))
    (R₀ : ℕ → Type) [∀ n, CommRing (R₀ n)] (ρ : ∀ n, R₀ n →+* R n) (α₀ : O →+* ∀ n, R₀ n) (z₀ : Ideal (∀ n, R₀ n))
    (hz₀ : z₀.IsPrime) (hρ : ∀ o n, ρ n (α₀ o n) = α o n) (hs : α₀ s ∉ z₀) (hO : (T.res ρ).OccursInCohomology U z₀) :
    ∃ z : Ideal (∀ n, R n), z.IsPrime ∧ T.OccursInCohomology U z ∧ ∀ b, (fun n => ρ n (b n) : ∀ n, R n) ∈ z ↔ b ∈ z₀ := by
  have hαρ : ∀ o, rhoP ρ (α₀ o) = α o := fun o => funext fun n => hρ o n
  have hI₀ : ∀ a, rhoP ρ a ∈ cohomologyAnnihilator (U := U) T → a ∈ z₀ := fun a ha => hO a fun j =>
    (((Classicality.twLaw_holds R U).2.2.2.2.2.2 R₀ ρ T).2.2.1 j a).2 (ha j)
  let I := cohomologyAnnihilator (U := U) T
  let C := (∀ n, R n) ⧸ I
  let φ : (∀ n, R₀ n) →+* C := (Ideal.Quotient.mk I).comp (rhoP ρ)
  let A' := Localization.Away (α₀ s)
  let C' := Localization.Away (φ (α₀ s))
  let φ' : A' →+* C' := IsLocalization.Away.map A' C' φ (α₀ s)
  let _ : Algebra A' C' := φ'.toAlgebra
  have hφ' : ∀ a, φ' (algebraMap _ A' a) = algebraMap C C' (φ a) := fun a => IsLocalization.map_eq _ _
  have hφs : φ (α₀ s) = Ideal.Quotient.mk I (α s) := by
    show Ideal.Quotient.mk I (rhoP ρ (α₀ s)) = _; rw [hαρ]
  obtain ⟨v, hv⟩ := (IsLocalization.map_units A'
    (⟨α₀ s, Submonoid.mem_powers _⟩ : Submonoid.powers (α₀ s))).exists_right_inv
  have hu : algebraMap C C' (φ (α₀ s)) * φ' v = 1 := by rw [← hφ', ← map_mul, hv, map_one]
  have hcomp : φ'.comp ((algebraMap _ A').comp α₀) = (algebraMap C C').comp ((Ideal.Quotient.mk I).comp α) := by
    ext o
    show φ' (algebraMap _ A' (α₀ o)) = algebraMap C C' (Ideal.Quotient.mk I (α o))
    rw [hφ', ← hαρ]; rfl
  have hint : ∀ x : C, IsIntegral A' (algebraMap C C' x) := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨Ψ, hm, hk⟩ := hK b
    refine ⟨Ψ.map ((algebraMap _ A').comp α₀), hm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂]
    have h0 : Ideal.Quotient.mk I (α s * Ψ.eval₂ α b) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hk
    have h1 : algebraMap C C' (φ (α₀ s)) * algebraMap C C' (Ideal.Quotient.mk I (Ψ.eval₂ α b)) = 0 := by
      have h0' : φ (α₀ s) * Ideal.Quotient.mk I (Ψ.eval₂ α b) = 0 := by rw [hφs, ← map_mul, h0]
      rw [← map_mul, h0', map_zero]
    calc _ = φ' v * (algebraMap C C' (φ (α₀ s)) * algebraMap C C' (Ideal.Quotient.mk I (Ψ.eval₂ α b))) := by
            rw [← mul_assoc, mul_comm (φ' v), hu, one_mul]
      _ = 0 := by rw [h1, mul_zero]
  have : Algebra.IsIntegral A' C' := ⟨fun y => by
    obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj (φ (α₀ s)) y
    have hy : y = algebraMap C C' x * φ' v ^ k := by
      rw [← hx, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
    have hvi : IsIntegral A' (φ' v) := isIntegral_algebraMap (x := v)
    rw [hy]
    exact (hint x).mul (hvi.pow k)⟩
  have hdis : Disjoint (Submonoid.powers (α₀ s) : Set (∀ n, R₀ n)) z₀ := Set.disjoint_left.2 fun x hx hxz => by
    obtain ⟨k, rfl⟩ := hx
    exact hs (hz₀.mem_of_pow_mem k hxz)
  have hP := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (α₀ s)) A' z₀ hz₀ hdis
  have hcm := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (α₀ s)) A' hz₀ hdis
  have hker : (⊥ : Ideal C').comap (algebraMap A' C') ≤ Ideal.map (algebraMap _ A') z₀ := by
    intro w hw
    rw [Ideal.mem_comap, Ideal.mem_bot, RingHom.algebraMap_toAlgebra] at hw
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (α₀ s) w
    have h1 : algebraMap C C' (φ a) = 0 := by rw [← hφ', ← ha, map_mul, hw, zero_mul]
    obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (φ (α₀ s))) C' (φ a)).1 h1
    obtain ⟨e, rfl⟩ := hm
    have h2 : α₀ s ^ e * a ∈ z₀ := hI₀ _ (by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
      exact hm0)
    have h3 : a ∈ z₀ := (hz₀.mem_or_mem h2).resolve_left fun h => hs (hz₀.mem_of_pow_mem e h)
    have h4 : w = algebraMap _ A' a * v ^ k := by rw [← ha, mul_assoc, ← mul_pow, hv, one_pow, mul_one]
    rw [h4]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h3)
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := A') (S := C') _ ⊥ hker
  refine ⟨Q.comap ((algebraMap C C').comp (Ideal.Quotient.mk I)), Ideal.IsPrime.comap _ (hK := hQ), fun b hb => ?_, fun b => ?_⟩
  · show algebraMap C C' (Ideal.Quotient.mk I b) ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (show b ∈ I from hb), map_zero]
    exact Q.zero_mem
  · show algebraMap C C' (φ b) ∈ Q ↔ b ∈ z₀
    rw [← hφ']
    constructor
    · intro h
      rw [← hcm, ← hQc]
      exact h
    · intro h
      have h' : algebraMap _ A' b ∈ Ideal.map (algebraMap _ A') z₀ := Ideal.mem_map_of_mem _ h
      rw [← hQc] at h'
      exact h'

end CohomologyAnnihilatorIdeal
end Classicality
end
end
section

noncomputable section
namespace Classicality

theorem extPt_holds : Classicality.T.ExtPt := by
  intro R _ U O _ _ _ α p Tt c D hT hF hL
  refine ⟨fun z hz hp hc => KillingLimitModules.part1 α p Tt c D hT hF hL z hz hp hc,
    fun _ hp hc a => KillingLimitModules.part2 α p Tt c D hT hF hL hp hc a, ?_⟩
  intro R₀ _ ρ α₀ z₀ hz₀ hρ hp hc hO
  obtain ⟨K, hK⟩ := KillingLimitModules.exists_monic_poly_kills_cohomology α p Tt c D hT hF hL
  refine CohomologyAnnihilatorIdeal.part3 α Tt _ hK R₀ ρ α₀ z₀ hz₀ hρ ?_ hO
  rw [map_mul, map_pow, map_natCast]
  intro h
  rcases hz₀.mem_or_mem h with h | h
  · exact hp (hz₀.mem_of_pow_mem _ h)
  · exact hc h

end Classicality

end
end
