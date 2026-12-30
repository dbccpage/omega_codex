import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ComparisonSteps
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology RamanujanSelberg

namespace MainClauses.ArithmeticGeometry.Param
open GeneralLinearForms.MainStatements₂ (CuspidalRep Isobaric Satake Foundations FiniteLevel IsEigen)

theorem gl_map_eq_one {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (f : A →+* B) {y : GL (Fin n) A} (h : ∀ a b, f ((y.val - 1) a b) = 0) :
    GeneralLinearGroup.map f y = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  have := h a b
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
  refine this.trans ?_
  by_cases e : a = b <;> simp [Matrix.one_apply, e]

variable {K : Type} [Field K] [NumberField K]

theorem finiteLevel {n : ℕ} (σ : AutomorphicRepresentationsGL.Cusp K (Fin n)) {e : G K n ≃ₜ* GK K n} (he : IsAdelicModelComparison e) {ψ} (m : ψ ∈ σ.fin) : FiniteLevel fun g => ψ (e g) := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat σ
  obtain ⟨U, op, fix⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, m.1⟩) m
  have c : Continuous fun y => (e y).2 := continuous_snd.comp e.continuous_toFun
  have nb : ∀ᶠ y in 𝓝 1, (e y).2 ∈ U := (op.preimage c).mem_nhds (by
    show (e 1).2 ∈ U
    rw [map_one]
    exact U.one_mem)
  refine nb.mono fun y hy h g => ?_
  have z (w) (a b) : evI w ((y.val - 1) a b) = 0 := congrFun (h a b) w
  have one : e y = (1, (e y).2) := Prod.ext (Prod.ext
    (funext fun w => ((he y).1 w).trans (gl_map_eq_one _ fun a b => by rw [RingHom.comp_apply, z, map_zero]))
    (funext fun w => ((he y).2.1 w).trans (gl_map_eq_one _ fun a b => by rw [RingHom.comp_apply, z, map_zero]))) rfl
  show ψ (e (g * y)) = ψ (e g)
  rw [map_mul, one]
  exact fix _ hy _

theorem exists_finiteLevel (f : Form K) : ∃ ψ : G K f.n → ℂ, IsCuspForm ψ ∧ FiniteLevel ψ ∧ (∀ v a, Sat v f.φ a → Sat v ψ a) ∧ ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → RamanujanSelberg.HasInfinitesimalCharacter τ ψ l := by
  obtain ⟨σ, u, link⟩ := down K f
  obtain ⟨e, he⟩ := exists_adelicModelComparison K f.n
  obtain ⟨ψ, m, ne, fix⟩ := upV K f.n σ
  have hF := (isoB K f.n e he).2.1
  refine ⟨fun g => ψ (e g), isoD isoB sanDom K f.n e ψ he (bdd K f.n σ f.pos u ψ m ne), finiteLevel σ he m, fun v a h => ?_, fun τ l h => ?_⟩
  · obtain ⟨sph, eq⟩ := (linkedFormLocalComparison_holds hkL satakeLocalComponentProperties_holds K _ f.φ σ v link).1 a h
    obtain ⟨-, -, iff, sat⟩ := satakeLocalComponentProperties_holds K f.n σ v
    obtain ⟨α, hα⟩ := iff.1 sph
    rw [← eq, sat α hα]
    refine ⟨by simp, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · show ψ (e (g * _)) = ψ (e g)
      rw [map_mul, hF]
      exact congrFun (fix v sph x ((hkL K f.n v).1 ▸ hx)) (e g)
    · refine Eq.trans ?_ (upH hkL satakeLocalComponentProperties_holds K f.n σ v α hα ψ m (fix v sph) ϖ hϖ i hi (e g))
      simp only [hecke, map_mul, hF]
  · obtain rfl := link.2 τ l h
    exact (infE isoB K f.n e ψ τ _ he).2 (fin_inf K f.n σ ψ m τ)

variable (O : Foundations K)
include O

theorem exists_cusp (f : Form K) (h : IsEigen f.φ) :
    ∃ π : CuspidalRep K, π.n = f.n ∧ (∀ v a, Sat v f.φ a → π.conductor v = 0 ∧ π.roots v = a) ∧ ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → π.exponents τ = l := by
  obtain ⟨ψ, c, l, s, i⟩ := exists_finiteLevel f
  obtain ⟨self, -, gen⟩ := O.eigenforms ⟨f.n, f.pos, ψ, c⟩
  have eig : IsEigen ψ := h.mono fun v ⟨a, ha⟩ => ⟨a, s v a ha⟩
  have I := O.invariants ⟨f.n, f.pos, _, ⟨_, self⟩, gen eig⟩
  exact ⟨_, rfl, fun v a ha => (I.satake v a).1 ⟨ψ, ⟨self, eig, l⟩, s v a ha⟩, fun τ x hx => ((I.infinite τ x).1 ⟨ψ, ⟨self, eig, l⟩, i τ x hx⟩).symm⟩

theorem exists_form (π : CuspidalRep K) : ∃ f : Form K, ∀ᶠ v in cofinite, Sat v f.φ (π.roots v) ∧ π.conductor v = 0 := by
  obtain ⟨φ, mem, -⟩ := (O.invariants π).newform
  refine ⟨⟨π.n, π.pos, φ, ((π.generates φ mem.1).ge mem.1).1⟩, mem.2.1.mono fun v ⟨a, ha⟩ => ?_⟩
  obtain ⟨z, e⟩ := ((O.invariants π).satake v a).1 ⟨φ, mem, ha⟩
  exact ⟨e ▸ ha, z⟩

omit O

theorem bind_family {ι α β : Type} [Fintype ι] (π : ι → α) (r : α → Multiset β) : (Finset.univ.val.map π).bind r = ∑ i, r (π i) := by
  rw [Multiset.bind_map]
  rfl

theorem s_forms : St_forms := fun _ K _ _ O => by
  refine ⟨fun Y u h => ?_, fun P => ?_⟩
  · choose π n s l using fun i => exists_cusp O.foundations (Y.f i) (h.mono fun v ⟨_, b, hb, _⟩ => ⟨b i, hb i⟩)
    refine ⟨Finset.univ.val.map π, by simp, ?_, fun v a ⟨b, hb, e⟩ => ⟨?_, ?_⟩, fun τ a ⟨b, hb, e⟩ => ?_⟩
    · rw [Isobaric.rank, Multiset.map_map]
      exact Finset.sum_congr rfl fun i _ => n i
    · rw [Isobaric.conductor, Multiset.map_map]
      exact Finset.sum_eq_zero fun i _ => (s i v _ (hb i)).1
    · rw [Isobaric.roots, bind_family, e]
      exact Finset.sum_congr rfl fun i _ => by simp [u i, (s i v _ (hb i)).2]
    · rw [Isobaric.exponents, bind_family, e]
      exact Finset.sum_congr rfl fun i _ => by simp [u i, l i τ _ (hb i)]
  · choose f hf using exists_form O.foundations
    obtain ⟨r, π, rfl⟩ : ∃ (r : ℕ) (π : Fin r → CuspidalRep K), P = Finset.univ.val.map π :=
      ⟨_, P.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
    refine ⟨⟨r, fun i => f (π i), 0⟩, fun _ => rfl, ?_⟩
    filter_upwards [eventually_all.2 fun i => hf (π i)] with v h
    refine ⟨⟨fun i => (π i).roots v, fun i => (h i).1, ?_⟩, ?_, rfl⟩
    · rw [Isobaric.roots, bind_family]
      exact Finset.sum_congr rfl fun i _ => by simp
    · rw [Isobaric.conductor, Multiset.map_map]
      exact Finset.sum_eq_zero fun i _ => (h i).2

end MainClauses.ArithmeticGeometry.Param
