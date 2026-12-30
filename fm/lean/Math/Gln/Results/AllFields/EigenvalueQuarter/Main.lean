import Gln.Results.AllFields.AdelicFamilies.HeckeDictionary
import Gln.Results.Clauses.AutomorphicForms.MaassForms.EigenvaluesAndCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter Matrix Complex
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk q finitePlaceEmbedding Sat KO Unif InfAt)
open AutomorphicRepresentation (Rep InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂ (GaloisRep HasPolynomial HasLevel FiniteLevel monic)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)
open GeneralLinearForms.MainStatements₂.Classical2 (two)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

namespace Join
variable {𝔫 : Ideal (𝓞 F)} {χ : Ideal (𝓞 F) →* ℂ} {k : RealPlace F → ℤ} {μ : InfinitePlace F → ℂ} {f : Ideals F → Pt F → ℂ} {b : Pl F → ℂ} {π : Rep F 2}

theorem minus_one {φ : G F 2 → ℂ} {w m} (h : HasWeight φ w m) : rt (realPlaceEmbedding₂ w (-1)) φ = (-1 : ℂ) ^ m • φ := by
  have e : rot Real.pi = -1 := Units.ext (by
    show !![Real.cos Real.pi, Real.sin Real.pi; -Real.sin Real.pi, Real.cos Real.pi] = -1
    ext i j
    fin_cases i <;> fin_cases j <;> simp)
  rw [← e, h, mul_assoc, exp_int_mul, exp_pi_mul_I]

theorem belongs_iff (V : Vectors F 2) (A : Galois F 2) (ne : 𝔫 ≠ ⊥) (x : Attached 𝔫 χ k f b π) (r : GaloisRep F ℂ 2) :
    Belongs π r ↔ ∀ᶠ v in cofinite, HasPolynomial r v (monic (two (b v) (χ v.asIdeal))) :=
  (A.almost π r ⟨x.1, x.2.1⟩).trans (eventually_congr ((off_level ne).mono fun v j =>
    ⟨fun ⟨_, s, p⟩ => ((V.satake π ⟨x.1, x.2.1⟩).2 v).1 _ _ s (x.2.2.1 v j) ▸ p, fun p => ⟨_, x.2.2.1 v j, p⟩⟩))

theorem eigenvalue_mem {E ι : Type} [AddCommGroup E] [Module ℂ E] (T : Module.End ℂ E) (s : Finset ι) (x : ι → E) (a : ι → ℂ) (h : ∀ i ∈ s, T (x i) = a i • x i) {c : ℂ}
    (e : T (∑ i ∈ s, x i) = c • ∑ i ∈ s, x i) (ne : ∑ i ∈ s, x i ≠ 0) : ∃ i ∈ s, c = a i := by
  by_contra n
  push Not at n
  refine ne (Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep c) _ (Module.End.mem_eigenspace_iff.2 e) (Submodule.sum_mem _ fun i m => ?_))
  exact Submodule.mem_iSup_of_mem (a i) (Submodule.mem_iSup_of_mem (n i m).symm (Module.End.mem_eigenspace_iff.2 (h i m)))

theorem weight_stable (B : Basic F 2) {φ : G F 2 → ℂ} (h : Weighted k φ) (y) : Weighted k (rt (finiteAdelicInclusion y) φ) := by
  have c (x) (g : G F 2) : g * jArch x * finiteAdelicInclusion y = g * finiteAdelicInclusion y * jArch x := by rw [mul_assoc, (B.parts.2.1 x y).2.eq, mul_assoc]
  obtain ⟨r, s⟩ := B.named _ B.place
  refine ⟨fun w θ => funext fun g => ?_, fun w κ m g => ?_, fun z p => funext fun g => (congrArg φ (c _ g)).trans (congrFun (h.2.2 z p) _)⟩
  · refine .trans (congrArg φ ?_) (congrFun (h.1 w θ) (g * finiteAdelicInclusion y))
    rw [(r w).1, c]
  · refine .trans (congrArg φ ?_) (h.2.1 w κ m (g * finiteAdelicInclusion y))
    rw [(s w).1, c]
end Join

open Join in
theorem s_quarter (b : St_basic) (p : St_spectral) (v : St_vectors) (o : St_bounds) (e : St_weights) (y : St_types) (l : St_galois) (s : St_signs) (d : St_dihedral)
    (g : St_geometry) (c : St_cosets) (a : AdelisationStatement) (t : St_operators) (H : St_hecke) : St_quarter := fun F _ _ => by
  have B := b F 2 two_pos
  have S := p F 2 two_pos
  have V := v F 2 two_pos
  have A := l F 2 two_pos
  have C := c F
  have main {𝔫 χ k μ f b} (h : IsEigenform (F := F) 𝔫 χ k μ f b) : ∃ π, Attached 𝔫 χ k f b π ∧ (Flat π ↔ μ = quarter) ∧ ∀ r, Belongs π r → IsArtinOf 𝔫 χ k f b r := by
    obtain ⟨π, φ, η, x, un, m, z, au, ch, ce, ad, W, E⟩ := represent S V (g F k) C a t h
    have u : AuxiliaryRepCondition π := ⟨x.1, x.2.1⟩
    refine ⟨π, x, (e F π u φ m z k μ W E).1, fun r j => ?_⟩
    obtain ⟨fin, irr, -, cj, un', -⟩ := A.every π r u j
    refine ⟨fin, irr, fun v i => (un' v).2 _ (x.2.2.1 v i), fun r' => (belongs_iff V A ch.2.1 x r').symm.trans (cj r'), fun π' x' => un π' x' ▸ j,
      fun w c i => smul_left_injective ℂ z ((s F π r w c u j i φ m).1.symm.trans (minus_one (W.1 w))), fun w c i k0 => ?_⟩
    obtain ⟨ε, p, q⟩ := (s F π r w c u j i φ m).2 z (k0 ▸ W.1 w)
    exact ⟨ε, p, fun τ => ((t F).2 𝔫 χ k η f φ ch au.inv au.finite.level ce ad fun 𝔞 => (h.maass 𝔞).zero).2 w ε τ k0 q⟩
  have back (r : GaloisRep F ℂ 2) (k) (i : FiniteCoverTheory.Statement.IsIrreducible r) (j : ∀ w c, IsConjugation w c → (r c).val.det = (-1) ^ k w) :
      ∃ 𝔫 χ f b, IsEigenform 𝔫 χ k quarter f b ∧ IsArtinOf 𝔫 χ k f b r ∧ ∀ v : Pl F, ¬v.asIdeal ∣ 𝔫 ↔ ∃ P, HasPolynomial r v P := by
    obtain ⟨π, u, x⟩ := A.back r i
    obtain ⟨-, -, fl, -, un, -⟩ := A.every π r u x
    obtain ⟨ψ, m, z, W⟩ := y F π u fl k fun w ψ m => by
      obtain ⟨c, i⟩ := (d F).2.1 w
      exact j w c i ▸ (s F π r w c u x i ψ m).1
    obtain ⟨𝔫, ne, φ, ⟨m, W⟩, z, lev⟩ := V.new π u (π.V ⊓ weightSpace k) inf_le_left ((Submodule.ne_bot_iff _).2 ⟨ψ, ⟨m, W⟩, z⟩)
      fun ψ m y => ⟨(π.irr.2.1 ψ m.1).2.2 y, weight_stable B m.2 y⟩
    obtain ⟨η, ue, au⟩ := S.member π u
    obtain ⟨au, ce, -⟩ := au φ m
    obtain ⟨χ, ch⟩ := C.character 𝔫 η φ ne ue ce z fun v => (lev v).1
    obtain ⟨μ, E⟩ := (o F 2 two_pos π u).1
    obtain rfl := (e F π u φ m z k μ W (E φ m)).1.1 fl
    obtain ⟨f, h, ad⟩ := C.descend 𝔫 χ k _ η φ ch au ce (fun v => (lev v).1) W (E φ m)
    obtain ⟨b, h, at'⟩ := eigenform S V C t u m z ch ce h ad
    obtain ⟨π', x', -, q⟩ := main h
    obtain rfl := ((H F).representation 𝔫 χ k _ f b h).1.unique at' x'
    exact ⟨𝔫, χ, f, b, h, q r x, fun v => (lev v).2.trans (un v).1⟩
  refine ⟨fun 𝔫 χ k f b h => ?_, fun 𝔫 χ k f h ne => ?_, back, fun 𝔫 χ k μ f b r h j => ?_, fun k => ?_, fun w => ⟨(d F).2.1 w, ?_⟩⟩
  · obtain ⟨π, x, fl, q⟩ := main h
    exact (A.forth π ⟨x.1, x.2.1⟩ (fl.2 rfl)).imp q
  · obtain ⟨η, ch, -⟩ := a F 𝔫 χ k _ f h ne
    obtain ⟨P, hP⟩ := (Join.eigen_space B quarter)
    obtain ⟨D, hD⟩ := exists_down (g F k) C
    obtain ⟨π₀, u₀, -⟩ := A.back _ ((d F).1 k).choose_spec.1
    obtain ⟨_, -, z₀⟩ := S.member π₀ u₀
    obtain ⟨f₀, h₀, a₀⟩ := C.descend 𝔫 χ k quarter η 0 ch (z₀ 0 π₀.V.zero_mem).1 (fun _ _ => (mul_zero _).symm) (fun _ _ _ _ _ => rfl) (weightSpace k).zero_mem ((hP 0).1 P.zero_mem).2
    obtain rfl : 0 = f₀ := (map_zero D).symm.trans (hD 𝔫 f₀ 0 (fun 𝔞 => (h₀.maass 𝔞).zero) a₀)
    obtain ⟨U, -, mem, sp⟩ := (H F).span 𝔫 χ k quarter h₀
    obtain ⟨N, x, u, rfl⟩ := Submodule.mem_span_set'.1 (sp ▸ (mem f).2 h)
    choose β hβ using fun i => (u i).2
    choose π at' fl _ using fun i => main (hβ i)
    choose r j using fun i => A.forth (π i) ⟨(at' i).1, (at' i).2.1⟩ ((fl i).2 rfl)
    choose M pos rt' using fun i => (A.every _ _ ⟨(at' i).1, (at' i).2.1⟩ (j i)).2.2.2.2.2
    have pos' := Finset.prod_pos (s := Finset.univ) fun i _ => pos i
    refine ⟨∏ i, M i, pos', fun v c off q => ?_⟩
    obtain ⟨i, -, rfl⟩ := eigenvalue_mem (((t F).1 χ v).mk' _) Finset.univ (fun i => x i • (u i).1) (β · v)
      (fun i _ => (map_smul _ _ _).trans ((congrArg (x i • ·) ((hβ i).eigen v off)).trans (smul_comm ..))) q ne
    rw [← (MaassFormsAdelic.two_sum (β i v) (χ v.asIdeal)).1]
    refine multiset_sum_mem _ fun z m => MaassFormsAdelic.mem_cyclotomic pos' ?_
    obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem M (Finset.mem_univ i)
    rw [hw, pow_mul, rt' i v _ ((at' i).2.2.1 v off) z m, one_pow]
  · obtain ⟨π, x, fl, -⟩ := main h
    exact fl.1 (A.every π r ⟨x.1, x.2.1⟩ ((belongs_iff V A h.level.1 x r).2 j)).2.2.1
  · obtain ⟨r, i, j⟩ := (d F).1 k
    obtain ⟨𝔫, χ, f, b, h, -⟩ := back r k i j
    exact ⟨𝔫, χ, f, b, h⟩
  · obtain ⟨τ, ne, -, h⟩ := (d F).2.2 {w' | w' ≠ w} ⊤ top_ne_bot
    exact ⟨Units.mk0 (τ : F) (RingOfIntegers.coe_ne_zero_iff.2 ne), h⟩

end MainClauses.ArithmeticGeometry.Congruence
