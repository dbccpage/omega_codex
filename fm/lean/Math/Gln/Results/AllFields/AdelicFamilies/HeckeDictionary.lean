import Gln.Results.AllFields.ClassicalForms.SelbergBounds
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main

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
variable {𝔫 : Ideal (𝓞 F)} {χ : Ideal (𝓞 F) →* ℂ} {k : RealPlace F → ℤ} {μ : InfinitePlace F → ℂ} {f f' : Ideals F → Pt F → ℂ} {b : Pl F → ℂ} {φ φ' : G F 2 → ℂ}
  {η : (Ad F)ˣ →* ℂ} {π : Rep F 2}

theorem off_level (h : 𝔫 ≠ ⊥) : ∀ᶠ v : Pl F in cofinite, ¬v.asIdeal ∣ 𝔫 := by
  simpa only [eventually_cofinite, not_not] using Ideal.finite_factors h

theorem spherical {v : Pl F} {φ : G F n → ℂ} (h : HasLevel v 0 φ) : ∀ x ∈ KO v n, rt (finitePlaceEmbedding v x) φ = φ := fun x m => funext (h x m fun a c _ => by
  obtain ⟨y, rfl⟩ := m
  rw [pow_zero, Valued.toNormedField.norm_le_one_iff]
  have : ((GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype y).val - 1) a c = ((y.val - 1) a c).val := by
    by_cases e : a = c <;> simp [one_apply, e]
  rw [this]
  exact ((y.val - 1) a c).2)

theorem adelises_sub (a : Adelises 𝔫 k f φ) (a' : Adelises 𝔫 k f φ') : Adelises 𝔫 k 0 (φ - φ') :=
  ⟨fun v x m c g => congrArg₂ (· - ·) (a.1 v x m c g) (a'.1 v x m c g), fun 𝔞 t o g p => by
    rw [Pi.sub_apply, a.2 𝔞 t o g p, a'.2 𝔞 t o g p, sub_self]
    simp [lift, slash]⟩

theorem exists_down (g : Geometry F k) (C : Cosets F) : ∃ D : (G F 2 → ℂ) →ₗ[ℂ] Ideals F → Pt F → ℂ,
    ∀ 𝔫 f φ, (∀ 𝔞, ∀ p ∉ upper, f 𝔞 p = 0) → Adelises 𝔫 k f φ → D φ = f := by
  choose t ht using C.ideles
  choose! s hs using fun p m => (g.sections p m).1
  refine ⟨⟨⟨fun φ 𝔞 p => if p ∈ upper then φ (jArch (s p) * finiteAdelicInclusion (blockScalarDiagonal 1 (t 𝔞))) else 0, fun φ φ' => ?_⟩, fun c φ => ?_⟩, fun 𝔫 f φ z a => ?_⟩
  · ext 𝔞 p
    by_cases m : p ∈ upper <;> simp [m]
  · ext 𝔞 p
    by_cases m : p ∈ upper <;> simp [m]
  · ext 𝔞 p
    by_cases m : p ∈ upper
    · obtain ⟨o, l⟩ := (g.sections p m).2 _ (hs p m)
      have one : Positive (1 : GL (Fin 2) (InfiniteAdeleSpace F)) := fun w => by simp
      refine (ite_eq_left m).trans ((a.2 𝔞 _ (ht 𝔞) _ o).trans ?_)
      rw [← one_mul (s p), l _ 1 one, (g.action _).1]
    · exact (ite_eq_right m).trans (z 𝔞 p m).symm

theorem attached (S : Spectral F 2) (C : Cosets F) (ne : 𝔫 ≠ ⊥) (u : AuxiliaryRepCondition π) (m : φ ∈ π.V) (a : Adelises 𝔫 k f φ)
    (s : ∀ v : Pl F, ¬v.asIdeal ∣ 𝔫 → π.HasSatakeParameters v (two (b v) (χ v.asIdeal))) : Attached 𝔫 χ k f b π := by
  obtain ⟨η, -, h⟩ := S.member π u
  refine ⟨u.1, u.2, s, φ, ⟨m, a⟩, fun φ' ⟨m', a'⟩ => sub_eq_zero.1 ?_⟩
  obtain ⟨x, y, -⟩ := h _ (π.V.sub_mem m' m)
  exact C.zero 𝔫 k η _ ne x.inv x.finite.level y (adelises_sub a' a)

theorem eigenform (S : Spectral F 2) (V : Vectors F 2) (C : Cosets F) (o : St_operators) (u : AuxiliaryRepCondition π) (m : φ ∈ π.V) (z : φ ≠ 0) (c : Character 𝔫 χ η)
    (y : HasCharacter η φ) (h : IsForm 𝔫 χ k μ f) (a : Adelises 𝔫 k f φ) : ∃ b, IsEigenform 𝔫 χ k μ f b ∧ Attached 𝔫 χ k f b π := by
  obtain ⟨_, -, x⟩ := S.member π u
  obtain ⟨x, -⟩ := x φ m
  have O := ((o F).2 𝔫 χ k η f φ c x.inv x.finite.level y a fun 𝔞 => (h.maass 𝔞).zero).1
  choose! s hs using fun (v : Pl F) (d : ¬v.asIdeal ∣ 𝔫) => ((V.satake π u).2 v).2 φ m z (spherical (multiplicity_eq_zero_of_not_dvd d ▸ a.1 v))
  have e (v d) := (O v 0 d).2 _ z (hs v d).1
  refine ⟨fun v => (s v).sum, ⟨h, ?_, fun v d => (O v _ d).1.2 (e v d ▸ (hs v d).1)⟩, attached S C c.2.1 u m a fun v d => e v d ▸ (hs v d).2⟩
  rintro rfl
  exact z (C.zero 𝔫 k η φ c.2.1 x.inv x.finite.level y a)

theorem eigen_space (B : Basic F n) (μ : InfinitePlace F → ℂ) : ∃ P : Submodule ℂ (G F n → ℂ), ∀ φ, φ ∈ P ↔ IsSmooth φ ∧ Eigen μ φ := by
  obtain ⟨P, hP, -, -, lin⟩ := B.linear
  choose T hT using fun w => ((B.named _ lin).1 w).2.1
  choose T' hT' using fun w => ((B.named _ lin).2 w).2.1
  refine ⟨((⨅ w, (T w).eigenspace (μ w.1)) ⊓ ⨅ w, (T' w).eigenspace (μ w.1)).map P.subtype, fun φ => ⟨?_, fun ⟨s, e⟩ => ⟨⟨φ, (hP φ).2 s⟩, ?_, rfl⟩⟩⟩
  · rintro ⟨ψ, m, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at m
    exact ⟨(hP _).1 ψ.2, fun w => (hT w ψ).symm.trans (congrArg Subtype.val (m.1 w)), fun w => (hT' w ψ).symm.trans (congrArg Subtype.val (m.2 w))⟩
  · simp only [SetLike.mem_coe, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    exact ⟨fun w => Subtype.ext ((hT w _).trans (e.1 w)), fun w => Subtype.ext ((hT' w _).trans (e.2 w))⟩

def weightSpace (k : RealPlace F → ℤ) : Submodule ℂ (G F 2 → ℂ) where
  carrier := {φ | Weighted k φ}
  add_mem' a c := ⟨fun w θ => (congrArg₂ (· + ·) (a.1 w θ) (c.1 w θ)).trans (smul_add ..).symm, fun w κ m g => congrArg₂ (· + ·) (a.2.1 w κ m g) (c.2.1 w κ m g),
    fun z p => congrArg₂ (· + ·) (a.2.2 z p) (c.2.2 z p)⟩
  zero_mem' := ⟨fun _ _ => (smul_zero _).symm, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' c _ a := ⟨fun w θ => (congrArg (c • ·) (a.1 w θ)).trans (smul_comm ..), fun w κ m g => congrArg (c • ·) (a.2.1 w κ m g), fun z p => congrArg (c • ·) (a.2.2 z p)⟩

theorem space (B : Basic F 2) (L : Slices F 2) (𝔫 : Ideal (𝓞 F)) (η k μ) : ∃ A : Submodule ℂ (G F 2 → ℂ),
    ↑A = {φ : G F 2 → ℂ | Aut φ ∧ HasCharacter η φ ∧ (∀ v, HasLevel v (multiplicity v.asIdeal 𝔫) φ) ∧ Weighted k φ ∧ Eigen μ φ} := by
  obtain ⟨A, hA⟩ := L.aut
  obtain ⟨P, hP⟩ := eigen_space B μ
  have sm {φ : G F 2 → ℂ} (a : Aut φ) := ((B.smooth φ).1.1 a.finite).1
  refine ⟨⟨⟨⟨{φ : G F 2 → ℂ | Aut φ ∧ HasCharacter η φ ∧ (∀ v, HasLevel v (multiplicity v.asIdeal 𝔫) φ) ∧ Weighted k φ ∧ Eigen μ φ},
    fun ⟨a, c, l, w, e⟩ ⟨a', c', l', w', e'⟩ => ⟨(hA _).1 (A.add_mem ((hA _).2 a) ((hA _).2 a')), fun z g => ?_,
    fun v x m o g => congrArg₂ (· + ·) (l v x m o g) (l' v x m o g), (weightSpace k).add_mem w w', ((hP _).1 (P.add_mem ((hP _).2 ⟨sm a, e⟩) ((hP _).2 ⟨sm a', e'⟩))).2⟩⟩,
    (hA _).1 A.zero_mem, fun _ _ => (mul_zero _).symm, fun _ _ _ _ _ => rfl, (weightSpace k).zero_mem, ((hP _).1 P.zero_mem).2⟩,
    fun x _ ⟨a, c, l, w, e⟩ => ⟨(hA _).1 (A.smul_mem x ((hA _).2 a)), fun z g => ?_, fun v y m o g => congrArg (x • ·) (l v y m o g),
      (weightSpace k).smul_mem x w, ((hP _).1 (P.smul_mem x ((hP _).2 ⟨sm a, e⟩))).2⟩⟩, rfl⟩
  · exact (congrArg₂ (· + ·) (c z g) (c' z g)).trans (mul_add ..).symm
  · exact (congrArg (x * ·) (c z g)).trans (mul_left_comm ..)

theorem finite_part (B : Basic F n) (v : Pl F) (x : GL (Fin n) (v.adicCompletion F)) : ∃ y, finitePlaceEmbedding v x = finiteAdelicInclusion y := by
  obtain ⟨y, e⟩ := B.parts.1 (finitePlaceEmbedding v x)
  exact ⟨y, by rw [e, B.parts.2.2.2.1, map_one, one_mul]⟩

theorem represent (S : Spectral F 2) (V : Vectors F 2) (g : Geometry F k) (C : Cosets F) (a : AdelisationStatement) (t : St_operators) (h : IsEigenform 𝔫 χ k μ f b) :
    ∃ π φ η, Attached 𝔫 χ k f b π ∧ (∀ π', Attached 𝔫 χ k f b π' → π' = π) ∧ φ ∈ π.V ∧ φ ≠ 0 ∧ Aut φ ∧ Character 𝔫 χ η ∧ HasCharacter η φ ∧
      Adelises 𝔫 k f φ ∧ Weighted k φ ∧ Eigen μ φ := by
  obtain ⟨D, hD⟩ := exists_down g C
  obtain ⟨η, ch, ad⟩ := a F 𝔫 χ k μ f h.toIsForm h.ne
  obtain ⟨φ, x, y, l, e⟩ := ad f h.toIsForm
  have z : φ ≠ 0 := by
    rintro rfl
    exact h.ne ((hD 𝔫 f _ (fun 𝔞 => (h.maass 𝔞).zero) l).symm.trans (map_zero D))
  have st (v : Pl F) (j) := (((t F).2 𝔫 χ k η f φ ch x.inv x.finite.level y l fun 𝔞 => (h.maass 𝔞).zero).1 v (b v) j).1.1 (h.eigen v j)
  obtain ⟨π, -, un, sa, sm, -⟩ := V.vector φ _ (S.bounded φ η x ch.1 y z) ((off_level ch.2.1).mono st)
  obtain ⟨c, u, -⟩ := (un π).2 rfl
  exact ⟨π, φ, η, attached S C ch.2.1 ⟨c, u⟩ (sm.1 x.finite) l fun v j => sa v _ (st v j), fun π' r => (un π').1 ⟨r.1, r.2.1, (off_level ch.2.1).mono r.2.2.1⟩,
    sm.1 x.finite, z, x, ch, y, l, C.weighted 𝔫 k η f φ ch.2.1 x.inv x.finite.level y l, e⟩
end Join

open Join in
theorem s_hecke (b : St_basic) (s : St_slices) (p : St_spectral) (d : St_dimension) (v : St_vectors) (o : St_bounds) (g : St_geometry) (c : St_cosets)
    (a : AdelisationStatement) (t : St_operators) : St_hecke := fun F _ _ => by
  have B := b F 2 two_pos
  have S := p F 2 two_pos
  have V := v F 2 two_pos
  have C := c F
  refine ⟨C.ideles, fun 𝔫 χ k μ z => ?_, fun 𝔫 χ k μ f b h => ?_, fun π 𝔫 k f c u ne z φ m y h => ?_⟩ <;> obtain ⟨D, hD⟩ := exists_down (g F k) C
  · by_cases e : ∃ f₀, IsForm 𝔫 χ k μ f₀ ∧ f₀ ≠ 0
    swap
    · push Not at e
      exact ⟨⊥, inferInstance, fun f => ⟨fun m => (Submodule.mem_bot ℂ).1 m ▸ z, e f⟩, .symm (Submodule.span_eq_bot.2 fun f ⟨_, h⟩ => e f h.toIsForm)⟩
    obtain ⟨f₀, h₀, n₀⟩ := e
    obtain ⟨η, ch, ad⟩ := a F 𝔫 χ k μ f₀ h₀ n₀
    obtain ⟨A, hA⟩ := space B (s F 2 two_pos) 𝔫 η k μ
    have fin := d F 𝔫 η k μ ch.2.1 ch.1
    rw [← hA, Submodule.span_eq] at fin
    have down : ∀ φ ∈ A, IsForm 𝔫 χ k μ (D φ) ∧ Adelises 𝔫 k (D φ) φ := fun φ m => by
      obtain ⟨x, y, l, w, e⟩ := hA.le m
      obtain ⟨f, h, ad⟩ := C.descend 𝔫 χ k μ η φ ch x y l w e
      exact (hD 𝔫 f φ (fun 𝔞 => (h.maass 𝔞).zero) ad).symm ▸ ⟨h, ad⟩
    have mem (f) : f ∈ A.map D ↔ IsForm 𝔫 χ k μ f := ⟨fun ⟨φ, m, e⟩ => e ▸ (down φ m).1, fun h => by
      obtain ⟨φ, x, y, l, e⟩ := ad f h
      exact ⟨φ, hA.ge ⟨x, y, l.1, C.weighted 𝔫 k η f φ ch.2.1 x.inv x.finite.level y l, e⟩, hD 𝔫 f φ (fun 𝔞 => (h.maass 𝔞).zero) l⟩⟩
    refine ⟨A.map D, inferInstance, mem, le_antisymm ?_ (Submodule.span_le.2 fun f ⟨_, h⟩ => (mem f).2 h.toIsForm)⟩
    rintro _ ⟨φ, m, rfl⟩
    obtain ⟨x, y, l, w, e⟩ := hA.le m
    obtain ⟨r, π, ψ, sum, q⟩ := S.pieces φ η x ch.1 y
    rw [sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
    obtain ⟨u, m, z, y, sh, fx⟩ := q i
    obtain ⟨_, -, au⟩ := S.member _ u
    obtain ⟨h, ad⟩ := down (ψ i) (hA.ge ⟨(au _ m).1, y, fun v x j o => by
      obtain ⟨t, e⟩ := finite_part B v x
      have := l v x j o
      rw [e] at this ⊢
      exact congrFun (fx t (funext this)), weighted B sh w, eigen B sh e⟩)
    exact (eigenform S V C t u m z ch y h ad).imp fun _ => And.left
  · obtain ⟨π, _, _, x, un, -⟩ := represent S V (g F k) C a t h
    obtain ⟨a, ε, rec, L⟩ := models.2.1.2.2.1
    exact ⟨⟨π, x, un⟩, fun v j => (((models.2.2.2.2 a ε rec L).2 F).1 2 π x.1 x.2.1).2.2 v _ (x.2.2.1 v j)⟩
  · obtain ⟨η, un, au⟩ := S.member π ⟨c, u⟩
    obtain ⟨x, e, -⟩ := au φ m
    obtain ⟨χ, ch⟩ := C.character 𝔫 η φ ne un e y h.1
    obtain ⟨μ, E⟩ := (o F 2 two_pos π ⟨c, u⟩).1
    obtain ⟨f', h', ad⟩ := C.descend 𝔫 χ k μ η φ ch x e h.1 (C.weighted 𝔫 k η f φ ne x.inv x.finite.level e h) (E φ m)
    obtain rfl : f = f' := (hD 𝔫 f φ z h).symm.trans (hD 𝔫 f' φ (fun 𝔞 => (h'.maass 𝔞).zero) ad)
    exact ⟨χ, μ, eigenform S V C t ⟨c, u⟩ m y ch e h' h⟩

end MainClauses.ArithmeticGeometry.Congruence
