import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj

namespace IsogenyOfPairs
section
variable {K : Type} [Field K]

theorem isMonHom_one (A B : AbelianVariety K) : IsMonHom (1 : A.X ⟶ B.X) :=
  inferInstanceAs (IsMonHom (CartesianMonoidalCategory.toUnit A.X ≫ η[B.X]))

theorem isMonHom_mul {A B : AbelianVariety K} (x y : A.X ⟶ B.X) [IsMonHom x] [IsMonHom y] : IsMonHom (x * y) :=
  haveI := isCommMonObj_of_isProper_of_geometricallyIntegral B.X
  inferInstanceAs (IsMonHom (CartesianMonoidalCategory.lift x y ≫ μ[B.X]))

theorem isMonHom_pow {A B : AbelianVariety K} (x : A.X ⟶ B.X) [IsMonHom x] (m : ℕ) : IsMonHom (x ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isMonHom_one A B
  | succ m ih => rw [pow_succ]; exact isMonHom_mul _ _

theorem comp_id_pow {A B : AbelianVariety K} (x : A.X ⟶ B.X) (m : ℕ) : x ≫ 𝟙 B.X ^ m = x ^ m := by
  rw [MonObj.comp_pow, Category.comp_id]

theorem id_pow_comp {A B : AbelianVariety K} (x : A.X ⟶ B.X) [IsMonHom x] (m : ℕ) : (𝟙 A.X ^ m) ≫ x = x ^ m := by
  rw [MonObj.pow_comp, Category.id_comp]

def TorsionFree (A : AbelianVariety K) : Prop :=
  ∀ (x y : A.X ⟶ A.X) (m : ℕ), IsMonHom x → IsMonHom y → 0 < m → x ^ m = y ^ m → x = y

def centrePow {A : AbelianVariety K} (e : A.Centre) (m : ℕ) : A.Centre :=
  ⟨e.1 ^ m, haveI := e.2.1; isMonHom_pow _ _, fun f hf => by rw [MonObj.pow_comp, MonObj.comp_pow, e.2.2 f hf]⟩

def centreId (A : AbelianVariety K) : A.Centre := ⟨𝟙 A.X, inferInstance, fun f _ => by simp⟩

theorem φ_pow {k : Type} [Field k] (P : Pair K k) (m : ℕ) (e c : P.A.Centre) (h : c.1 = e.1 ^ m) : P.φ c = m * P.φ e := by
  induction m generalizing c with
  | zero =>
    have := P.map_add c c c (by rw [h, pow_zero, _root_.mul_one])
    simpa using this
  | succ m ih =>
    rw [P.map_add (centrePow e m) e c (by rw [h, pow_succ]; rfl), ih _ rfl]
    push_cast
    ring

def pull {A B : AbelianVariety K} (hA : TorsionFree A) (f : A.X ⟶ B.X) (g : B.X ⟶ A.X) [IsMonHom f] [IsMonHom g] {m : ℕ} (hm : 0 < m)
    (hfg : f ≫ g = 𝟙 A.X ^ m) (e : B.Centre) : A.Centre :=
  haveI := e.2.1
  ⟨f ≫ e.1 ≫ g, inferInstance, fun a _ => hA _ _ m inferInstance inferInstance hm <| by
    have h := e.2.2 (g ≫ a ≫ f) inferInstance
    rw [← comp_id_pow, ← id_pow_comp (a ≫ f ≫ e.1 ≫ g), ← hfg]
    simp only [Category.assoc] at h ⊢
    rw [reassoc_of% h]⟩
end

variable {K : Type} [Field K]

theorem torsionFree {A : AbelianVariety K} (Λ : HomologyLattice A) : TorsionFree A := by
  have hp (x : A.X ⟶ A.X) (hx : IsMonHom x) (m : ℕ) : Λ.r (x ^ m) = m • Λ.r x := by
    induction m with
    | zero =>
      have := Λ.add 1 1 (isMonHom_one A A) (isMonHom_one A A)
      rw [_root_.mul_one] at this
      simpa using this
    | succ m ih => rw [pow_succ, Λ.add _ _ (isMonHom_pow x m) hx, ih, succ_nsmul]
  intro x y m hx hy hm h
  refine Λ.inj x y hx hy ?_
  have := congrArg Λ.r h
  rw [hp x hx, hp y hy] at this
  ext i j
  exact nsmul_right_injective hm.ne' (congrFun (congrFun this i) j)

end IsogenyOfPairs
open IsogenyOfPairs

theorem transport_pair (h₁ : ClassicalFacts) (h₂ : St_lattice) : St_transport_pair := by
  intro K _ _ P B f hB hf hfin hsurj
  obtain ⟨g, m, hg, hm, hfg, hgf⟩ := (h₁ K).inverse P.A B f hf hfin hsurj
  have hA : TorsionFree P.A := torsionFree (h₂ K P.A).some
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  refine ⟨⟨B, hB, fun e => P.φ (pull hA f g hm hfg e) / m, fun e he => ?_, fun a b c h => ?_, fun a b c h => ?_⟩, rfl, f, hf, hfin, hsurj, fun e e' h => ?_⟩
  · rw [φ_pow P m (centreId _) _ (by simp only [pull, centreId, he, Category.id_comp, hfg]), P.map_one _ rfl, _root_.mul_one, div_self hm']
  · rw [P.map_add (pull hA f g hm hfg a) (pull hA f g hm hfg b) _ (by simp only [pull, h, MonObj.mul_comp, MonObj.comp_mul]), add_div]
  · have := b.2.1
    have e₁ := P.map_mul (pull hA f g hm hfg a) (pull hA f g hm hfg b) (centrePow (pull hA f g hm hfg c) m) (by
      simp only [pull, centrePow, h, Category.assoc]
      rw [reassoc_of% hgf, id_pow_comp, MonObj.comp_pow, MonObj.comp_pow])
    rw [φ_pow P m (pull hA f g hm hfg c) _ rfl] at e₁
    field_simp
    linear_combination e₁
  · change P.φ e = P.φ (pull hA f g hm hfg e') / m
    have h' : (pull hA f g hm hfg e').1 = e.1 ^ m := by
      change f ≫ e'.1 ≫ g = _
      rw [← Category.assoc, ← h, Category.assoc, hfg, comp_id_pow]
    rw [φ_pow P m e _ h', mul_div_cancel_left₀ _ hm']

theorem equivalence (h₁ : ClassicalFacts) (h₂ : St_lattice) : St_equivalence := by
  intro K _ _
  refine ⟨fun P => ⟨𝟙 _, inferInstance, ?_, ?_, fun e e' h => ?_⟩, ?_, ?_⟩
  · rw [Over.id_left]; infer_instance
  · rw [Over.id_left]; infer_instance
  · rw [Category.comp_id, Category.id_comp] at h
    rw [Subtype.ext h]
  · rintro P P' ⟨f, hf, hfin, hsurj, hφ⟩
    obtain ⟨g, m, hg, hm, hfg, hgf⟩ := (h₁ K).inverse P.A P'.A f hf hfin hsurj
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hg₁ : g ≠ 1 := fun h => P'.simple.1 <| torsionFree (h₂ K P'.A).some _ _ m inferInstance (isMonHom_one _ _) hm <| by
      rw [← hgf, h, MonObj.one_comp, one_pow]
    obtain ⟨gfin, gsurj⟩ := (h₁ K).isogeny P'.A P.A g P'.simple P.simple hg hg₁
    refine ⟨g, hg, gfin, gsurj, fun e' e h => ?_⟩
    have := e.2.1
    have := hφ (centrePow e m) (centrePow e' m) (by
      simp only [centrePow]
      rw [← id_pow_comp e.1, ← hfg, ← comp_id_pow e'.1, ← hgf]
      simp only [Category.assoc]
      rw [reassoc_of% h])
    rw [φ_pow P m e _ rfl, φ_pow P' m e' _ rfl] at this
    exact (mul_left_cancel₀ hm' this).symm
  · rintro P P' P'' ⟨f, hf, hfin, hsurj, hφ⟩ ⟨f', hf', hfin', hsurj', hφ'⟩
    obtain ⟨g, m, hg, hm, hfg, hgf⟩ := (h₁ K).inverse P.A P'.A f hf hfin hsurj
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hB : TorsionFree P'.A := torsionFree (h₂ K P'.A).some
    refine ⟨f ≫ f', inferInstance, ?_, ?_, fun e e'' h => ?_⟩
    · rw [Over.comp_left]; infer_instance
    · rw [Over.comp_left]; infer_instance
    have := e.2.1
    have := e''.2.1
    have e₁ := hφ (centrePow e m) (pull hB g f hm hgf e) (by
      simp only [centrePow, pull]
      rw [← id_pow_comp e.1, ← hfg]
      simp only [Category.assoc])
    have e₂ := hφ' (pull hB g f hm hgf e) (centrePow e'' m) (by
      simp only [centrePow, pull, Category.assoc] at h ⊢
      rw [h, reassoc_of% hgf, id_pow_comp, MonObj.comp_pow])
    have := e₁.trans e₂
    rw [φ_pow P m e _ rfl, φ_pow P'' m e'' _ rfl] at this
    exact mul_left_cancel₀ hm' this

end MainClauses.AbelianCuspForms
