import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory

namespace GaloisAveragedRetraction

theorem exists_norm {G M : Type} [Group G] [Group M] (hc : ∀ a b : M, a * b = b * a) (a : G → M →* M) (ha : ∀ σ τ m, a σ (a τ m) = a (σ * τ) m)
    (H : Subgroup G) [H.FiniteIndex] (x : M) (hx : ∀ h ∈ H, a h x = x) :
    ∃ l : List G, 0 < l.length ∧ ∀ τ, a τ (l.map fun σ => a σ x).prod = (l.map fun σ => a σ x).prod := by
  classical
  let _ : CommGroup M := { (inferInstance : Group M) with mul_comm := hc }
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  have key : ∀ σ : G, a (QuotientGroup.mk σ : G ⧸ H).out x = a σ x := fun σ => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H σ
    rw [e, ← ha, hx h h.2]
  refine ⟨(Finset.univ : Finset (G ⧸ H)).toList.map Quotient.out, ?_, fun τ => ?_⟩
  · rw [List.length_map, Finset.length_toList]
    exact Finset.card_pos.2 ⟨((1 : G) : G ⧸ H), Finset.mem_univ _⟩
  · rw [List.map_map, Finset.prod_map_toList, map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm τ : Equiv.Perm (G ⧸ H)) _ _ fun q => ?_
    have e : τ • q = (QuotientGroup.mk (τ * q.out) : G ⧸ H) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    change a τ (a q.out x) = a (τ • q).out x
    rw [e, key, ha]

section
variable {K : Type} [Field K]

theorem mul_comm' (B : AbelianVariety K) (T : Over (Spec (.of K))) (x y : T ⟶ B.X) : x * y = y * x := by
  have : IsCommMonObj B.X := isCommMonObj_of_isProper_of_geometricallyIntegral B.X
  exact mul_comm x y

theorem isMonHom_prod (A B : AbelianVariety K) (l : List (A.X ⟶ B.X)) (h : ∀ φ ∈ l, IsMonHom φ) : IsMonHom l.prod := by
  induction l with
  | nil => exact isMonHom_of_mul _ fun T x y => by simp only [List.prod_nil, MonObj.comp_one, _root_.mul_one]
  | cons φ l ih =>
    have h1 := h φ List.mem_cons_self
    have h2 := ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)
    refine isMonHom_of_mul _ fun T x y => ?_
    let _ : CommGroup (T ⟶ B.X) := { (inferInstance : Group (T ⟶ B.X)) with mul_comm := mul_comm' B T }
    rw [List.prod_cons, MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul, MonObj.mul_comp, MonObj.mul_comp]
    exact mul_mul_mul_comm _ _ _ _

def pre {T T' : Over (Spec (.of K))} (u : T ⟶ T') (X : Over (Spec (.of K))) [GrpObj X] : (T' ⟶ X) →* (T ⟶ X) :=
  MonoidHom.mk' (fun x => u ≫ x) fun _ _ => MonObj.comp_mul _ _ _
end

theorem pow_left {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {X : Over (Spec (.of R))} [GrpObj X] {Y : Over (Spec (.of S))} [GrpObj Y] {pr : Y.left ⟶ X.left}
    (h : IsBaseChange f X Y pr) (n : ℕ) : pr ≫ (𝟙 X ^ n : X ⟶ X).left = (𝟙 Y ^ n : Y ⟶ Y).left ≫ pr := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact h.one_left Y X pr h.isPullback.w
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact h.mul_left Y X pr h.isPullback.w _ _ _ _ ih ((Category.comp_id _).trans (Category.id_comp _).symm)

end GaloisAveragedRetraction
open GaloisAveragedRetraction

theorem retraction (h₁ : St_retraction_closed) (h₂ : MorphismStabiliserFiniteIndex) (h₃ : St_descend_hom) : St_retraction := by
  intro K _ _ A B j hj hcl
  obtain ⟨A', pr, hA, -⟩ := base_change.1 K (AlgebraicClosure K) (algebraMap K _) A.X
  obtain ⟨B', qr, hB, -⟩ := base_change.1 K (AlgebraicClosure K) (algebraMap K _) B.X
  obtain ⟨j', hj'⟩ := hA.exists_up B'.X (qr ≫ j.left) (by rw [Category.assoc, Over.w, hB.isPullback.w])
  have hjm : IsMonHom j' := hB.isMonHom hA j j' hj'
  have hsq : IsPullback qr j'.left j.left pr := IsPullback.of_bot (by rw [Over.w, Over.w]; exact hB.isPullback) hj'.symm hA.isPullback
  have hcl' : IsClosedImmersion j'.left := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq hcl
  obtain ⟨π₀, n, hπ₀, hn, hjπ⟩ := h₁ _ A' B' j' hjm hcl'
  obtain ⟨H, -, hH, hfix⟩ := h₂ K A B A' B' pr qr hA hB π₀
  obtain ⟨-, s, hs, hconj⟩ := conjugate K (AlgebraicClosure K) A A' pr hA
  obtain ⟨hepi, t, ht, -⟩ := conjugate K (AlgebraicClosure K) B B' qr hB
  have s1 := fun σ => ((hs σ _).1 rfl).1
  have s2 := fun σ => ((hs σ _).1 rfl).2
  have t1 := fun σ => ((ht σ _).1 rfl).1
  have t2 := fun σ => ((ht σ _).1 rfl).2
  choose c hc using fun σ => (hconj B B' qr hB σ (t σ) (t1 σ) (t2 σ) π₀ hπ₀).exists
  have c1 : ∀ σ, (c σ).left ≫ qr = s σ ≫ π₀.left ≫ qr := fun σ => by
    rw [← Category.assoc, ← (hc σ).2, Category.assoc, t1]
  have hσ : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := fun σ => by
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact σ.commutes a
  have smul : ∀ σ τ, s σ ≫ s τ = s (σ * τ) := fun σ τ => (hs _ _).2 ⟨by rw [Category.assoc, s1, s1], by
    rw [Category.assoc, s2, ← Category.assoc, s2, Category.assoc, ← Spec.map_comp]; rfl⟩
  let T : Over (Spec (.of K)) := Over.mk (A'.X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  let S : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → (T ⟶ T) := fun σ => Over.homMk (s σ) (by
    change s σ ≫ A'.X.hom ≫ _ = A'.X.hom ≫ _
    rw [← Category.assoc, s2, Category.assoc, hσ])
  obtain ⟨e, he⟩ := hB.points A'.X _ rfl
  obtain ⟨l, hl, hinv⟩ := exists_norm (mul_comm' B T) (fun σ => pre (S σ) B.X) (fun σ τ m => Over.OverMorphism.ext (by
    change s σ ≫ s τ ≫ m.left = s (σ * τ) ≫ m.left
    rw [← Category.assoc, smul])) H (e π₀) fun σ hσH => Over.OverMorphism.ext (by
      change s σ ≫ (e π₀).left = (e π₀).left
      rw [he]
      exact hfix σ hσH _ (s1 σ) (s2 σ))
  have ec : ∀ σ, e (c σ) = pre (S σ) B.X (e π₀) := fun σ => Over.OverMorphism.ext (by
    change (e (c σ)).left = s σ ≫ (e π₀).left
    rw [he, he, c1])
  have eprod : e (l.map c).prod = (l.map fun σ => pre (S σ) B.X (e π₀)).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg (fun g => (l.map g).prod) (funext ec)
  obtain ⟨π, hπ, hdown⟩ := h₃ K A B A' B' pr qr hA hB (l.map c).prod
    (isMonHom_prod A' B' _ fun φ hφ => by
      obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hφ
      exact (hc σ).1) fun σ u hu hu' => by
    have h1 := hinv σ
    rw [← eprod] at h1
    have h2 : s σ ≫ (e (l.map c).prod).left = (e (l.map c).prod).left := congrArg (fun z : T ⟶ B.X => z.left) h1
    rw [(hs σ u).2 ⟨hu, hu'⟩, ← he]
    exact h2
  have hjs : ∀ σ, j'.left ≫ s σ = t σ ≫ j'.left := fun σ => hA.isPullback.hom_ext
    (by rw [Category.assoc, s1, Category.assoc, hj', ← Category.assoc, t1])
    (by rw [Category.assoc, s2, Category.assoc, Over.w, t2, ← Category.assoc, Over.w])
  have hjc : ∀ σ, j' ≫ c σ = 𝟙 B'.X ^ n := fun σ => hB.hom_ext (by
    have h1 : j'.left ≫ π₀.left = (𝟙 B'.X ^ n : B'.X ⟶ B'.X).left := congrArg (fun z : B'.X ⟶ B'.X => z.left) hjπ
    change (j'.left ≫ (c σ).left) ≫ qr = _
    rw [Category.assoc, c1, ← Category.assoc, hjs, Category.assoc, ← Category.assoc j'.left, h1, ← pow_left hB, ← Category.assoc, t1])
  have hall : j' ≫ (l.map c).prod = 𝟙 B'.X ^ (n * l.length) := by
    change pre j' B'.X (l.map c).prod = _
    rw [map_list_prod, List.map_map, pow_mul, ← List.prod_replicate, ← List.map_const']
    exact congrArg (fun g => (l.map g).prod) (funext hjc)
  refine ⟨π, n * l.length, hπ, Nat.mul_pos hn hl, Over.OverMorphism.ext ((cancel_epi qr).1 ?_)⟩
  change qr ≫ j.left ≫ π.left = _
  rw [pow_left hB, ← hall, ← Category.assoc, ← hj', Category.assoc, ← hdown]
  exact (Category.assoc _ _ _).symm

end MainClauses.AbelianCuspForms
