import Gln.GaussianModel.Foundations.Galois.LinearAlgebra
import Gln.GaussianModel.Foundations.Galois.Quotient
import Gln.GaussianModel.Foundations.Galois.NormalBasis.TameElements

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {L Ω : Lin} {ι κ : Type} [Finite ι] [Finite κ] {ε δ : ℝ} {S : Set Site}

theorem exists_common [Ranked Ω] {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (P : ∀ {ι : Type} [Finite ι], (T → Ω.Sub ι) → Ω.Sub ι → Prop)
    (prod : ∀ {ι κ : Type} [Finite ι] [Finite κ] {A A'} {B : Ω.Sub ι} {B' : Ω.Sub κ}, P A B → P A' B' → P (fun t => (A t).prod (A' t)) (B.prod B'))
    (h : ∀ {ι : Type} [Finite ι] {A} {B : Ω.Sub ι}, P A B → Continuous A ∧ ∃ t, A t = B) :
    ∃ t, ∀ {ι : Type} [Finite ι] {A} {B : Ω.Sub ι}, P A B → A t = B := by
  let 𝒞 := {Z : Set T | ∃ (ι : Type) (_ : Finite ι) (A : T → Ω.Sub ι) (B : _), P A B ∧ {t | A t = B} = Z}
  suffices (⋂₀ 𝒞).Nonempty from this.imp fun t m _ _ _ _ p => m _ ⟨_, _, _, _, p, rfl⟩
  obtain e | n := 𝒞.eq_empty_or_nonempty; · simp [e]
  have := n.to_subtype
  have c : ∀ Z ∈ 𝒞, IsClosed Z := fun _ ⟨_, _, _, _, p, e⟩ => e ▸ isClosed_eq (h p).1 continuous_const
  refine IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed ?_ (fun _ ⟨_, _, _, _, p, e⟩ => e ▸ (h p).2) (fun Z m => (c Z m).isCompact) c
  rintro _ ⟨_, _, _, _, p, rfl⟩ _ ⟨_, _, _, _, q, rfl⟩
  exact ⟨_, ⟨_, _, _, _, prod p q, rfl⟩, by simp +contextual⟩

variable [Tensor L]

def Point.after {N : Lin} [Sited N] [Sited Ω] (x : Point N Ω) (σ : SitedFieldEmbedding L N) : Point L Ω := ⟨⟨x.toLax.comp σ.toLax, by simp⟩, by simp⟩

@[simp] theorem Point.after_apply {N : Lin} [Sited N] [Sited Ω] (x : Point N Ω) (σ : SitedFieldEmbedding L N) (X : L.Sub ι) : x.after σ X = x (σ X) := rfl

theorem Point.exc_mul_exc_le_of_nearIndep [Sited Ω] (x y : Point L Ω) {A B : L.Sub ι} {A' B' : L.Sub κ} (a : Indep A A') (b : Indep B B')
    (h : NearIndep δ (y A) (x B) (y A') (x B')) :
    exc (y A) (x B) * exc (y A') (x B') ≤ exc (y (A.tens A')) (x (B.left κ ⊔ B'.right ι)) + 8 * δ := by
  have t := excess_triangle₄ ((y A).tens (y A')) (y (A.tens A')) ((x B).left κ ⊔ (x B').right ι)
  have t' := excess_triangle₄ (y (A.tens A')) (x (B.left κ ⊔ B'.right ι)) ((x B).left κ ⊔ (x B').right ι)
  rw [excess_of_ge₂ (b := y _) (by simpa [tens] using y.inf_le (A.left κ) (A'.right ι))] at t
  rw [excess_of_ge₂ (a := x _) (by simpa using x.sup_le (B.left κ) (B'.right ι))] at t'
  have p := (abs_le.1 (h (y A) (by simp) (y A') (by simp))).2
  have q := (abs_le.1 (h (x B) (by simp) (x B') (by simp))).2
  simp only [Spec.rk_eq, rk_left_sup, rk_tens a, rk_tens b] at t t' p q
  linarith [h.exc_mul_exc_le_exc_tens_add]

theorem Test.passes [Tensor Ω] {N : SubField L} (t : Test N) (x y : Point L Ω) (h : 0 ≤ δ) : NearIndep δ (y t.A) (x t.B) (y t.A') (x t.B') :=
  let ⟨_, a, b, a', b'⟩ := t.on; nearIndep (y.on a) (x.on b) (y.on a') (x.on b') h

variable [Complete L] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace Action
variable (ρ : Action G L)

theorem approximate (B : L.Sub ι) (e0 : 0 < ε) : ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (C : L.Sub κ) (tests : List (Test (⊤ : SubField L))),
    ρ.fixed C ∧ ∀ {Ω : Lin} [Sited Ω] (x y : Point L Ω), dist (y C) (x C) ≤ δ → (∀ t ∈ tests, NearIndep δ (y t.A) (x t.B) (y t.A') (x t.B')) →
      ∃ g, dist (y B) (x (ρ g B)) < ε := by
  obtain ⟨η, h0, rfl⟩ : ∃ η > 0, ε = 6 * η := ⟨ε / 6, by positivity, by ring⟩
  obtain ⟨A, tame, -, near⟩ := ρ.exists_tame (on_univ B) h0
  obtain ⟨Y, r, ev⟩ := tame η h0
  obtain ⟨S, cS, oA, oY⟩ := Site.exists_large ((eventually_on A).and (eventually_on Y))
  have key (s : Finset G) : ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (P Z : L.Sub κ) (tests : List (Test (⊤ : SubField L))),
      (∀ g, ∀ h ∈ s, ρ g A ≤ ρ h Y → ρ g P ≤ Z) ∧ ∀ {Ω : Lin} [Sited Ω] (x y : Point L Ω),
        (∀ t ∈ tests, NearIndep δ (y t.A) (x t.B) (y t.A') (x t.B')) → (∀ h ∈ s, η ≤ exc (y A) (x (ρ h Y))) → δ < exc (y P) (x Z) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨1 / 2, by norm_num, Unit, inferInstance, ⊤, ⊥, [], by simp, by norm_num⟩
    | cons h s _ ih =>
      obtain ⟨δ, d0, κ, _, P, Z, tests, le, big⟩ := ih
      obtain ⟨T, cT, oP, oZ⟩ := Site.exists_large ((eventually_on P).and (eventually_on Z))
      obtain ⟨π, d⟩ := Site.exists_disjoint cS cT
      have a := On.compl (On.image oA π) d; have b := On.compl (On.image ((ρ h).on oY) π) d
      refine ⟨min δ (δ * η / 9), by positivity, _, inferInstance, P.tens (perm π A), Z.left ι ⊔ (perm π (ρ h Y)).right κ,
        ⟨P, Z, _, _, by simp, T, oP, oZ, a, b⟩ :: tests, fun g k m l => ?_, fun x y pass far => ?_⟩
      · simp only [tens, Hom.map_inf, Lax.map_left, Lax.map_right, SitedFieldEmbedding.map_perm]
        obtain rfl | m := Finset.mem_cons.1 m
        exacts [le_sup_of_le_right (inf_le_of_right_le (right_mono ((perm π).mono l))), le_sup_of_le_left (inf_le_of_left_le (left_mono (le g k m l)))]
      rw [List.forall_mem_cons] at pass; rw [Finset.forall_mem_cons] at far
      have q := x.exc_mul_exc_le_of_nearIndep y ⟨T, oP, a⟩ ⟨T, oZ, b⟩ pass.1
      rw [x.map_perm, y.map_perm, Emb.excess_hom_eq] at q
      linarith [mul_lt_mul (big x y (fun t m => (pass.2 t m).mono inf_le_left) far.2) far.1 h0 (exc_nonneg ..), min_le_right δ (δ * η / 9)]
  obtain ⟨s, cover⟩ := CompactSpace.elim_nhds_subcover (fun h => {g | ρ g A ≤ ρ h Y}) fun h =>
    ((Continuous.tendsto' (f := (· * h⁻¹)) (by fun_prop) h 1 (by simp)).eventually ev).mono fun g l => by simpa [mul_apply] using (ρ h).mono l
  obtain ⟨δ, d0, κ, _, P, Z, tests, le, big⟩ := key s
  refine ⟨δ, d0, κ, ‹_›, ρ.span .univ P, tests, ρ.fixed_span, fun x y agree pass => ?_⟩
  have l : ρ.span .univ P ≤ Z := ρ.span_le_iff.2 fun g m => let ⟨h, m, l⟩ := Set.mem_iUnion₂.1 (cover.ge m); le g h m l
  have := mt (big x y pass) (((excess_mono₃ (y.mono (ρ.self_le_span (Set.mem_univ _))) (x.mono l)).trans (excess_le_dist₂ ..)).trans agree).not_gt
  push Not at this
  obtain ⟨g, -, small⟩ := this
  have t := excess_triangle₄ (y A) (x (ρ g Y)) (x (ρ g A))
  rw [excess_of_ge₂ (a := x _) (x.mono ((ρ g).mono (by simpa using ev.self_of_nhds)))] at t
  have u := dist_eq_two_mul_excess (y A) (x (ρ g A))
  have v := x.dist_le (ρ g A) (ρ g B)
  simp only [Spec.rk_eq, Emb.rk_eq, Emb.dist_eq] at t u v
  exact ⟨g, by linarith [dist_triangle4 (y B) (y A) (x (ρ g A)) (x (ρ g B)), y.dist_le B A, dist_comm A B]⟩

theorem continuous_roots (B : L.Sub ι) (e0 : 0 < ε) : ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (C : L.Sub κ), ρ.fixed C ∧
    ∀ {Ω : Lin} [Tensor Ω] (x y : Point L Ω), dist (y C) (x C) ≤ δ → ∃ g, dist (y B) (x (ρ g B)) < ε :=
  let ⟨δ, d0, κ, _, C, _, c, h⟩ := ρ.approximate B e0
  ⟨δ, d0, κ, _, C, c, fun x y d => h x y d fun t _ => t.passes x y d0.le⟩

theorem conjugate [Tensor Ω] (x y : Point L Ω) (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), ρ.fixed X → y X = x X) :
    ∃ g, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), y X = x (ρ g X) := by
  refine (exists_common (fun A B => ∃ X, (fun g => x (ρ g X)) = A ∧ y X = B) ?_ ?_).imp fun g e _ _ X => (e ⟨X, rfl, rfl⟩).symm
  · rintro _ _ _ _ _ _ _ _ ⟨X, rfl, rfl⟩ ⟨Y, rfl, rfl⟩; exact ⟨X.prod Y, by simp⟩
  rintro ι _ _ _ ⟨X, rfl, rfl⟩
  have c := x.continuous.comp (ρ.continuous X)
  refine ⟨c, (isCompact_range c).isClosed.closure_subset (Metric.mem_closure_range_iff.2 fun ε e0 => ?_)⟩
  obtain ⟨δ, d0, κ, _, C, c, k⟩ := ρ.continuous_roots X e0
  exact k x y (by simp [h κ C c, d0.le])

end Action

namespace GalExt
variable {K N : SubField L} (E : GalExt K N G)

theorem conjugate_point {Ω₁ : Lin} [Sited Ω₁] [Tensor Ω] (σ τ : PartialFieldEmb N Ω₁) (x y : Point Ω₁ Ω)
    (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), K X → y (τ X) = x (σ X)) : ∃ g, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → y (τ X) = x (σ (E g X)) :=
  (E.action.conjugate (x.after σ.toSitedFieldEmbedding) (y.after τ.toSitedFieldEmbedding)
    fun ι _ X m => h ι _ (E.fixed_action.le m)).imp fun g e _ _ X m => by simpa [m] using e (N.toLin X)

theorem conjugate [Tensor Ω] (σ τ : PartialFieldEmb N Ω) (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), K X → τ X = σ X) :
    ∃ g, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → τ X = σ (E g X) := E.conjugate_point σ τ (SitedFieldEmbedding.id Ω).toPoint (SitedFieldEmbedding.id Ω).toPoint h

theorem approximate {B : L.Sub ι} (b : N B) (e0 : 0 < ε) : ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (C : L.Sub κ) (tests : List (Test N)), K C ∧
    ∀ {Ω₁ Ω₂ : Lin} [Sited Ω₁] [Sited Ω₂] (σ τ : PartialFieldEmb N Ω₁) (x y : Point Ω₁ Ω₂), dist (y (τ C)) (x (σ C)) ≤ δ →
      (∀ t ∈ tests, NearIndep δ (y (τ t.A)) (x (σ t.B)) (y (τ t.A')) (x (σ t.B'))) → ∃ g, dist (y (τ B)) (x (σ (E g B))) < ε := by
  obtain ⟨δ, d0, κ, _, C, tests, c, h⟩ := E.action.approximate (N.toLin B) e0
  refine ⟨δ, d0, κ, ‹_›, N.incl C, tests.map fun t => ⟨N.incl t.A, N.incl t.B, N.incl t.A', N.incl t.B', by simp, by simpa using t.on⟩,
    E.fixed_action.le c, fun σ τ x y d pass => ?_⟩
  rw [List.forall_mem_map] at pass
  simpa [b] using h (x.after σ.toSitedFieldEmbedding) (y.after τ.toSitedFieldEmbedding) d pass

end GalExt
end GaussianFoundations.Galois
