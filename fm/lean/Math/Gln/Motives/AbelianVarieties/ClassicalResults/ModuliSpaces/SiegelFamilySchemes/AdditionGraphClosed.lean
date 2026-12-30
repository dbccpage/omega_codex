import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar Family Same)
open VersalFamily (Framed sp PP IsCoords Univ Versal Data)

namespace AdditionGraphClosed

theorem sp_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (h : S →+* T) :
    sp h ≫ sp φ = sp (h.comp φ) := by
  rw [← Spec.map_comp]; rfl

theorem ext_of_points {T ι : Type} [CommRing T] (ev : ι → T →+* ℂ) (hev : ∀ t, (∀ k, ev k t = 0) → t = 0) {A B : Scheme.{0}}
    (s : A ⟶ B) [IsSeparated s] (x y : Spec (.of T) ⟶ A) (h : x ≫ s = y ≫ s) (hk : ∀ k, sp (ev k) ≫ x = sp (ev k) ≫ y) :
    x = y := by
  have : _root_.IsReduced T := ⟨fun t ht => hev t fun k => (ht.map (ev k)).eq_zero⟩
  let j : (∐ fun _ : ι => Spec (.of ℂ)) ⟶ Spec (.of T) := Sigma.desc fun k => sp (ev k)
  have : IsDominant j := by
    refine ⟨?_⟩
    have hd : Dense (Set.range fun k => PrimeSpectrum.comap (ev k) (⊥ : PrimeSpectrum ℂ)) := by
      rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, Set.eq_univ_iff_forall]
      intro q t ht
      have : t = 0 := hev t fun k => by
        simpa using (PrimeSpectrum.mem_vanishingIdeal _ _).1 ht _ ⟨k, rfl⟩
      rw [this]; exact q.asIdeal.zero_mem
    refine Dense.mono ?_ hd
    rintro _ ⟨k, rfl⟩
    refine ⟨Sigma.ι (fun _ : ι => Spec (.of ℂ)) k (⊥ : PrimeSpectrum ℂ), ?_⟩
    have hj : Sigma.ι (fun _ : ι => Spec (.of ℂ)) k ≫ j = sp (ev k) := Sigma.ι_comp_desc _ _
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun f : Spec (.of ℂ) ⟶ Spec (.of T) => f (⊥ : PrimeSpectrum ℂ)) hj)
  refine ext_of_isDominant_of_isSeparated s h j (Sigma.hom_ext _ _ fun k => ?_)
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, hk]

variable {g N : ℕ} {S T : Type} [CommRing S] [CommRing T]

def Tri (Y : Framed g N S) (φ : S →+* T) (P : Fin 3 → Fin (N + 1) → T) : Prop :=
  ∃ y : Fin 3 → SchemeHomOver (sp φ) Y.f, (∀ j, IsCoords ((y j).1 ≫ Y.frame.toProj) (P j)) ∧ y 2 = Y.L.mul _ (y 0) (y 1)

theorem over_π (Y : Framed g N S) {φ : S →+* T} (y : SchemeHomOver (sp φ) Y.f) :
    (y.1 ≫ Y.frame.toProj) ≫ ProjSpace.π S N = sp φ := by
  rw [Category.assoc, Y.frame.toProj_π, y.2]

theorem Tri.map (hc : VersalFamily.LCoords) {Y : Framed g N S} {φ : S →+* T} {P} (h : Tri Y φ P) {O : Type} [CommRing O] (e : T →+* O) :
    Tri Y (e.comp φ) fun j => e ∘ P j := by
  obtain ⟨y, h₁, h₂⟩ := h
  refine ⟨fun j => GoodReductionJacobian.schemeHomOverComp (sp e) (sp_comp φ e) (y j), fun j => ?_, ?_⟩
  · have := (hc S T N).2.1 O e _ _ (h₁ j)
    rwa [← Category.assoc] at this
  · exact (congrArg (GoodReductionJacobian.schemeHomOverComp (sp e) (sp_comp φ e)) h₂).trans (Y.L.mul_natural _ _ _ _ _ _)

theorem Tri.of_points (hc : VersalFamily.LCoords) (hp : SPoints) {ι : Type} (ev : ι → T →+* ℂ) (hev : ∀ t, (∀ k, ev k t = 0) → t = 0)
    (Y : Framed g N S) (φ : S →+* T) (P : Fin 3 → Fin (N + 1) → T) (hu : ∀ j, ∃ i, IsUnit (P j i))
    (h : ∀ k, Tri Y ((ev k).comp φ) fun j => ev k ∘ P j) : Tri Y φ P := by
  choose z hz hm using h
  have hci := Y.frame_isClosedImmersion
  have hpr := Y.bundle.proper
  choose u hu₁ hu₂ using fun j => (hc S T N).2.2.1 φ (P j) (hu j)
  have hl (j) : ∃ y, y ≫ Y.frame.toProj = u j := by
    refine (hp.1 S T N 0 _ _ φ _ _ hci (hu₁ j) (hu₂ j)).2 fun e he F hF => hev _ fun k => ?_
    rw [eval₂_comp_left]
    exact (hp.1 S ℂ N 0 _ _ _ _ _ hci (over_π Y (z k j)) (hz k j)).1 ⟨_, rfl⟩ e he F hF
  choose y hy using hl
  let y' (j) : SchemeHomOver (sp φ) Y.f := ⟨y j, by rw [← Y.frame.toProj_π, ← Category.assoc, hy, hu₁]⟩
  have hc' (j) : IsCoords ((y' j).1 ≫ Y.frame.toProj) (P j) := (hy j).symm ▸ hu₂ j
  have he (k j) : GoodReductionJacobian.schemeHomOverComp (sp (ev k)) (sp_comp φ (ev k)) (y' j) = z k j := by
    refine Subtype.ext ((cancel_mono Y.frame.toProj).1 ?_)
    have := (hc S T N).2.1 ℂ (ev k) _ _ (hc' j)
    rw [← Category.assoc] at this
    exact ((hc S ℂ N).2.2.2 _ _ _ _ this (hz k j) ((over_π Y
      (GoodReductionJacobian.schemeHomOverComp (sp (ev k)) (sp_comp φ (ev k)) (y' j))).trans (over_π Y _).symm)).2 ⟨1, by simp⟩
  refine ⟨y', hc', Subtype.ext (ext_of_points ev hev Y.f _ _ ((y' 2).2.trans (Y.L.mul _ _ _).2.symm) fun k => ?_)⟩
  have := Y.L.mul_natural _ _ (sp (ev k)) (sp_comp φ (ev k)) (y' 0) (y' 1)
  rw [he, he, ← hm, ← he] at this
  exact (congrArg Subtype.val this).symm

theorem coords_of_same {y : Spec (.of ℂ) ⟶ PP S N} {P Q} (h : IsCoords y Q) (hs : Same P Q) : IsCoords y P := by
  obtain ⟨i, ψ, h₁, h₂, h₃⟩ := h
  obtain ⟨h₀, c, rfl⟩ := hs
  have hc : c ≠ 0 := by rintro rfl; simp at h₀
  exact ⟨i, ψ, h₁, (Ne.isUnit hc).mul h₂, fun j => by simp only [Pi.smul_apply, smul_eq_mul]; rw [← h₃ j]; ring⟩

theorem same_of_coords (hc : VersalFamily.LCoords) {y : Spec (.of ℂ) ⟶ PP S N} {P Q} (h : IsCoords y P) (h' : IsCoords y Q) : Same P Q := by
  obtain ⟨c, e⟩ := ((hc S ℂ N).2.2.2 _ _ _ _ h h' rfl).1 rfl
  obtain ⟨i, -, -, h₂, -⟩ := h
  exact ⟨fun h₀ => h₂.ne_zero (congrFun h₀ i), c, e⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {U : Univ g d} {ζ : ℕ → Qbar} {ε : ℤ} {D : Data ℓ U ζ ε}

theorem mem_graph (hc : VersalFamily.LCoords) {Φ : Frames D.family d} (L : Link Φ) (p : (Fin U.m → ℂ) × (Fin 3 → Fin (U.N + 1) → ℂ)) :
    p ∈ graph Φ ↔ ∃ φ : U.R →+* ℂ, U.co φ = p.1 ∧ Tri U.𝒜 φ p.2 := by
  constructor
  · rintro ⟨z, a, b, h, h₀, h₁, h₂⟩
    refine ⟨L.φ z, (L.co z).trans h.symm, fun j => L.pt z (![a, b, a + b] j), fun j => coords_of_same (L.coords z _) ?_, L.add z a b⟩
    fin_cases j
    exacts [h₀, h₁, h₂]
  · rintro ⟨φ, h, y, hy, hm⟩
    obtain ⟨z, rfl⟩ := L.φ.surjective φ
    obtain ⟨a, ha⟩ := L.surj z (y 0)
    obtain ⟨b, hb⟩ := L.surj z (y 1)
    have hab : L.pt z (a + b) = y 2 := by rw [L.add, ha, hb, hm]
    exact ⟨z, a, b, h.symm.trans (L.co z), same_of_coords hc (hy 0) (ha ▸ L.coords z a),
      same_of_coords hc (hy 1) (hb ▸ L.coords z b), same_of_coords hc (hy 2) (hab ▸ L.coords z (a + b))⟩

theorem closed (hc : VersalFamily.LCoords) (hp : SPoints) (U : Univ g d) (G : Set ((Fin U.m → ℂ) × (Fin 3 → Fin (U.N + 1) → ℂ)))
    (hG : ∀ p, p ∈ G ↔ ∃ φ : U.R →+* ℂ, U.co φ = p.1 ∧ Tri U.𝒜 φ p.2) : ∀ p ∈ closure G, (∀ j, p.2 j ≠ 0) → p ∈ G := by
  intro p hpG hne
  choose i hi using fun j => Function.ne_iff.1 (hne j)
  let W : Set ((Fin U.m → ℂ) × (Fin 3 → Fin (U.N + 1) → ℂ)) := {q | ∀ j, q.2 j (i j) ≠ 0}
  have hW : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (by fun_prop) continuous_const
  let K := W ∩ closure G
  let e (q : K) : C(K, ℂ) →+* ℂ := (Pi.evalRingHom _ q).comp ContinuousMap.coeFnRingHom
  have hd : Dense {q : K | q.1 ∈ G} := fun q => by
    rw [closure_subtype]
    refine closure_mono ?_ (hW.inter_closure q.2)
    exact fun r hr => ⟨⟨r, hr.1, subset_closure hr.2⟩, hr.2, rfl⟩
  have hev (t : C(K, ℂ)) (ht : ∀ k : {q : K | q.1 ∈ G}, e k t = 0) : t = 0 :=
    ContinuousMap.ext (congrFun (Continuous.ext_on hd t.continuous (0 : C(K, ℂ)).continuous fun q hq => ht ⟨q, hq⟩))
  let x (a : Fin U.m) : C(K, ℂ) := ⟨fun q => q.1.1 a, by fun_prop⟩
  let P (j : Fin 3) (a : Fin (U.N + 1)) : C(K, ℂ) := ⟨fun q => q.1.2 j a, by fun_prop⟩
  choose ψ hψ ht using fun k : {q : K | q.1 ∈ G} => (hG _).1 k.2
  have hx (k : {q : K | q.1 ∈ G}) : (e k).comp (eval₂Hom (Int.castRingHom _) x) = (ψ k).comp (Ideal.Quotient.mk _) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun a => by
      rw [RingHom.comp_apply, eval₂Hom_X']
      exact (congrFun (hψ k) a).symm
  let φ : U.R →+* C(K, ℂ) := Ideal.Quotient.lift U.I (eval₂Hom (Int.castRingHom _) x) fun f hf => hev _ fun k => by
    rw [← RingHom.comp_apply, hx, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero]
  have hφ (k : {q : K | q.1 ∈ G}) : (e k).comp φ = ψ k := Ideal.Quotient.ringHom_ext (hx k)
  have hT : Tri U.𝒜 φ P := Tri.of_points hc hp (fun k : {q : K | q.1 ∈ G} => e k) hev _ _ _
    (fun j => ⟨i j, (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun q => q.2.1 j⟩) fun k => by
      rw [hφ]; exact ht k
  refine (hG p).2 ⟨(e ⟨p, hi, hpG⟩).comp φ, funext fun a => ?_, hT.map hc _⟩
  change e ⟨p, hi, hpG⟩ (eval₂Hom (Int.castRingHom _) x (X a)) = _
  rw [eval₂Hom_X']
  rfl

end AdditionGraphClosed

theorem sAdd : VersalFamilyInputs → SPoints → SAdd := fun hw hp _ _ _ _ U _ _ _ Φ _ L =>
  AdditionGraphClosed.closed hw.1 hp U (graph Φ) (AdditionGraphClosed.mem_graph hw.1 L)

end AbelianMotives.ClassicalResults₂.SiegelFamily
