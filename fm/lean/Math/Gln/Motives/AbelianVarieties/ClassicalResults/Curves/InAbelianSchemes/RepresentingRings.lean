import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial Pre
open scoped TensorProduct

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {g n : ℕ} {M : Pre R n}
  {φ : R →+* S} {L : Type} {l l' : V n R} {μ : L → V n R} {N : ℕ}

namespace RepBasicAux

variable (M φ l μ) in
def chartIdeal : Ideal (MvPolynomial (Fin (n + 1)) S) :=
  (Ideal.span (insert (linearFormPolynomial₂ l - 1) (Set.range M.G ∪ Set.range (linearFormPolynomial₂ ∘ μ)))).map (MvPolynomial.map φ)

theorem chartIdeal_le_iff (ψ : S →+* T) (p : V n T) : chartIdeal M φ l μ ≤ RingHom.ker (eval₂Hom ψ p) ↔
    M.IsOnCone (ψ.comp φ) p ∧ lin (ψ.comp φ) l p = 1 ∧ ∀ k, lin (ψ.comp φ) (μ k) p = 0 := by
  have key (F : MvPolynomial (Fin (n + 1)) R) :
      F ∈ ((RingHom.ker (eval₂Hom ψ p)).comap (MvPolynomial.map φ) : Set _) ↔ eval₂ (ψ.comp φ) p F = 0 := by
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map]
  rw [chartIdeal, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.insert_subset_iff, Set.union_subset_iff,
    Set.range_subset_iff, Set.range_subset_iff]
  simp only [key, Function.comp_apply, eval₂_sub, eval₂_one, eval_linearFormPolynomial₂, sub_eq_zero]
  exact and_left_comm

theorem eval₂Hom_mk (I : Ideal (MvPolynomial (Fin (n + 1)) S)) :
    eval₂Hom (algebraMap S (_ ⧸ I)) (fun i => Ideal.Quotient.mk I (X i)) = Ideal.Quotient.mk I :=
  MvPolynomial.ringHom_ext (fun r => by rw [eval₂Hom_C]; rfl) fun i => by rw [eval₂Hom_X']

variable (hM : M.IsModel g)
include hM

theorem exists_universal : ∃ P : M.Pt ((algebraMap S (_ ⧸ chartIdeal M φ l μ)).comp φ),
    M.Fits l μ P fun i => Ideal.Quotient.mk _ (X i) :=
  let ⟨a, b, c⟩ := (chartIdeal_le_iff (M := M) (φ := φ) (l := l) (μ := μ) (algebraMap S (_ ⧸ chartIdeal M φ l μ))
    fun i => Ideal.Quotient.mk _ (X i)).1 (by rw [eval₂Hom_mk, Ideal.mk_ker])
  hM.exists_fits a b c

theorem maps_of_has {α : S →+* T} {χ : R →+* T} {P : M.Pt φ} {P' : M.Pt χ} {p : V n S} (h : α.comp φ = χ) (hp : M.Has P p)
    (hp' : M.Has P' (α ∘ p)) : M.Maps α P P' := ⟨h, hM.eq_of_has (hM.has_map (maps_map h P) hp) hp'⟩

theorem exists_lift {P : M.Pt ((algebraMap S (_ ⧸ chartIdeal M φ l μ)).comp φ)}
    (hP : M.Fits l μ P fun i => Ideal.Quotient.mk _ (X i)) (ψ : S →+* T) {Q : M.Pt (ψ.comp φ)} {p : V n T}
    (hQ : M.Fits l μ Q p) : ∃ β : (_ ⧸ chartIdeal M φ l μ) →+* T, β.comp (Ideal.Quotient.mk _) = eval₂Hom ψ p ∧
      β.comp (algebraMap S _) = ψ ∧ M.Maps β P Q := by
  have h := (chartIdeal_le_iff (M := M) (φ := φ) (l := l) (μ := μ) ψ p).2 ⟨(hM.has_on hQ.1).2, hQ.2⟩
  have e : (Ideal.Quotient.lift _ (eval₂Hom ψ p) h).comp (algebraMap S _) = ψ :=
    RingHom.ext fun r => eval₂Hom_C ψ p r
  refine ⟨Ideal.Quotient.lift _ (eval₂Hom ψ p) h, rfl, e, maps_of_has hM (by rw [← RingHom.comp_assoc, e]) hP.1 ?_⟩
  convert hQ.1 using 1
  exact funext fun i => eval₂Hom_X' ψ p i

theorem nonempty_one : Nonempty (M.Rep φ l μ 1) := by
  obtain ⟨P, hP⟩ := exists_universal (φ := φ) (l := l) (μ := μ) hM
  refine ⟨{ B := _ ⧸ chartIdeal M φ l μ, Q := P, p := _, fits := by rw [one_nsmul]; exact hP, univ := ?_ }⟩
  rintro T _ ψ _ Q p rfl hQ
  rw [one_nsmul] at hQ
  obtain ⟨β, h1, h2, h3⟩ := exists_lift hM hP ψ hQ
  refine ⟨β, ⟨h2, h3⟩, ?_⟩
  rintro γ ⟨k2, k3⟩
  have k := hM.fits_map k3 hP
  have k1 := hM.coords_unique k.1 hQ.1 k.2.1 hQ.2.1
  refine Ideal.Quotient.ringHom_ext (h1 ▸ MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
  · rw [eval₂Hom_C, ← k2]; rfl
  · rw [eval₂Hom_X', ← k1]; rfl

theorem nonempty (hN : IsUnit (N : S)) : Nonempty (M.Rep φ l μ N) := by
  obtain ⟨B⟩ := nonempty_one (φ := φ) (l := l) (μ := μ) hM
  obtain ⟨C, _, _, Q, -, -, -, hQ, H⟩ := hM.div B.Q N (by simpa using hN.map (algebraMap S B.B))
  have hB : M.Fits l μ B.Q B.p := by simpa using B.fits
  let _ : Algebra S C := ((algebraMap B.B C).comp (algebraMap S B.B)).toAlgebra
  refine ⟨{ B := C, Q := Q, p := _, fits := hM.fits_map hQ hB, univ := ?_ }⟩
  intro T _ ψ χ Q' p h hp
  obtain ⟨α, ⟨a1, a2⟩, a3⟩ := B.univ T ψ χ (N • Q') p h (by rw [one_nsmul]; exact hp)
  obtain ⟨β, ⟨b1, b2⟩, b3⟩ := H T α χ Q' a2
  refine ⟨β, ⟨by rw [← a1, ← b1]; rfl, b2⟩, fun γ hγ => b3 γ ⟨a3 _ ⟨hγ.1, ?_⟩, hγ.2⟩⟩
  exact hQ.comp (Maps.nsmul (P := Q) hγ.2 N)

theorem one (B : M.Rep φ l μ 1) :
    Function.Surjective (aeval (R := S) B.p) ∧ RingHom.ker (aeval (R := S) B.p) = chartIdeal M φ l μ := by
  obtain ⟨P, hP⟩ := exists_universal (φ := φ) (l := l) (μ := μ) hM
  have hB : M.Fits l μ B.Q B.p := by simpa using B.fits
  have hP1 : M.Fits l μ (1 • P) fun i => Ideal.Quotient.mk _ (X i) := by rw [one_nsmul]; exact hP
  obtain ⟨β, b1, b2, b3⟩ := exists_lift hM hP (algebraMap S B.B) hB
  obtain ⟨α, ⟨a1, a2⟩, -⟩ := B.univ _ (algebraMap S _) _ P _ rfl hP1
  have a3 := hM.rep_p B a2 hP1.1 hP1.2.1
  have e1 : β.comp α = RingHom.id _ :=
    hM.rep_ext B (by rw [RingHom.comp_assoc, a1, b2]; rfl) (a2.comp b3) (Maps.id _)
  have e2 : α.comp (eval₂Hom (algebraMap S B.B) B.p) = Ideal.Quotient.mk _ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · rw [RingHom.comp_apply, eval₂Hom_C]; exact RingHom.congr_fun a1 r
    · rw [RingHom.comp_apply, eval₂Hom_X']; exact congrFun a3 i
  refine ⟨fun b => ?_, le_antisymm (fun f hf => ?_) fun f hf => ?_⟩
  · obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (α b)
    exact ⟨f, (RingHom.congr_fun b1 f).symm.trans ((congrArg β hf).trans (RingHom.congr_fun e1 b))⟩
  · have hf' : eval₂Hom (algebraMap S B.B) B.p f = 0 := hf
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← e2, RingHom.comp_apply, hf', map_zero]
  · change eval₂Hom (algebraMap S B.B) B.p f = 0
    rw [← b1, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero]

theorem cover (m : ℕ) (B : M.Rep φ l μ N) (B' : M.Rep φ l μ (N * m)) (α : B.B →+* B'.B)
    (a1 : α.comp (algebraMap S _) = algebraMap S _) (hm : IsUnit (m : S)) (a2 : M.Maps α B.Q (m • B'.Q)) :
    α.Finite ∧ α.Etale ∧ α.FaithfullyFlat := by
  obtain ⟨C, _, _, Q, c1, c2, c3, hQ, H⟩ := hM.div B.Q m (by simpa using hm.map (algebraMap S B.B))
  obtain ⟨β, ⟨b1, b2⟩, -⟩ := H _ α _ B'.Q a2
  obtain ⟨γ, ⟨g1, g2⟩, -⟩ := B'.univ C ((algebraMap B.B C).comp (algebraMap S B.B)) _ Q _ rfl
    (by rw [mul_smul]; exact hM.fits_map (hQ.nsmul N) B.fits)
  have e1 : β.comp γ = RingHom.id _ :=
    hM.rep_ext B' (by rw [RingHom.comp_assoc, g1, ← RingHom.comp_assoc, b1, a1]; rfl) (g2.comp b2) (Maps.id _)
  have e2 : γ.comp α = algebraMap B.B C :=
    hM.rep_ext B (by rw [RingHom.comp_assoc, a1, g1]) (a2.comp (g2.nsmul m)) hQ
  have e3 : γ.comp β = RingHom.id _ :=
    (H _ _ _ Q hQ).unique ⟨by rw [RingHom.comp_assoc, b1, e2], b2.comp g2⟩ ⟨rfl, Maps.id _⟩
  have hβ : Function.Bijective β := (RingEquiv.ofRingHom β γ e1 e3).bijective
  rw [← b1]
  exact ⟨(RingHom.Finite.of_surjective β hβ.2).comp (RingHom.finite_algebraMap.2 c1),
    RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.2 c2) (RingHom.Etale.of_bijective hβ),
    RingHom.FaithfullyFlat.stableUnderComposition _ _ (RingHom.faithfullyFlat_algebraMap_iff.2 c3)
      (RingHom.FaithfullyFlat.of_bijective hβ)⟩

theorem base {S' : Type} [CommRing S'] [Algebra S S'] {φ' : R →+* S'} (B : M.Rep φ l μ N) (B' : M.Rep φ' l μ N)
    [Algebra B.B B'.B] [Algebra S B'.B] [IsScalarTower S S' B'.B] [IsScalarTower S B.B B'.B]
    (h : (algebraMap S S').comp φ = φ') (a2 : M.Maps (algebraMap B.B B'.B) B.Q B'.Q) : Algebra.IsPushout S S' B.B B'.B := by
  let ι : B.B →+* S' ⊗[S] B.B := (Algebra.TensorProduct.includeRight : B.B →ₐ[S] S' ⊗[S] B.B).toRingHom
  have hι : ι.comp (algebraMap S B.B) = (algebraMap S' _).comp (algebraMap S S') :=
    RingHom.ext fun r => (Algebra.TensorProduct.includeRight : B.B →ₐ[S] S' ⊗[S] B.B).commutes r
  let β : S' ⊗[S] B.B →ₐ[S'] B'.B :=
    Algebra.TensorProduct.lift (Algebra.ofId S' B'.B) (IsScalarTower.toAlgHom S B.B B'.B) fun _ _ => Commute.all _ _
  have b1 : β.toRingHom.comp ι = algebraMap B.B B'.B := RingHom.ext fun x => by simp [β, ι]
  have hQ := maps_map (α := ι) rfl B.Q
  obtain ⟨γ, ⟨g1, g2⟩, -⟩ := B'.univ _ (algebraMap S' (S' ⊗[S] B.B)) _ _ _
    (by rw [← h, ← RingHom.comp_assoc, ← hι]; rfl) (hM.fits_map (hQ.nsmul N) B.fits)
  have e1 : β.toRingHom.comp γ = RingHom.id _ :=
    hM.rep_ext B' (by rw [RingHom.comp_assoc, g1]; exact RingHom.ext β.commutes)
      (g2.comp (hQ.of_comp (a2.congr b1.symm))) (Maps.id _)
  have e2 : γ.comp (algebraMap B.B B'.B) = ι :=
    hM.rep_ext B (by
      rw [RingHom.comp_assoc, hι, ← g1, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq])
      (a2.comp g2) hQ
  have e3 : γ.comp β.toRingHom = RingHom.id _ := RingHom.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      have h1 : γ (algebraMap S' B'.B a) = a ⊗ₜ 1 := RingHom.congr_fun g1 a
      have h2 : γ (algebraMap B.B B'.B b) = 1 ⊗ₜ b := RingHom.congr_fun e2 b
      change γ (algebraMap S' B'.B a * algebraMap B.B B'.B b) = a ⊗ₜ b
      rw [map_mul, h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hβ : Function.Bijective β := (RingEquiv.ofRingHom β.toRingHom γ e1 e3).bijective
  exact ⟨IsBaseChange.of_equiv (AlgEquiv.ofBijective β hβ).toLinearEquiv fun x => RingHom.congr_fun b1 x⟩

theorem quot (A : M.Rep₀ φ l N) (B : M.Rep φ l μ N) (α : A.B →+* B.B) (a1 : α.comp (algebraMap S _) = algebraMap S _)
    (a2 : M.Maps α A.Q B.Q) : Function.Surjective α ∧ RingHom.ker α = Ideal.span (Set.range fun k => A.fn (μ k)) := by
  set J := Ideal.span (Set.range fun k => A.fn (μ k)) with hJ
  have hle : J ≤ RingHom.ker α := by
    rw [hJ, Ideal.span_le, Set.range_subset_iff]
    exact fun k => (hM.rep_fn A a2 B.fits.1 B.fits.2.1 (μ k)).trans (B.fits.2.2 k)
  have hQ := maps_map (α := Ideal.Quotient.mk J) rfl A.Q
  have hF := hM.fits_map (hQ.nsmul N) A.fits
  obtain ⟨γ, ⟨g1, g2⟩, -⟩ := B.univ _ ((Ideal.Quotient.mk J).comp (algebraMap S A.B)) _ _ _ rfl ⟨hF.1, hF.2.1, fun k =>
    (map_lin hQ.1 (μ k) A.p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨k, rfl⟩))⟩
  let β : A.B ⧸ J →+* B.B := Ideal.Quotient.lift J α hle
  have e1 : β.comp γ = RingHom.id _ :=
    hM.rep_ext B (by rw [RingHom.comp_assoc, g1]; exact a1) (g2.comp (hQ.of_comp (β := β) a2)) (Maps.id _)
  have e2 : γ.comp α = Ideal.Quotient.mk J := hM.rep_ext A (by rw [RingHom.comp_assoc, a1, g1]) (a2.comp g2) hQ
  refine ⟨fun b => ?_, le_antisymm (fun f hf => ?_) hle⟩
  · obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (γ b)
    exact ⟨f, (congrArg β hf).trans (RingHom.congr_fun e1 b)⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← e2, RingHom.comp_apply, RingHom.mem_ker.1 hf, map_zero]

theorem exists_transition (B : M.Rep φ l μ N) (B' : M.Rep φ l' μ N) :
    ∃ e : Localization.Away (B.fn l') →ₐ[S] Localization.Away (B'.fn l),
      M.Maps e.toRingHom (M.map (algebraMap B.B _) rfl B.Q) (M.map (algebraMap B'.B _) rfl B'.Q) ∧
      ∀ a, e (algebraMap _ _ (B.fn a)) * algebraMap _ _ (B'.fn l) = algebraMap _ _ (B'.fn a) := by
  let ψ := algebraMap B'.B (Localization.Away (B'.fn l))
  obtain ⟨u, hu⟩ : IsUnit (ψ (B'.fn l)) := IsLocalization.Away.algebraMap_isUnit _
  have hQ := maps_map (α := ψ) rfl B'.Q
  have hF := hM.fits_map (hQ.nsmul N) B'.fits
  have hl (a) : lin (ψ.comp ((algebraMap S B'.B).comp φ)) a (u⁻¹ • (ψ ∘ B'.p)) = (u⁻¹ : _ˣ) * ψ (B'.fn a) := by
    rw [Units.smul_def, lin_smul, ← map_lin rfl]; rfl
  have hF' : M.Fits l μ (N • M.map ψ rfl B'.Q) (u⁻¹ • (ψ ∘ B'.p)) :=
    ⟨hM.has_smul hF.1 _, by rw [hl, ← hu, Units.inv_mul], fun k => by
      rw [hl, show B'.fn (μ k) = 0 from B'.fits.2.2 k, map_zero, mul_zero]⟩
  obtain ⟨α, ⟨a1, a2⟩, -⟩ := B.univ _ (ψ.comp (algebraMap S B'.B)) _ _ _ rfl hF'
  have a3 (a) : α (B.fn a) * ψ (B'.fn l) = ψ (B'.fn a) := by
    rw [(hM.rep_fn B a2 hF'.1 hF'.2.1 a).trans (hl a), ← hu, mul_right_comm, Units.inv_mul, one_mul]
  have a4 : IsUnit (α (B.fn l')) := IsUnit.of_mul_eq_one _ (by
    rw [a3, show B'.fn l' = 1 from B'.fits.2.1, map_one])
  let e : Localization.Away (B.fn l') →+* _ := IsLocalization.Away.lift (B.fn l') a4
  have he : e.comp (algebraMap B.B _) = α := IsLocalization.Away.lift_comp _ a4
  refine ⟨{ e with commutes' := fun r => ?_ }, (maps_map rfl B.Q).of_comp (β := e) (a2.congr he.symm), fun a => ?_⟩
  · rw [IsScalarTower.algebraMap_apply S B.B, IsScalarTower.algebraMap_apply S B'.B (Localization.Away _)]
    exact (RingHom.congr_fun he _).trans (RingHom.congr_fun a1 r)
  · exact (congrArg (· * ψ (B'.fn l)) (RingHom.congr_fun he (B.fn a))).trans (a3 a)

theorem eq_id (B : M.Rep φ l μ N) (f : B.B) (e : Localization.Away f →ₐ[S] Localization.Away f)
    (h : M.Maps e.toRingHom (M.map (algebraMap B.B _) rfl B.Q) (M.map (algebraMap B.B _) rfl B.Q)) : e = AlgHom.id _ _ := by
  have : e.toRingHom = RingHom.id _ := IsLocalization.ringHom_ext (Submonoid.powers f)
    (hM.rep_ext B (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]; exact RingHom.ext e.commutes)
      ((maps_map rfl B.Q).comp h) ((maps_map rfl B.Q).comp (Maps.id _)))
  exact AlgHom.ext (RingHom.congr_fun this)

end RepBasicAux

open RepBasicAux in
theorem repBasic_of (hM : M.IsModel g) : RepBasic M where
  nonempty _ _ _ _ h := nonempty hM h
  one B := one hM B
  cover m B B' α h hm a := by
    subst h
    exact cover hM m B B' α.toRingHom (RingHom.ext α.commutes) hm a
  base B B' _ _ _ _ h a := base hM B B' h a
  quot A B α a := quot hM A B α.toRingHom (RingHom.ext α.commutes) a
  overlap B B' := by
    obtain ⟨e, e1, e2⟩ := exists_transition hM B B'
    obtain ⟨e', e1', -⟩ := exists_transition hM B' B
    exact ⟨AlgEquiv.ofAlgHom e e' (eq_id hM B' _ _ (e1'.comp e1)) (eq_id hM B _ _ (e1.comp e1')), _, _,
      (maps_map rfl B.Q).comp e1, maps_map rfl B'.Q, e2⟩

end AbelianMotives.ClassicalResults₂.Cv
