import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Equations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.UnramifiedCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.PointGluing
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial Matrix FramedDeformation.PseudoRepRealisationStatements

noncomputable section
namespace FramedDeformation.PseudoRepRealisationAssembly

theorem mHom_map_pow {K Δ : Type} [CommRing K] [Group Δ] {m : ℕ} {t : Δ → Matrix (Fin m) (Fin m) K}
    (ht : FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom t) (h : Δ) : ∀ k : ℕ, t (h ^ k) = t h ^ k
  | 0 => by simp [ht.2]
  | k + 1 => by rw [pow_succ, ht.1, mHom_map_pow ht h k, pow_succ]

theorem aeval_mapM {R S : Type} [CommRing R] [CommRing S] {a : ℕ} (f : R →+* S)
    (M : Matrix (Fin a) (Fin a) R) (p : R[X]) : (aeval M p).map f = aeval (M.map f) (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, ← hp, ← hq]; exact Matrix.map_add _ (map_add f) _ _
  | monomial n c =>
    rw [aeval_monomial, Polynomial.map_monomial, aeval_monomial, ← RingHom.mapMatrix_apply, map_mul,
      map_pow, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp

theorem gx_map_ringHom {K L Δ : Type} [CommRing K] [CommRing L] [Group Δ] {m : ℕ} (f : K →+* L) (T : Δ → K)
    (h : Δ) (q : K[X]) (γ γ' : Fin m → Δ) (g : Δ) :
    (gx T h q γ γ' g).map f = gx (fun δ => f (T δ)) h (q.map f) γ γ' g := by
  ext j i; simp [gx, Matrix.map_apply, map_sum, Polynomial.coeff_map]

theorem tr_map {R S : Type} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S) (P : Matrix (Fin m) (Fin m) R) :
    (P.map f).trace = f P.trace := by simp [Matrix.trace, map_sum]

theorem map_adj {R S : Type} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S) (P : Matrix (Fin m) (Fin m) R) :
    (adjugate P).map f = adjugate (P.map f) := f.map_adjugate P

theorem ringHom_det_eq_det_map {R S : Type} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S) (P : Matrix (Fin m) (Fin m) R) :
    f P.det = (P.map f).det := f.map_det P

theorem matrix_map_smul_ringHom₈ {R S : Type} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S) (d : R)
    (P : Matrix (Fin m) (Fin m) R) : (d • P).map f = f d • P.map f := by ext; simp

theorem map_inj {R S : Type} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S) (hf : Function.Injective f)
    {P Q : Matrix (Fin m) (Fin m) R} (h : P.map f = Q.map f) : P = Q := by
  ext i j; exact hf (by simpa [Matrix.map_apply] using congrFun (congrFun h i) j)

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem mat_eq (hz : PtZero) {B : CompleteNoetherianLocalAlgebra E} (z : OPt B) (fd : FiniteDimensional ℚ_[l] E) (hd : IsDomain B.R)
    {g : B.R} (hg : g ≠ 0) {m : ℕ} {P Q : Matrix (Fin m) (Fin m) B.R}
    (h : ∀ w : Pt B, w g ≠ 0 → P.map (w : B.R →+* Ql l) = Q.map (w : B.R →+* Ql l)) : P = Q := by
  ext i j
  refine sub_eq_zero.1 (hz l E B z g _ fd hd hg fun w hw => ?_)
  have := congrFun (congrFun (h w hw) i) j
  simp only [Matrix.map_apply] at this
  simp only [map_sub]
  exact sub_eq_zero.2 this

theorem eq_of_forall_point_ne_zero_eq (hz : PtZero) {B : CompleteNoetherianLocalAlgebra E} (z : OPt B) (fd : FiniteDimensional ℚ_[l] E) (hd : IsDomain B.R)
    {g : B.R} (hg : g ≠ 0) {a b : B.R}
    (h : ∀ w : Pt B, w g ≠ 0 → (w : B.R →+* Ql l) a = (w : B.R →+* Ql l) b) : a = b :=
  sub_eq_zero.1 (hz l E B z g _ fd hd hg fun w hw => by
    have := h w hw; simp only [map_sub]; exact sub_eq_zero.2 this)

theorem spanAlgebraMapPow_anti₃ (ϖ : OE E) (A : Type) [CommRing A] [Algebra (OE E) A] {K M : ℕ} (h : K ≤ M) :
    FramedDeformation.spanAlgebraMapPow ϖ M A ≤ FramedDeformation.spanAlgebraMapPow ϖ K A :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)

end FramedDeformation.PseudoRepRealisationAssembly

namespace FramedDeformation.PseudoRepRealisationAssembly
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem seed (hR : EigenProductRankOne) (hC : InvertiblePairingChoice) (hP : PtId) {m : ℕ} {Δ : Type} [Group Δ]
    {s : Δ → Matrix (Fin m) (Fin m) (OE E)} (hs : FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom s) (hsp : FramedDeformation.GlobalPatchedRing.Spans s) (h : Δ)
    (μ : Fin m → OE E) (hμ : Function.Injective μ) (hch : (s h).charpoly = ∏ i, (X - C (μ i)))
    (i₀ : Fin m) (qs : (OE E)[X]) (hqs : qs = ∏ i ∈ Finset.univ.erase i₀, (X - C (μ i))) :
    ∃ (γ γ' : Fin m → Δ) (V : Matrix (Fin m) (Fin m) (OE E)),
      (∀ g, V * adjugate (gt s h qs γ γ' 1) * gt s h qs γ γ' g * adjugate V =
        (V.det * (gt s h qs γ γ' 1).det) • s g) ∧ V.det * (gt s h qs γ γ' 1).det ≠ 0 := by
  set ι : OE E →+* Ql l := (OE E).subtype
  have hιi : Function.Injective ι := Subtype.val_injective
  have hA : ((s h).map ι).charpoly = ∏ i, (X - C (ι (μ i))) := by
    rw [Matrix.charpoly_map, hch, Polynomial.map_prod]; simp
  obtain ⟨x, u, hx, hu, hxu⟩ := hR (Ql l) m ((s h).map ι) (fun i => ι (μ i)) i₀ (hιi.comp hμ) hA
  have hqsm : qs.map ι = ∏ i ∈ Finset.univ.erase i₀, (X - C (ι (μ i))) := by
    rw [hqs, Polynomial.map_prod]; simp
  have hEs : (aeval (s h) qs).map ι = vecMulVec x u := by rw [aeval_mapM, hqsm]; exact hxu
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hu
  let y₀ : Fin m → OE E := fun a => aeval (s h) qs a b
  have hy : x = (u b)⁻¹ • (fun a => ι (y₀ a)) := by
    funext a
    have := congrFun (congrFun hEs a) b
    simp only [Matrix.map_apply, vecMulVec_apply] at this
    simp only [y₀, this, Pi.smul_apply, smul_eq_mul]
    have hb' : u b ≠ 0 := hb
    field_simp
  obtain ⟨γ, γ', hdet⟩ := hC l E m Δ s x u hsp hx hu
  let t : Δ → Matrix (Fin m) (Fin m) (Ql l) := fun δ => (s δ).map ι
  have ht : FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom t := ⟨fun a b => by simp [t, hs.1 a b, Matrix.map_mul], by simp [t, hs.2]⟩
  have hdeg : (qs.map ι).natDegree < m := by
    rw [hqsm, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have := i₀.2; omega
  have hae : aeval (t h) (qs.map ι) = vecMulVec ((u b)⁻¹ • fun a => ι (y₀ a)) u := by
    rw [← hy, ← hEs, aeval_mapM]
  obtain ⟨-, -, h3, h4, h5⟩ := hP (Ql l) m Δ t h (qs.map ι) γ γ' (fun a => ι (y₀ a)) u (u b)⁻¹ ht hdeg hae
  have hgt : ∀ g, gt t h (qs.map ι) γ γ' g = (gt s h qs γ γ' g).map ι := by
    intro g; simp only [gt, gx_map_ringHom, t, tr_map]
  have hvm : vm t γ (fun a => ι (y₀ a)) = (vm s γ y₀).map ι := by
    ext a i; simp [vm, t, Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply]
  have hG1 : (gt s h qs γ γ' 1).det ≠ 0 := by
    intro h0
    apply hdet
    have e5 := h5 1
    rw [hgt, ← hy] at e5
    have : (Matrix.of fun j i => ((s (γ' j)).map ((↑) : OE E → Ql l) * (s (γ i)).map ((↑) : OE E → Ql l) *
        vecMulVec x u).trace) = (gt s h qs γ γ' 1).map ι := by
      rw [e5]; ext j i; simp [t, hs.2]; rfl
    rw [this, ← ringHom_det_eq_det_map, h0, map_zero]
  obtain ⟨r, hr⟩ := h4
  have hV : (vm s γ y₀).det ≠ 0 := by
    intro h0; apply hG1; apply hιi
    rw [ringHom_det_eq_det_map, ← hgt, hr, hvm, ← ringHom_det_eq_det_map, h0]; simp
  refine ⟨γ, γ', vm s γ y₀, fun g => ?_, mul_ne_zero hV hG1⟩
  apply map_inj ι hιi
  have := h3 g
  rw [hgt, hgt, hvm] at this
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_adj, map_adj, matrix_map_smul_ringHom₈, map_mul, ringHom_det_eq_det_map, ringHom_det_eq_det_map]
  exact this

end FramedDeformation.PseudoRepRealisationAssembly

namespace FramedDeformation.PseudoRepRealisationAssembly

theorem representability_of_parts (hz : PtZero) (hv : Val) (hR : EigenProductRankOne) (hQ : HankelHenselCharpolyQuotient) (hC : InvertiblePairingChoice) (hP : PtId) (hG : Glue) :
    FramedDeformation.GlobalPatchedRing.RepOne := by
  intro l _ E m ϖ Δ _ s fd hϖ hm hs hsp hreg
  obtain ⟨h, μ, hμ, hch⟩ := hreg
  let i₀ : Fin m := ⟨0, hm⟩
  set qs : (OE E)[X] := ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (μ i)) with hqs
  obtain ⟨γ, γ', V, hV3, hVd⟩ := seed hR hC hP hs hsp h μ hμ hch i₀ qs hqs
  obtain ⟨hϖ0, hval⟩ := hv l E ϖ fd hϖ
  obtain ⟨f, v, hvu, hfv⟩ := hval _ hVd
  obtain ⟨c₁, hc₁⟩ := hQ l E m ϖ (s h) μ i₀ fd hϖ hm hμ hch
  refine ⟨c₁ + f + 1, fun B z Xf g M hM hd hg hX hpts => ?_⟩
  obtain ⟨q, hqd, hqz, hqc, hqp⟩ := hc₁ B z (fun k => Xf (h ^ k)) M (by omega) hd (fun k => by
    rw [← mHom_map_pow hs h k]; exact hX _)
  rw [← hqs] at hqz hqc
  let G : Δ → Matrix (Fin m) (Fin m) B.R := fun δ => gx Xf h q γ γ' δ
  have hGw : ∀ (w : Pt B) (t : Δ → Matrix (Fin m) (Fin m) (Ql l)), (∀ γ, (t γ).trace = w (Xf γ)) →
      ∀ δ, (G δ).map (w : B.R →+* Ql l) = gt t h (q.map (w : B.R →+* Ql l)) γ γ' δ := by
    intro w t htr δ
    have e : (fun δ => (t δ).trace) = fun δ => (w : B.R →+* Ql l) (Xf δ) := funext fun δ => htr δ
    show (gx Xf h q γ γ' δ).map (w : B.R →+* Ql l) = gx (fun δ => (t δ).trace) h _ γ γ' δ
    rw [gx_map_ringHom, e]
  have hpt : ∀ w : Pt B, w g ≠ 0 → ∃ t : Δ → Matrix (Fin m) (Fin m) (Ql l), FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom t ∧
      (∀ γ, (t γ).trace = w (Xf γ)) ∧ ∃ x u : Fin m → Ql l,
        aeval (t h) (q.map (w : B.R →+* Ql l)) = vecMulVec ((1 : Ql l) • x) u := by
    intro w hw
    obtain ⟨t, ht, htr⟩ := hpts w hw
    obtain ⟨x, u, hxu⟩ := hqp w (t h) (fun k => by rw [← mHom_map_pow ht h k]; exact htr _)
    exact ⟨t, ht, htr, x, u, by rw [one_smul]; exact hxu⟩
  have hdeg : ∀ w : Pt B, (q.map (w : B.R →+* Ql l)).natDegree < m := fun w =>
    lt_of_le_of_lt Polynomial.natDegree_map_le hqd
  have I1 : ∀ a b, G a * adjugate (G 1) * G b = (G 1).det • G (a * b) := by
    intro a b
    refine mat_eq hz z fd hd hg fun w hw => ?_
    obtain ⟨t, ht, htr, x, u, hxu⟩ := hpt w hw
    have := (hP (Ql l) m Δ t h _ γ γ' x u 1 ht (hdeg w) hxu).1 a b
    simp only [Matrix.map_mul, map_adj, matrix_map_smul_ringHom₈, ringHom_det_eq_det_map, hGw w t htr]
    exact this
  have I2 : ∀ a, (adjugate (G 1) * G a).trace = (G 1).det * Xf a := by
    intro a
    refine eq_of_forall_point_ne_zero_eq hz z fd hd hg fun w hw => ?_
    obtain ⟨t, ht, htr, x, u, hxu⟩ := hpt w hw
    have := (hP (Ql l) m Δ t h _ γ γ' x u 1 ht (hdeg w) hxu).2.1 a
    rw [← tr_map, map_mul, ringHom_det_eq_det_map, Matrix.map_mul, map_adj]
    simp only [hGw w t htr]
    rw [this, htr]; rfl
  have Iz : ∀ δ, (G δ).map z = gt s h qs γ γ' δ := by
    intro δ
    have e : (fun δ => (z : B.R →+* OE E) (Xf δ)) = fun δ => (s δ).trace := funext fun δ => (hX δ).1
    show (G δ).map (z : B.R →+* OE E) = _
    simp only [G, gt]
    rw [gx_map_ringHom, e, hqz]
  have Ic : ∀ δ, FramedDeformation.GlobalPatchedRing.Cng (algebraMap _ B.R ϖ ^ (M - c₁)) (G δ)
      ((gt s h qs γ γ' δ).map (algebraMap _ _)) := by
    intro δ j i
    have e1 : ∀ k, Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ (M - c₁) B.R) (q.coeff k) =
        Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ (M - c₁) B.R) (algebraMap _ _ (qs.coeff k)) := fun k =>
      Ideal.Quotient.eq.2 (hqc k)
    have e2 : ∀ δ, Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ (M - c₁) B.R) (Xf δ) =
        Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ (M - c₁) B.R) (algebraMap _ _ (s δ).trace) := fun δ =>
      Ideal.Quotient.eq.2 (spanAlgebraMapPow_anti₃ ϖ B.R (Nat.sub_le M c₁) (hX δ).2)
    have : G δ j i - (gt s h qs γ γ' δ).map (algebraMap _ _) j i ∈ FramedDeformation.spanAlgebraMapPow ϖ (M - c₁) B.R := by
      rw [← Ideal.Quotient.eq]
      simp only [G, gt, gx, Matrix.of_apply, Matrix.map_apply, map_sum, map_mul, e1, e2]
    exact Ideal.mem_span_singleton.1 this
  obtain ⟨ρ, hρ, hρ'⟩ := hG l E m ϖ Δ s B z Xf G (gt s h qs γ γ') V (M - c₁) f v fd hϖ hϖ0 hd hs
    (by omega) hvu I1 I2 Iz Ic hV3 hfv
  exact ⟨ρ, hρ, fun δ => ⟨(hρ' δ).1, (hρ' δ).2.1, fun i j =>
    dvd_trans (pow_dvd_pow _ (by omega)) ((hρ' δ).2.2 i j)⟩⟩

end FramedDeformation.PseudoRepRealisationAssembly
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial Matrix FramedDeformation.PseudoRepRealisationStatements

noncomputable section
namespace FramedDeformation.PseudoRepAdjugateGluing

theorem m_adj {R S : Type} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S) (P : Matrix (Fin m) (Fin m) R) :
    (adjugate P).map f = adjugate (P.map f) := f.map_adjugate P

theorem apply_det_eq_det_map {R S : Type} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S) (P : Matrix (Fin m) (Fin m) R) :
    f P.det = (P.map f).det := f.map_det P

theorem nmul {K : Type} [CommRing K] {m : ℕ} (Vb G1 A Bm GG : Matrix (Fin m) (Fin m) K)
    (h : A * adjugate G1 * Bm = G1.det • GG) :
    (Vb * adjugate G1 * A * adjugate Vb) * (Vb * adjugate G1 * Bm * adjugate Vb) =
      (Vb.det * G1.det) • (Vb * adjugate G1 * GG * adjugate Vb) := by
  have e : Vb * adjugate G1 * A * adjugate Vb * (Vb * adjugate G1 * Bm * adjugate Vb) =
      Vb.det • (Vb * adjugate G1 * (A * adjugate G1 * Bm) * adjugate Vb) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (adjugate Vb) Vb, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    simp only [Matrix.mul_smul]
  rw [e, h]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]

theorem ntr {K : Type} [CommRing K] {m : ℕ} (Vb G1 A : Matrix (Fin m) (Fin m) K) :
    (Vb * adjugate G1 * A * adjugate Vb).trace = Vb.det * (adjugate G1 * A).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem none' {K : Type} [CommRing K] {m : ℕ} (Vb G1 : Matrix (Fin m) (Fin m) K) :
    Vb * adjugate G1 * G1 * adjugate Vb = (Vb.det * G1.det) • 1 := by
  rw [Matrix.mul_assoc Vb, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_adjugate,
    smul_smul, mul_comm]

theorem cancel {K : Type} [CommRing K] [IsDomain K] {m : ℕ} {D : K} (hD : D ≠ 0)
    {P Q : Matrix (Fin m) (Fin m) K} (h : D • P = D • Q) : P = Q := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hD this


variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem glue : Glue := by
  intro l _ E m ϖ Δ _ s B z X G Gs V K f v fd hϖ hϖ0 hd hs hfK hv I1 I2 Iz Ic h3 hdv
  set a := algebraMap (OE E) B.R with ha
  set π := a ϖ with hπ
  set Vb := V.map a with hVb
  set N : Δ → Matrix (Fin m) (Fin m) B.R := fun g => Vb * adjugate (G 1) * G g * adjugate Vb with hN
  set D := Vb.det * (G 1).det with hDdef
  have hNm : ∀ g g', N g * N g' = D • N (g * g') := fun g g' =>
    nmul Vb (G 1) (G g) (G g') (G (g * g')) (I1 g g')
  have hNt : ∀ g, (N g).trace = D * X g := fun g => by
    simp only [hN]; rw [ntr, I2, mul_assoc]
  have hN1 : N 1 = D • 1 := by simp only [hN]; rw [none']
  have zr : ∀ r : B.R, (z : B.R →+* OE E) r = z r := fun _ => rfl
  have hza : ∀ o, z (a o) = o := fun o => AlgHom.commutes z o
  have hVz : Vb.map (z : B.R →+* OE E) = V := by ext i j; simp [hVb, hza]
  have Iz' : ∀ g, (G g).map (z : B.R →+* OE E) = Gs g := Iz
  have hNz : ∀ g, (N g).map (z : B.R →+* OE E) = (ϖ ^ f * v) • s g := by
    intro g
    simp only [hN, Matrix.map_mul, m_adj, Iz', hVz]
    rw [h3, hdv]
  have hDz : z D = ϖ ^ f * v := by
    rw [← zr, hDdef, map_mul, apply_det_eq_det_map, apply_det_eq_det_map, hVz, Iz', hdv]
  have hGq : ∀ g, (G g).map (Ideal.Quotient.mk (Ideal.span {π ^ K})) =
      (Gs g).map ((Ideal.Quotient.mk (Ideal.span {π ^ K})).comp a) := fun g => by
    ext i j
    simp only [Matrix.map_apply, RingHom.comp_apply]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (Ic g i j))
  have hVq : Vb.map (Ideal.Quotient.mk (Ideal.span {π ^ K})) =
      V.map ((Ideal.Quotient.mk (Ideal.span {π ^ K})).comp a) := by
    ext i j; simp [hVb]
  have hNd : ∀ g i j, π ^ K ∣ N g i j - a (ϖ ^ f * v) * a (s g i j) := by
    intro g i j
    apply Ideal.mem_span_singleton.1
    rw [← Ideal.Quotient.eq]
    have hq : (N g).map (Ideal.Quotient.mk (Ideal.span {π ^ K})) =
        ((ϖ ^ f * v) • s g).map ((Ideal.Quotient.mk (Ideal.span {π ^ K})).comp a) := by
      simp only [hN, Matrix.map_mul, m_adj, hGq, hVq]
      rw [← m_adj, ← m_adj, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, h3, hdv]
    have := congrFun (congrFun hq i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, RingHom.comp_apply] at this
    rw [this, map_mul, map_mul]
  have hDd : π ^ K ∣ D - a (ϖ ^ f * v) := by
    apply Ideal.mem_span_singleton.1
    rw [← Ideal.Quotient.eq, hDdef, map_mul, apply_det_eq_det_map, apply_det_eq_det_map, hVq, hGq, ← apply_det_eq_det_map, ← apply_det_eq_det_map, ← map_mul, hdv]
    rfl
  have hπ0 : π ≠ 0 := by
    intro h0; apply hϖ0; have := congrArg z h0; rwa [hπ, hza, map_zero] at this
  have hπm : π ∈ maximalIdeal B.R := B.lam ϖ hϖ.1
  have hKe : π ^ K = π ^ f * π ^ (K - f) := by rw [← pow_add, Nat.add_sub_cancel' hfK.le]
  choose Z hZ using hNd
  obtain ⟨y, hy⟩ := hDd
  obtain ⟨U, hU⟩ : ∃ U, U = a v + π ^ (K - f) * y := ⟨_, rfl⟩
  have hDU : D = π ^ f * U := by
    rw [hU]; rw [hKe, map_mul, map_pow] at hy
    linear_combination hy
  have hUu : IsUnit U := by
    by_contra hn
    have hUm : U ∈ maximalIdeal B.R := (IsLocalRing.mem_maximalIdeal _).2 hn
    have hsub : a v ∈ maximalIdeal B.R := by
      have : a v = U - π ^ (K - f) * y := by rw [hU]; ring
      rw [this]
      exact sub_mem hUm (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπm _ (by omega)))
    exact (IsLocalRing.mem_maximalIdeal _).1 hsub (hv.map a)
  set Ui := (↑hUu.unit⁻¹ : B.R) with hUi
  have hUi1 : Ui * U = 1 := hUu.val_inv_mul
  let ρ : Δ → Matrix (Fin m) (Fin m) B.R := fun g => Matrix.of fun i j =>
    Ui * (a v * a (s g i j) + π ^ (K - f) * Z g i j)
  have hD0 : D ≠ 0 := by rw [hDU]; exact mul_ne_zero (pow_ne_zero _ hπ0) hUu.ne_zero
  have hρN : ∀ g, D • ρ g = N g := by
    intro g; ext i j
    simp only [ρ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have := hZ g i j
    rw [map_mul, map_pow, hKe] at this
    rw [hDU]
    linear_combination (-1 : B.R) * this + (π ^ f * (a v * a (s g i j) + π ^ (K - f) * Z g i j)) * hUi1
  refine ⟨ρ, ⟨fun g g' => ?_, ?_⟩, fun g => ⟨?_, ?_, fun i j => ?_⟩⟩
  · apply cancel hD0; apply cancel hD0
    rw [hρN, ← hNm, ← hρN g, ← hρN g', Matrix.smul_mul, Matrix.mul_smul]
  · apply cancel hD0; rw [hρN, hN1]
  · have e1 : (D • ρ g).map (z : B.R →+* OE E) = z D • (ρ g).map (z : B.R →+* OE E) := by ext; simp
    rw [hρN, hNz, hDz] at e1
    exact (cancel (mul_ne_zero (pow_ne_zero _ hϖ0) hv.ne_zero) e1).symm
  · apply mul_left_cancel₀ hD0
    rw [← hNt, ← hρN, Matrix.trace_smul, smul_eq_mul]
  · refine ⟨Ui * (Z g i j - y * a (s g i j)), ?_⟩
    simp only [ρ, Matrix.of_apply, Matrix.map_apply]
    linear_combination (a (s g i j)) * hUi1 - (Ui * a (s g i j)) * hU

end FramedDeformation.PseudoRepAdjugateGluing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial Matrix

noncomputable section
namespace FramedDeformation.PseudoRepRealisationStatements

theorem val_holds : Val := fun l _ E ϖ fd h => by
  have h0 : ϖ ≠ 0 := fun e => by
    have := h.2 _ norm_natCast_coefficientRing_lt_one
    rw [e, zero_dvd_iff] at this
    exact l_ne (l := l) (by simpa using congrArg ((↑) : OE E → Ql l) this)
  refine ⟨h0, fun d hd => ?_⟩
  have := noethO fd
  have nu : ¬ IsUnit ϖ := fun u => (mem_maximalIdeal _).1 (mem_lam.2 h.1) u
  obtain ⟨f, v, hv, e⟩ := WfDvdMonoid.max_power_factor' hd nu
  refine ⟨f, v, ?_, e⟩
  by_contra hu
  exact hv (h.2 v (mem_lam.1 ((mem_maximalIdeal _).2 hu)))

theorem exists_diagonalise_of_injective_eigenvalues {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (μ : Fin m → K)
    (hμ : Function.Injective μ) (h : A.charpoly = ∏ i, (X - C (μ i))) :
    ∃ P : Matrix (Fin m) (Fin m) K, IsUnit P ∧ A * P = P * diagonal μ := by
  have ev : ∀ i, Module.End.HasEigenvalue (toLin' A) (μ i) := fun i => by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', h, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  choose v hv using fun i => (ev i).exists_hasEigenvector
  have li := Module.End.eigenvectors_linearIndependent' (toLin' A) μ hμ v hv
  refine ⟨(Matrix.of v)ᵀ, Matrix.linearIndependent_cols_iff_isUnit.1 li, ?_⟩
  ext a i
  have := congrFun (hv i).apply_eq_smul a
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

theorem eigenProductRankOne_holds : EigenProductRankOne := fun K _ m A μ j₀ hμ h => by
  obtain ⟨P, hP, e⟩ := exists_diagonalise_of_injective_eigenvalues A μ hμ h
  obtain ⟨u, rfl⟩ := hP
  set q : K[X] := ∏ i ∈ Finset.univ.erase j₀, (X - C (μ i))
  have eA : A = u.val * diagonal μ * u⁻¹.val := by rw [← e, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have pw : ∀ n : ℕ, A ^ n = u.val * diagonal μ ^ n * u⁻¹.val := fun n => by rw [eA, Units.conj_pow]
  have ae : ∀ p : K[X], aeval A p = u.val * diagonal (fun i => p.eval (μ i)) * u⁻¹.val := fun p => by
    induction p using Polynomial.induction_on' with
    | add p p' h1 h2 => rw [map_add, h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]; simp
    | monomial n a =>
      rw [aeval_monomial, pw, diagonal_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 3
      funext i
      simp
  have c0 : q.eval (μ j₀) ≠ 0 := by
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by
      simpa [sub_eq_zero] using fun e => (Finset.mem_erase.1 hi).1 (hμ e).symm
  have c1 : ∀ i, i ≠ j₀ → q.eval (μ i) = 0 := fun i hi => by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩) (by simp)
  refine ⟨fun a => u.val a j₀ * q.eval (μ j₀), fun b => u⁻¹.val j₀ b, fun z => ?_, fun z => ?_, ?_⟩
  · have : (u⁻¹.val * u.val) j₀ j₀ = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun a _ => by rw [(mul_eq_zero.1 (congrFun z a)).resolve_right c0, mul_zero]
    simp at this
  · have : (u⁻¹.val * u.val) j₀ j₀ = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun a _ => by rw [show u⁻¹.val j₀ a = 0 from congrFun z a, zero_mul]
    simp at this
  · rw [ae]
    ext a b
    rw [Matrix.mul_apply, vecMulVec_apply, Finset.sum_eq_single j₀ (fun i _ hi => by
      rw [Matrix.mul_diagonal, c1 i hi]; simp) (by simp), Matrix.mul_diagonal]

theorem orb {K Δ : Type} [Field K] {m : ℕ} (t : Δ → Matrix (Fin m) (Fin m) K)
    (h : Submodule.span K (Set.range t) = ⊤) {x : Fin m → K} (hx : x ≠ 0) :
    ∃ γ : Fin m → Δ, IsUnit (Matrix.of fun i => t (γ i) *ᵥ x) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  let φ : Matrix (Fin m) (Fin m) K →ₗ[K] (Fin m → K) :=
    { toFun := fun Y => Y *ᵥ x, map_add' := fun _ _ => Matrix.add_mulVec _ _ _,
      map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
  have su : Function.Surjective φ := fun y => ⟨vecMulVec y (Pi.single a (x a)⁻¹), by
    change vecMulVec _ _ *ᵥ x = y
    rw [vecMulVec_mulVec, single_dotProduct, inv_mul_cancel₀ ha]; simp⟩
  have sp : Submodule.span K (Set.range fun γ => t γ *ᵥ x) = ⊤ := by
    have := congrArg (Submodule.map φ) h
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.2 su] at this
  obtain ⟨f, hf, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range fun γ => t γ *ᵥ x)
  have e : Module.finrank K (Submodule.span K (Set.range fun γ => t γ *ᵥ x)) = m := by rw [sp]; simp
  choose γ hγ using hf
  refine ⟨fun i => γ (i.cast e.symm), Matrix.linearIndependent_rows_iff_isUnit.1 ?_⟩
  have := li.comp (Fin.cast e.symm) (Fin.cast_injective _)
  have e2 : (Matrix.of fun i => t (γ (i.cast e.symm)) *ᵥ x).row = f ∘ Fin.cast e.symm := funext fun i => hγ _
  rw [e2]; exact this

theorem invertiblePairingChoice_holds : InvertiblePairingChoice := fun l _ E m Δ _ s x u hs hx hu => by
  let t : Δ → Matrix (Fin m) (Fin m) (Ql l) := fun γ => (s γ).map ((↑) : OE E → Ql l)
  obtain ⟨γ, h1⟩ := orb t hs hx
  obtain ⟨γ', h2⟩ := orb (fun γ => (t γ)ᵀ) (by
    have := congrArg (Submodule.map (Matrix.transposeLinearEquiv (Fin m) (Fin m) (Ql l) (Ql l)).toLinearMap) hs
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this) hu
  refine ⟨γ, γ', ?_⟩
  have e : (Matrix.of fun j i => (t (γ' j) * t (γ i) * vecMulVec x u).trace) =
      (Matrix.of fun j => (t (γ' j))ᵀ *ᵥ u) * (Matrix.of fun i => t (γ i) *ᵥ x)ᵀ := by
    ext j i
    rw [Matrix.of_apply, mul_vecMulVec, trace_vecMulVec, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose]
    rfl
  rw [e, det_mul, det_transpose]
  exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 h2).ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 h1).ne_zero
end FramedDeformation.PseudoRepRealisationStatements
end
end
section

namespace FramedDeformation.PseudoRepRealisation

theorem repOne_of_charpolyRootQuotient (hQ : FramedDeformation.PseudoRepRealisationStatements.HankelHenselCharpolyQuotient) : FramedDeformation.GlobalPatchedRing.RepOne :=
  FramedDeformation.PseudoRepRealisationAssembly.representability_of_parts FramedDeformation.PseudoRepZeroAtPoints.ptZero FramedDeformation.PseudoRepRealisationStatements.val_holds FramedDeformation.PseudoRepRealisationStatements.eigenProductRankOne_holds hQ FramedDeformation.PseudoRepRealisationStatements.invertiblePairingChoice_holds
    FramedDeformation.PseudoRepIdentityAtPoints.ptId FramedDeformation.PseudoRepAdjugateGluing.glue

end FramedDeformation.PseudoRepRealisation

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial Matrix FramedDeformation.PseudoRepRealisationStatements FramedDeformation.HankelCharpolyStatements

noncomputable section
namespace FramedDeformation.CharpolyRootQuotientProof
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma evCong {B : Type} [CommRing B] [Algebra (OE E) B] (I : Ideal B) (χ : B[X]) (χ₀ : (OE E)[X])
    (h : χ.map (Ideal.Quotient.mk I) = χ₀.map ((Ideal.Quotient.mk I).comp (algebraMap (OE E) B)))
    (b₀ : OE E) : χ.eval (algebraMap _ B b₀) - algebraMap _ B (χ₀.eval b₀) ∈ I := by
  rw [← Ideal.Quotient.eq, ← Polynomial.eval₂_hom (Ideal.Quotient.mk I) (algebraMap _ B b₀),
    ← Polynomial.eval_map, h, Polynomial.eval_map]
  exact Polynomial.eval₂_hom ((Ideal.Quotient.mk I).comp (algebraMap (OE E) B)) b₀

lemma mapCong {B : Type} [CommRing B] [Algebra (OE E) B] (I : Ideal B) (χ : B[X]) (χ₀ : (OE E)[X])
    (h : ∀ k, χ.coeff k - algebraMap _ _ (χ₀.coeff k) ∈ I) :
    χ.map (Ideal.Quotient.mk I) = χ₀.map ((Ideal.Quotient.mk I).comp (algebraMap (OE E) B)) := by
  ext k; simp only [coeff_map, RingHom.comp_apply]; exact Ideal.Quotient.eq.2 (h k)

lemma powIdeal_antitone {B : Type} [CommRing B] [Algebra (OE E) B] (ϖ : OE E) {a b : ℕ} (h : b ≤ a) :
    spanAlgebraMapPow ϖ a B ≤ spanAlgebraMapPow ϖ b B :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)

lemma unitAdd {B : Type} [CommRing B] [IsLocalRing B] {a b : B} (ha : IsUnit a) (hb : b ∈ maximalIdeal B) :
    IsUnit (a + b) := by
  by_contra h
  have h1 : a + b ∈ maximalIdeal B := h
  have : a ∈ maximalIdeal B := by simpa using sub_mem h1 hb
  exact this ha

lemma prodSplit {R : Type} [CommRing R] {m : ℕ} (μ : Fin m → R) (i₀ : Fin m) :
    ∏ i, (X - C (μ i)) = (X - C (μ i₀)) * ∏ i ∈ Finset.univ.erase i₀, (X - C (μ i)) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)).symm

lemma divSplit {R : Type} [CommRing R] {m : ℕ} (μ : Fin m → R) (i₀ : Fin m) :
    (∏ i, (X - C (μ i))) /ₘ (X - C (μ i₀)) = ∏ i ∈ Finset.univ.erase i₀, (X - C (μ i)) := by
  rw [prodSplit μ i₀, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]

lemma evMap {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (χ : R[X]) (x : R) : (χ.map (f : R →+* S)).eval (f x) = f (χ.eval x) := by
  rw [eval_map]; exact eval₂_hom (f : R →+* S) x

lemma rootProd {R : Type} [CommRing R] [IsDomain R] {m : ℕ} (μ : Fin m → R) (x : R)
    (h : (∏ i, (X - C (μ i))).eval x = 0) : ∃ j, x = μ j := by
  rw [eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨j, -, hj⟩ := h
  exact ⟨j, by simpa [sub_eq_zero] using hj⟩

set_option maxHeartbeats 800000 in
theorem charpolyRootQuotient_of_hk_spl_hs_rk1_val (hHk : HankelCharpolyFromTraces) (hSpl : Spl) (hHs : HenselUniformiserPower) (hRk : EigenProductRankOne) (hV : Val) : HankelHenselCharpolyQuotient := by
  intro l _ E m ϖ A₀ μ i₀ fd hϖ hm hμ hA₀
  obtain ⟨hϖ0, hfac⟩ := hV l E ϖ fd hϖ
  set P₀ : (OE E)[X] := ∏ i ∈ Finset.univ.erase i₀, (X - C (μ i)) with hP₀
  have hd0 : P₀.eval (μ i₀) ≠ 0 := by
    rw [hP₀, eval_prod, Finset.prod_ne_zero_iff]
    intro i hi; simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hi) (hμ h).symm)
  obtain ⟨e, v, hv, hev⟩ := hfac _ hd0
  obtain ⟨c₁, hc₁⟩ := hHk l E m ϖ A₀ μ fd hϖ hm hμ hA₀
  refine ⟨c₁ + 2 * e + 1, fun B z p M hM hBd hp => ?_⟩
  obtain ⟨χ, hχm, hχd, hχz, hχc, hχw⟩ := hc₁ B z p M (by omega) hBd hp
  have hϖm : algebraMap (OE E) B.R ϖ ∈ maximalIdeal B.R := B.lam ϖ hϖ.1
  have hsplit : A₀.charpoly = (X - C (μ i₀)) * P₀ := by rw [hA₀, prodSplit μ i₀]
  have hder0 : A₀.charpoly.derivative.eval (μ i₀) = P₀.eval (μ i₀) := by
    rw [hsplit, derivative_mul]; simp
  have hroot0 : A₀.charpoly.eval (μ i₀) = 0 := by rw [hsplit]; simp
  set I := spanAlgebraMapPow ϖ (M - c₁) B.R with hI
  have hmapI := mapCong I χ A₀.charpoly hχc
  have hev1 := evCong I χ A₀.charpoly hmapI (μ i₀)
  rw [hroot0, map_zero, sub_zero] at hev1
  have hder1 := evCong I χ.derivative A₀.charpoly.derivative
    (by rw [← derivative_map, hmapI, derivative_map]) (μ i₀)
  rw [hder0, hev] at hder1
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hder1
  have hMe : M - c₁ = e + (M - c₁ - e) := by omega
  set u := algebraMap (OE E) B.R v + s * algebraMap (OE E) B.R ϖ ^ (M - c₁ - e) with hu
  have huu : IsUnit u := unitAdd (hv.map _) (Ideal.mul_mem_left _ _
    (Ideal.pow_mem_of_mem _ hϖm _ (by omega)))
  have hder2 : χ.derivative.eval (algebraMap _ B.R (μ i₀)) = algebraMap _ B.R ϖ ^ e * u := by
    have h2 := hs
    rw [hMe, pow_add, map_mul, map_pow] at h2
    rw [hu]; linear_combination -h2
  obtain ⟨τ, hτ, hττ⟩ := hHs l E ϖ B χ (algebraMap _ B.R (μ i₀)) u e (M - c₁) fd hϖ hBd huu (by omega)
    hev1 hder2
  have hmon : (X - C τ).Monic := monic_X_sub_C τ
  have hzroot : A₀.charpoly.eval (z τ) = 0 := by rw [← hχz, evMap, hτ.eq_zero, map_zero]
  obtain ⟨j, hj⟩ := rootProd μ (z τ) (by rw [← hA₀]; exact hzroot)
  have hτμ : z τ = μ i₀ := by
    by_contra hne
    have hji : j ≠ i₀ := fun h => hne (h ▸ hj)
    obtain ⟨r, hr⟩ : ∃ r, M - c₁ - e = e + 1 + r := ⟨M - c₁ - e - (e + 1), by omega⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hττ
    rw [hr] at ht
    have hz1 : z t * ϖ ^ (e + 1 + r) = μ j - μ i₀ := by
      have := congrArg z ht
      simpa [map_mul, map_pow, AlgHom.commutes, hj] using this
    have hdv : (μ i₀ - μ j) ∣ P₀.eval (μ i₀) := by
      rw [hP₀, eval_prod]
      have := Finset.dvd_prod_of_mem (fun i => eval (μ i₀) (X - C (μ i)))
        (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
      simpa using this
    have h3 : ϖ ^ (e + 1) ∣ μ i₀ - μ j :=
      ⟨-(z t * ϖ ^ r), by rw [show μ i₀ - μ j = -(z t * ϖ ^ (e + 1 + r)) by rw [hz1]; ring, pow_add]; ring⟩
    have h4 : ϖ ^ e * ϖ ∣ ϖ ^ e * v := by rw [← pow_succ, ← hev]; exact h3.trans hdv
    have h5 : ϖ ∣ v := (mul_dvd_mul_iff_left (pow_ne_zero e hϖ0)).1 h4
    have h6 : IsUnit ϖ := isUnit_of_dvd_unit h5 hv
    exact ((IsLocalRing.mem_maximalIdeal _).1 hϖm) (h6.map _)
  refine ⟨χ /ₘ (X - C τ), ?_, ?_, ?_, ?_⟩
  · rw [natDegree_divByMonic _ hmon, hχd, natDegree_X_sub_C]; omega
  · rw [map_divByMonic _ hmon, hχz, Polynomial.map_sub, map_X, map_C,
      show (z : B.R →+* OE E) τ = μ i₀ from hτμ, hA₀, divSplit]
  · intro k
    set I' := spanAlgebraMapPow ϖ (M - (c₁ + 2 * e + 1)) B.R
    have hI'1 : I ≤ I' := powIdeal_antitone ϖ (by omega)
    have hI'2 : spanAlgebraMapPow ϖ (M - c₁ - e) B.R ≤ I' := powIdeal_antitone ϖ (by omega)
    set g := (Ideal.Quotient.mk I').comp (algebraMap (OE E) B.R)
    have hχ' : χ.map (Ideal.Quotient.mk I') = A₀.charpoly.map g := mapCong I' χ _ fun k => hI'1 (hχc k)
    have hτ' : Ideal.Quotient.mk I' τ = g (μ i₀) := Ideal.Quotient.eq.2 (hI'2 hττ)
    have key : (χ /ₘ (X - C τ)).map (Ideal.Quotient.mk I') = P₀.map g := by
      rw [map_divByMonic _ hmon, hχ', Polynomial.map_sub, map_X, map_C, hτ', ← map_X g, ← map_C,
        ← Polynomial.map_sub, ← map_divByMonic _ (monic_X_sub_C _), hA₀, divSplit]
    have := congrArg (fun f => f.coeff k) key
    simp only [coeff_map, g, RingHom.comp_apply] at this
    exact Ideal.Quotient.eq.1 this
  · intro w A htr
    obtain ⟨hχA, hdet⟩ := hχw w A htr
    obtain ⟨t, ht, hAt⟩ := hSpl (Ql l) m A hdet
    have hwr : A.charpoly.eval (w τ) = 0 := by rw [← hχA, evMap, hτ.eq_zero, map_zero]
    obtain ⟨j₀, hj₀⟩ := rootProd t (w τ) (by rw [← hAt]; exact hwr)
    obtain ⟨x, u', -, -, hxu⟩ := hRk (Ql l) m A t j₀ ht hAt
    refine ⟨x, u', ?_⟩
    rw [map_divByMonic _ hmon, hχA, Polynomial.map_sub, map_X, map_C,
      show (w : B.R →+* Ql l) τ = t j₀ from hj₀, hAt, divSplit, hxu]
end FramedDeformation.CharpolyRootQuotientProof
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial Matrix

noncomputable section
namespace FramedDeformation.HankelCharpolyStatements

theorem hs_holds : HenselUniformiserPower := fun l _ E ϖ B χ τ₀ u e K fd hϖ hB hu hK h0 h1 => by
  set w := algebraMap (OE E) B.R ϖ with hw
  have h0' : w ^ K ∣ χ.eval τ₀ := Ideal.mem_span_singleton.1 h0
  by_cases z : w = 0
  · refine ⟨τ₀, ?_, by simp⟩
    rwa [z, zero_pow (by omega), zero_dvd_iff] at h0'
  have := B.complete
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨y, ⟨hy, hΦ⟩, -⟩ := FramedDeformation.NewtonIdempotentLifting.newton_core (I := Unit) w (B.lam ϖ hϖ.1) z
    (fun y _ => u⁻¹.val * χ.eval (τ₀ + y ())) (K - e) e (fun k hk y y' a1 a2 _ => by
      obtain ⟨κ, hκ⟩ := χ.binomExpansion (τ₀ + y ()) (y' () - y ())
      obtain ⟨c, hc⟩ := sub_dvd_eval_sub (τ₀ + y ()) τ₀ χ.derivative
      rw [show τ₀ + y () + (y' () - y ()) = τ₀ + y' () by ring] at hκ
      rw [h1, add_sub_cancel_left, sub_eq_iff_eq_add] at hc
      have e1 : u⁻¹.val * χ.eval (τ₀ + y' ()) - u⁻¹.val * χ.eval (τ₀ + y ()) - w ^ e * (y' () - y ()) =
          u⁻¹.val * c * (y () * (y' () - y ())) + u⁻¹.val * κ * ((y' () - y ()) * (y' () - y ())) := by
        rw [hκ, hc]
        linear_combination (w ^ e * (y' () - y ())) * u.inv_mul
      rw [e1]
      refine dvd_add (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left ?_ _)
      · exact (pow_dvd_pow w (by omega)).trans ((pow_add w (K - e) k).symm ▸ mul_dvd_mul (a1 ()) (a2 ()))
      · exact (pow_dvd_pow w (by omega)).trans ((pow_add w k k).symm ▸ mul_dvd_mul (a2 ()) (a2 ())))
    fun _ => by
      rw [show K - e + e = K by omega]
      exact Dvd.dvd.mul_left (by simpa using h0') _
  refine ⟨τ₀ + y (), ?_, Ideal.mem_span_singleton.2 (by simpa using hy ())⟩
  exact (Units.mul_right_eq_zero u⁻¹).1 (congrFun hΦ ())

theorem spl_holds : Spl := fun K _ _ m A hA => by
  have sp := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  have cd : A.charpoly.roots.card = m := by
    rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨L, hL⟩ := Quotient.exists_rep A.charpoly.roots
  have hL' : A.charpoly.roots = (L : Multiset K) := hL.symm
  have len : L.length = m := by rw [hL'] at cd; simpa using cd
  obtain ⟨t, rfl⟩ : ∃ t : Fin m → K, L = List.ofFn t := by
    subst len; exact ⟨L.get, (List.ofFn_get L).symm⟩
  have e : A.charpoly = ∏ i, (X - C (t i)) := by
    rw [sp, hL', Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl
  refine ⟨t, fun a b hab => ?_, e⟩
  by_contra ne
  set f : K[X] := ∏ i ∈ Finset.univ.erase a, (X - C (t i)) with hf
  have fm : f.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have fd : f.natDegree = m - 1 := by
    rw [hf, natDegree_finsetProd_X_sub_C_eq_card]; simp
  have d1 : A.charpoly = (X - C (t a)) * f := 
    e.trans (Finset.mul_prod_erase _ (fun i => X - C (t i)) (Finset.mem_univ a)).symm
  have d2 : (X - C (t a)) ∣ f := by
    rw [hab]; exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨Ne.symm ne, Finset.mem_univ _⟩)
  obtain ⟨g, hg⟩ := d2
  have sq : aeval A f * aeval A f = 0 := by
    rw [← map_mul, show f * f = A.charpoly * g by rw [d1]; nth_rewrite 1 [hg]; ring, map_mul, aeval_self_charpoly,
      zero_mul]
  have tr : ∀ j : ℕ, (A ^ j * aeval A f).trace = 0 := fun j => by
    have c : Commute (A ^ j) (aeval A f) := by
      rw [show A ^ j = aeval A (X ^ j : K[X]) by simp]
      exact (Commute.all _ _).map _
    exact (Matrix.isNilpotent_trace_of_isNilpotent (c.isNilpotent_mul_left ⟨2, by rw [pow_two, sq]⟩)).eq_zero
  have m0 : 0 < m := a.pos
  refine hA (Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun i => f.coeff i, fun z => ?_, funext fun j => ?_⟩)
  · have : f.coeff (m - 1) = 0 := congrFun z ⟨m - 1, by omega⟩
    rw [← fd] at this
    simp [fm.coeff_natDegree] at this
  · refine Eq.trans ?_ (tr j)
    rw [aeval_eq_sum_range' (n := m) (by omega), Finset.mul_sum, trace_sum, Finset.sum_range]
    simp [Matrix.mulVec, dotProduct, hk, pow_add, mul_comm]
end FramedDeformation.HankelCharpolyStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial Matrix

noncomputable section
namespace FramedDeformation.HankelCayleyHamiltonTraces

open FramedDeformation.HankelCharpolyStatements

theorem cayleyHamilton_trace_pow₂ {K : Type} [CommRing K] [Nontrivial K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (i : ℕ) :
    ∑ j : Fin m, (A ^ (i + j.1)).trace * A.charpoly.coeff j = -(A ^ (m + i)).trace := by
  have h0 := Matrix.aeval_self_charpoly A
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h0
  have h1 := congrArg (fun M => (A ^ i * M).trace) h0
  simp only [Finset.mul_sum, Matrix.mul_smul, ← pow_add, Matrix.trace_sum, Matrix.trace_smul,
    Matrix.mul_zero, Matrix.trace_zero, smul_eq_mul] at h1
  have hm : A.charpoly.coeff m = 1 := by
    have := (Matrix.charpoly_monic A).leadingCoeff
    rwa [Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  rw [Finset.sum_range_succ, hm, one_mul, ← Fin.sum_univ_eq_sum_range] at h1
  rw [add_comm m i, ← eq_neg_of_add_eq_zero_left h1]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem hankel_map {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    hk (A.map f) = (hk A).map f := by
  ext i j
  simp only [hk, Matrix.of_apply, Matrix.map_apply, ← Matrix.map_pow, Matrix.trace, Matrix.diag, map_sum]

theorem det_hankel_ne_zero_of_injective {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (μ : Fin m → K)
    (hμ : Function.Injective μ) (h : A.charpoly = ∏ i, (X - C (μ i))) : (hk A).det ≠ 0 := by
  obtain ⟨P, hP, e⟩ := PseudoRepRealisationStatements.exists_diagonalise_of_injective_eigenvalues A μ hμ h
  obtain ⟨u, rfl⟩ := hP
  have eA : A = u.val * diagonal μ * u⁻¹.val := by
    rw [← e, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have tr : ∀ n : ℕ, (A ^ n).trace = ∑ k, μ k ^ n := fun n => by
    rw [eA, Units.conj_pow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      diagonal_pow, trace_diagonal]
    rfl
  have hv : hk A = (vandermonde μ)ᵀ * vandermonde μ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [hk, Matrix.of_apply, transpose_apply, vandermonde_apply]
    rw [tr]
    simp only [pow_add]
  rw [hv, det_mul, det_transpose]
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.2 hμ) (det_vandermonde_ne_zero_iff.2 hμ)

theorem adjugate_hankel_cayleyHamilton {K : Type} [CommRing K] [Nontrivial K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    (hk A).adjugate *ᵥ (fun i : Fin m => (A ^ (m + i.1)).trace) =
      -((hk A).det • fun j : Fin m => A.charpoly.coeff j) := by
  have h : hk A *ᵥ (fun j : Fin m => A.charpoly.coeff j) = -(fun i : Fin m => (A ^ (m + i.1)).trace) := by
    funext i; rw [Pi.neg_apply, ← cayleyHamilton_trace_pow₂ A i.1]; rfl
  calc (hk A).adjugate *ᵥ (fun i : Fin m => (A ^ (m + i.1)).trace)
      = (hk A).adjugate *ᵥ (-(hk A *ᵥ (fun j : Fin m => A.charpoly.coeff j))) := by rw [h, neg_neg]
    _ = -(((hk A).adjugate * hk A) *ᵥ (fun j : Fin m => A.charpoly.coeff j)) := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    _ = _ := by rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem coef_of {R K : Type} [CommRing R] [CommRing K] [IsDomain K] {m : ℕ} (f : R →+* K)
    (H : Matrix (Fin m) (Fin m) R) (v a : Fin m → R) (hkey : ∀ i, H.det * a i = -((H.adjugate *ᵥ v) i))
    (A : Matrix (Fin m) (Fin m) K) (hH : H.map f = hk A) (hv : ∀ i, f (v i) = (A ^ (m + i.1)).trace)
    (hd : (hk A).det ≠ 0) : ∀ i, f (a i) = A.charpoly.coeff i := by
  intro i
  have e := congrArg f (hkey i)
  have hv' : f ∘ v = fun i : Fin m => (A ^ (m + i.1)).trace := funext hv
  have hdet : f H.det = (hk A).det := by rw [RingHom.map_det, RingHom.mapMatrix_apply, hH]
  have hadj : H.adjugate.map f = (hk A).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hH]
  rw [map_mul, map_neg, hdet, RingHom.map_mulVec, hadj, hv', adjugate_hankel_cayleyHamilton] at e
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_neg] at e
  exact mul_left_cancel₀ hd e

end FramedDeformation.HankelCayleyHamiltonTraces
end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace FramedDeformation.HankelMonicPolynomial

variable {R : Type} [CommRing R] {m : ℕ}

def mon (m : ℕ) (b : Fin m → R) : R[X] := X ^ m + ∑ i : Fin m, C (b i) * X ^ (i : ℕ)

theorem mon_monic [Nontrivial R] (b : Fin m → R) : (mon m b).Monic :=
  monic_X_pow_add (degree_sum_fin_lt b)

theorem mon_natDegree [Nontrivial R] (b : Fin m → R) : (mon m b).natDegree = m := by
  unfold mon
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_sum_fin_lt b

theorem mon_coeff (b : Fin m → R) (k : ℕ) :
    (mon m b).coeff k = if h : k < m then b ⟨k, h⟩ else if k = m then 1 else 0 := by
  unfold mon
  rw [coeff_add, coeff_X_pow, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h1 : k < m
  · rw [dif_pos h1, if_neg (by omega), zero_add,
      Finset.sum_eq_single ⟨k, h1⟩ (fun i _ hi => if_neg fun e => hi (Fin.ext e.symm)) (by simp)]
    simp
  · rw [dif_neg h1, Finset.sum_eq_zero fun i _ => if_neg (by omega), add_zero]

theorem as_mon [Nontrivial R] (P : R[X]) (hP : P.Monic) (hd : P.natDegree = m) :
    P = mon m fun i => P.coeff i := by
  conv_lhs => rw [hP.as_sum, hd]
  unfold mon
  rw [← Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) m]

theorem mon_map {K : Type} [CommRing K] (f : R →+* K) (b : Fin m → R) :
    (mon m b).map f = mon m fun i => f (b i) := by
  simp [mon, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]

end FramedDeformation.HankelMonicPolynomial
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial

noncomputable section
namespace FramedDeformation.HankelCharpolyProof

open FramedDeformation.HankelCharpolyStatements FramedDeformation.HankelMonicPolynomial

theorem hankel_charpoly_from_traces : HankelCharpolyFromTraces := by
  intro l _ E m ϖ A₀ μ fd hϖ hm hμ hch
  obtain ⟨hϖ0, hval⟩ := PseudoRepRealisationStatements.val_holds l E ϖ fd hϖ
  have hι : Function.Injective (OE E).subtype := Subtype.coe_injective
  have hd0 : (hk A₀).det ≠ 0 := by
    intro h0
    have h1 : (hk (A₀.map (OE E).subtype)).det ≠ 0 :=
      HankelCayleyHamiltonTraces.det_hankel_ne_zero_of_injective _ (fun i => (OE E).subtype (μ i)) (hι.comp hμ)
        (by rw [Matrix.charpoly_map, hch, Polynomial.map_prod]; simp)
    apply h1
    rw [HankelCayleyHamiltonTraces.hankel_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨c₀, u₀, hu₀, hd⟩ := hval _ hd0
  refine ⟨c₀ + 1, fun B z p M hM hB hp => ?_⟩
  set aB := algebraMap (OE E) B.R with haB
  set q : B.R := aB ϖ with hq
  set H : Matrix (Fin m) (Fin m) B.R := Matrix.of fun i j => p (i.1 + j.1) with hH
  set v : Fin m → B.R := fun i => p (m + i.1) with hv
  have hqm : q ∈ maximalIdeal B.R := B.lam ϖ hϖ.1
  set π := Ideal.Quotient.mk (spanAlgebraMapPow ϖ M B.R) with hπ
  have hpk : ∀ k, π (p k) = π (aB ((A₀ ^ k).trace)) := fun k => Ideal.Quotient.eq.2 (hp k).2
  have hHπ : H.map π = (hk A₀).map (π.comp aB) := by ext i j; exact hpk _
  have hvπ : π ∘ v = (π.comp aB) ∘ (fun i : Fin m => (A₀ ^ (m + i.1)).trace) :=
    funext fun i => hpk _
  have hdetπ : π H.det = π (aB (hk A₀).det) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hHπ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hadjπ : ∀ i, π ((H.adjugate *ᵥ v) i) = π (aB (-((hk A₀).det * A₀.charpoly.coeff i))) := by
    intro i
    have e1 := RingHom.map_mulVec (π.comp aB) (hk A₀).adjugate (fun i : Fin m => (A₀ ^ (m + i.1)).trace) i
    have e2 := RingHom.map_mulVec π H.adjugate v i
    have ea : (hk A₀).adjugate.map (π.comp aB) = H.adjugate.map π := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, ← hHπ,
        ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
    rw [ea, ← hvπ, ← e2, HankelCayleyHamiltonTraces.adjugate_hankel_cayleyHamilton] at e1
    rw [← e1]
    simp
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hdetπ)
  choose s hs using fun i => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (hadjπ i))
  obtain ⟨e, rfl⟩ : ∃ e, M = c₀ + 1 + e := ⟨M - (c₀ + 1), by omega⟩
  simp only [hd, map_neg, map_mul, map_pow, pow_add, pow_one] at ht hs
  set U := aB u₀ + q ^ e * q * t with hU
  have hdetH : H.det = q ^ c₀ * U := by linear_combination ht
  set Y : Fin m → B.R := fun i => -(aB u₀ * aB (A₀.charpoly.coeff i)) + q ^ e * q * s i with hY
  have hYe : ∀ i, (H.adjugate *ᵥ v) i = q ^ c₀ * Y i := fun i => by linear_combination hs i
  have hUu : IsUnit U := by
    by_contra hn
    have h1 : U ∈ maximalIdeal B.R := (mem_maximalIdeal _).2 hn
    have h2 : q ^ e * q * t ∈ maximalIdeal B.R := Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hqm)
    have h3 : aB u₀ ∈ maximalIdeal B.R := by
      have := Ideal.sub_mem _ h1 h2; rwa [hU, add_sub_cancel_right] at this
    exact (mem_maximalIdeal _).1 h3 (hu₀.map aB)
  obtain ⟨V, hV⟩ := hUu.exists_right_inv
  set a : Fin m → B.R := fun i => -(V * Y i) with ha
  have hkey : ∀ i, H.det * a i = -((H.adjugate *ᵥ v) i) := fun i => by
    rw [hdetH, hYe]; simp only [ha]; linear_combination (-(q ^ c₀ * Y i)) * hV
  have hdm : ∀ {K : Type} [CommRing K] [Nontrivial K] (A : Matrix (Fin m) (Fin m) K),
      A.charpoly.natDegree = m := fun A => by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hz : ∀ i, (z : B.R →+* OE E) (a i) = A₀.charpoly.coeff i :=
    HankelCayleyHamiltonTraces.coef_of (z : B.R →+* OE E) H v a hkey A₀ (Matrix.ext fun i j => (hp _).1) (fun i => (hp _).1) hd0
  refine ⟨mon m a, mon_monic a, mon_natDegree a, ?_, fun k => ?_, fun w A hA => ?_⟩
  · rw [mon_map, as_mon A₀.charpoly (Matrix.charpoly_monic _) (hdm A₀)]
    congr 1; funext i; exact hz i
  · rw [as_mon A₀.charpoly (Matrix.charpoly_monic _) (hdm A₀), mon_coeff, mon_coeff,
      show c₀ + 1 + e - (c₀ + 1) = e by omega]
    by_cases hk : k < m
    · rw [dif_pos hk, dif_pos hk]
      refine Ideal.mem_span_singleton.2 ⟨-(q * V * (s ⟨k, hk⟩ + t * aB (A₀.charpoly.coeff k))), ?_⟩
      simp only [ha, hY]
      linear_combination (aB (A₀.charpoly.coeff k)) * hV
    · rw [dif_neg hk, dif_neg hk]
      split_ifs <;> simp
  · have hHw : H.map (w : B.R →+* Ql l) = hk A := Matrix.ext fun i j => (hA _).symm
    have hdw : (hk A).det ≠ 0 := by
      rw [← hHw, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdetH, map_mul, map_pow]
      refine mul_ne_zero (pow_ne_zero _ ?_) (hUu.map _).ne_zero
      intro h0
      apply hϖ0
      have : (w : B.R →+* Ql l) (aB ϖ) = algebraMap (OE E) (Ql l) ϖ := w.commutes ϖ
      rw [← hq, h0] at this
      exact Subtype.ext this.symm
    have hw := HankelCayleyHamiltonTraces.coef_of (w : B.R →+* Ql l) H v a hkey A hHw (fun i => (hA _).symm) hdw
    refine ⟨?_, hdw⟩
    rw [mon_map, as_mon A.charpoly (Matrix.charpoly_monic _) (hdm A)]
    congr 1; funext i; exact hw i

end FramedDeformation.HankelCharpolyProof
end
end
section

theorem FramedDeformation.HankelCharpolyStatements.hankelCharpolyFromTraces_holds : FramedDeformation.HankelCharpolyStatements.HankelCharpolyFromTraces := FramedDeformation.HankelCharpolyProof.hankel_charpoly_from_traces

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.BlockMatrixCongruence
open FramedDeformation.GlobalPatchedRing

section
variable {A : Type} [CommRing A] {ι κ : Type}

theorem matrixCongr_iff_exists_add_smul (x : A) (X Y : Matrix ι κ A) : Cng x X Y ↔ ∃ Z : Matrix ι κ A, X = Y + x • Z := by
  constructor
  · intro h
    choose Z hZ using h
    refine ⟨Matrix.of Z, ?_⟩
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← hZ i j]; ring
  · rintro ⟨Z, rfl⟩ i j
    exact ⟨Z i j, by simp⟩

theorem matrixCongr_refl (x : A) (X : Matrix ι κ A) : Cng x X X := fun i j => by simp

theorem matrixCongr_symm {x : A} {X Y : Matrix ι κ A} (h : Cng x X Y) : Cng x Y X := fun i j => by
  rw [← neg_sub]; exact (dvd_neg).2 (h i j)

theorem matrixCongr_trans {x : A} {X Y W : Matrix ι κ A} (h : Cng x X Y) (h' : Cng x Y W) : Cng x X W := fun i j => by
  rw [show X i j - W i j = (X i j - Y i j) + (Y i j - W i j) by ring]; exact dvd_add (h i j) (h' i j)

theorem matrixCongr_of_dvd {x y : A} (hxy : x ∣ y) {X Y : Matrix ι κ A} (h : Cng y X Y) : Cng x X Y :=
  fun i j => hxy.trans (h i j)

theorem matrixCongr_mul [Fintype κ] {ν : Type} {x : A} {X Y : Matrix ι κ A} {X' Y' : Matrix κ ν A} (h : Cng x X Y)
    (h' : Cng x X' Y') : Cng x (X * X') (Y * Y') := by
  obtain ⟨Z, rfl⟩ := (matrixCongr_iff_exists_add_smul x X Y).1 h
  obtain ⟨Z', rfl⟩ := (matrixCongr_iff_exists_add_smul x X' Y').1 h'
  refine (matrixCongr_iff_exists_add_smul x _ _).2 ⟨Z * Y' + Y * Z' + x • (Z * Z'), ?_⟩
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  abel

theorem matrixCongr_transpose {x : A} {X Y : Matrix ι κ A} (h : Cng x X Y) : Cng x Xᵀ Yᵀ := fun i j => h j i

theorem matrixCongr_smul {x : A} (c : A) {X Y : Matrix ι κ A} (h : Cng x X Y) : Cng x (c • X) (c • Y) := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub]; exact dvd_mul_of_dvd_right (h i j) c

theorem matrixCongr_map {B : Type} [CommRing B] (φ : A →+* B) {x : A} {X Y : Matrix ι κ A} (h : Cng x X Y) :
    Cng (φ x) (X.map φ) (Y.map φ) := fun i j => by
  simp only [Matrix.map_apply, ← map_sub]; exact map_dvd φ (h i j)

theorem matrixCongr_fromBlocks {m : ℕ} {x : A} {X1 X2 X3 X4 Y1 Y2 Y3 Y4 : Matrix (Fin m) (Fin m) A} (h1 : Cng x X1 Y1)
    (h2 : Cng x X2 Y2) (h3 : Cng x X3 Y3) (h4 : Cng x X4 Y4) :
    Cng x (Matrix.fromBlocks X1 X2 X3 X4) (Matrix.fromBlocks Y1 Y2 Y3 Y4) := by
  intro i j
  cases i <;> cases j <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  exacts [h1 _ _, h2 _ _, h3 _ _, h4 _ _]
end

end FramedDeformation.BlockMatrixCongruence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.BlockRepresentationConstruction
open FramedDeformation.GlobalPatchedRing

section
variable {m : ℕ} {A : Type} [CommRing A]

def OffDiagonalBlocksVanish (X : BlockMatrix₃ m A) : Prop := X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0
def DiagonalBlocksVanish (X : BlockMatrix₃ m A) : Prop := X.toBlocks₁₁ = 0 ∧ X.toBlocks₂₂ = 0

theorem bd_eq {X : BlockMatrix₃ m A} (h : OffDiagonalBlocksVanish X) : X = Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]
  rw [h.1, h.2]
theorem ba_eq {X : BlockMatrix₃ m A} (h : DiagonalBlocksVanish X) : X = Matrix.fromBlocks 0 X.toBlocks₁₂ X.toBlocks₂₁ 0 := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]
  rw [h.1, h.2]

theorem bd_mul {X Y : BlockMatrix₃ m A} (hX : OffDiagonalBlocksVanish X) (hY : OffDiagonalBlocksVanish Y) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ ∧ (X * Y).toBlocks₂₂ = X.toBlocks₂₂ * Y.toBlocks₂₂ := by
  rw [bd_eq hX, bd_eq hY]; simp [Matrix.fromBlocks_multiply]
theorem antidiagonal_mul_blockDiagonal {X Y : BlockMatrix₃ m A} (hX : DiagonalBlocksVanish X) (hY : OffDiagonalBlocksVanish Y) :
    (X * Y).toBlocks₁₂ = X.toBlocks₁₂ * Y.toBlocks₂₂ ∧ (X * Y).toBlocks₂₁ = X.toBlocks₂₁ * Y.toBlocks₁₁ := by
  rw [ba_eq hX, bd_eq hY]; simp [Matrix.fromBlocks_multiply]
theorem blockDiagonal_mul_antidiagonal {X Y : BlockMatrix₃ m A} (hX : OffDiagonalBlocksVanish X) (hY : DiagonalBlocksVanish Y) :
    (X * Y).toBlocks₁₂ = X.toBlocks₁₁ * Y.toBlocks₁₂ ∧ (X * Y).toBlocks₂₁ = X.toBlocks₂₂ * Y.toBlocks₂₁ := by
  rw [bd_eq hX, ba_eq hY]; simp [Matrix.fromBlocks_multiply]
theorem toBlocks_mul_of_ba {X Y : BlockMatrix₃ m A} (hX : DiagonalBlocksVanish X) (hY : DiagonalBlocksVanish Y) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₂ * Y.toBlocks₂₁ ∧ (X * Y).toBlocks₂₂ = X.toBlocks₂₁ * Y.toBlocks₁₂ := by
  rw [ba_eq hX, ba_eq hY]; simp [Matrix.fromBlocks_multiply]
theorem bd_orth {X : BlockMatrix₃ m A} (hX : OffDiagonalBlocksVanish X) :
    (X * SplitSymmetricForm m A * Xᵀ).toBlocks₁₂ = X.toBlocks₁₁ * X.toBlocks₂₂ᵀ := by
  rw [bd_eq hX]; simp [SplitSymmetricForm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose]
theorem toBlocks12_antidiagonal_form_transpose {X : BlockMatrix₃ m A} (hX : DiagonalBlocksVanish X) :
    (X * SplitSymmetricForm m A * Xᵀ).toBlocks₁₂ = X.toBlocks₁₂ * X.toBlocks₂₁ᵀ := by
  rw [ba_eq hX]; simp [SplitSymmetricForm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose]
theorem smul_jmat_toBlocks12 (c : A) : (c • SplitSymmetricForm m A).toBlocks₁₂ = c • 1 := by
  simp [SplitSymmetricForm, Matrix.fromBlocks_smul]

variable {Δ : Type} [Group Δ] {θ : Δ →* Δ} {pol : Prop}

theorem blockRep_toBlocks {a : Δ → A} {t : Δ → BlockMatrix₃ m A} {tc : BlockMatrix₃ m A} (h : GRep pol θ a t tc) :
    IsMatrixMonoidHom (fun γ => (t γ).toBlocks₁₁) ∧ IsMatrixMonoidHom (fun γ => (t γ).toBlocks₂₂) ∧
    tc.toBlocks₁₂ * tc.toBlocks₂₁ = 1 ∧ tc.toBlocks₂₁ * tc.toBlocks₁₂ = 1 ∧
    (∀ γ, tc.toBlocks₁₂ * (t γ).toBlocks₂₂ = (t (θ γ)).toBlocks₁₁ * tc.toBlocks₁₂) ∧
    (∀ γ, tc.toBlocks₂₁ * (t γ).toBlocks₁₁ = (t (θ γ)).toBlocks₂₂ * tc.toBlocks₂₁) ∧
    (pol → (∀ γ, (t γ).toBlocks₁₁ * (t γ).toBlocks₂₂ᵀ = a γ • 1) ∧ tc.toBlocks₁₂ * tc.toBlocks₂₁ᵀ = 1) := by
  have ev : ∀ γ, OffDiagonalBlocksVanish (t γ) := h.ev
  have od : DiagonalBlocksVanish tc := h.od
  have one : (1 : BlockMatrix₃ m A).toBlocks₁₁ = 1 ∧ (1 : BlockMatrix₃ m A).toBlocks₂₂ = 1 := by
    exact ⟨by ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply], by ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]⟩
  refine ⟨⟨fun γ γ' => ?_, ?_⟩, ⟨fun γ γ' => ?_, ?_⟩, ?_, ?_, fun γ => ?_, fun γ => ?_, fun hp => ⟨fun γ => ?_, ?_⟩⟩
  · show (t (γ * γ')).toBlocks₁₁ = _; rw [h.hom]; exact (bd_mul (ev γ) (ev γ')).1
  · show (t 1).toBlocks₁₁ = 1; rw [h.one]; exact one.1
  · show (t (γ * γ')).toBlocks₂₂ = _; rw [h.hom]; exact (bd_mul (ev γ) (ev γ')).2
  · show (t 1).toBlocks₂₂ = 1; rw [h.one]; exact one.2
  · rw [← (toBlocks_mul_of_ba od od).1, h.sq]; exact one.1
  · rw [← (toBlocks_mul_of_ba od od).2, h.sq]; exact one.2
  · rw [← (antidiagonal_mul_blockDiagonal od (ev γ)).1, ← (blockDiagonal_mul_antidiagonal (ev (θ γ)) od).1, h.cj]
  · rw [← (antidiagonal_mul_blockDiagonal od (ev γ)).2, ← (blockDiagonal_mul_antidiagonal (ev (θ γ)) od).2, h.cj]
  · rw [← bd_orth (ev γ), (h.orth hp).1 γ, smul_jmat_toBlocks12]
  · rw [← toBlocks12_antidiagonal_form_transpose od, (h.orth hp).2]; simpa using smul_jmat_toBlocks12 (m := m) (1 : A)

theorem blockRep_fromBlocks (a : Δ → A) (P1 P2 : Δ → Matrix (Fin m) (Fin m) A) (C C' : Matrix (Fin m) (Fin m) A)
    (h1 : IsMatrixMonoidHom P1) (h2 : IsMatrixMonoidHom P2) (hC : C * C' = 1) (hC' : C' * C = 1)
    (cj1 : ∀ γ, C * P2 γ = P1 (θ γ) * C) (cj2 : ∀ γ, C' * P1 γ = P2 (θ γ) * C')
    (ho : pol → (∀ γ, P1 γ * (P2 γ)ᵀ = a γ • 1) ∧ C * C'ᵀ = 1) :
    GRep pol θ a (fun γ => Matrix.fromBlocks (P1 γ) 0 0 (P2 γ)) (Matrix.fromBlocks 0 C C' 0) := by
  refine ⟨fun γ γ' => ?_, ?_, fun γ => by simp, by simp, ?_, fun γ => ?_, fun hp => ⟨fun γ => ?_, ?_⟩⟩
  · simp [Matrix.fromBlocks_multiply, h1.1, h2.1]
  · simp [h1.2, h2.2]
  · simp [Matrix.fromBlocks_multiply, hC, hC']
  · simp [Matrix.fromBlocks_multiply, cj1, cj2]
  · have o := (ho hp).1 γ
    have o' : P2 γ * (P1 γ)ᵀ = a γ • 1 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose o
    simp [SplitSymmetricForm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, o, o', Matrix.fromBlocks_smul]
  · have o := (ho hp).2
    have o' : C' * Cᵀ = 1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose o
    simp [SplitSymmetricForm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, o, o']
end

end FramedDeformation.BlockRepresentationConstruction
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.BlockRepresentationConclusion
open FramedDeformation.GlobalPatchedRing FramedDeformation.BlockMatrixCongruence FramedDeformation.BlockRepresentationConstruction

variable {m : ℕ} {O Bt : Type} [CommRing O] [CommRing Bt] {Δ : Type} [Group Δ] {θ : Δ →* Δ} {pol : Prop}

theorem finish (z : Bt →+* O) (alg : O →+* Bt) (X : Δ → Bt) (x : Bt) {a : Δ → O} {s : Δ → BlockMatrix₃ m O}
    {sc : BlockMatrix₃ m O} (hs : GRep pol θ a s sc) (P1 P2 : Δ → Matrix (Fin m) (Fin m) Bt)
    (C C' : Matrix (Fin m) (Fin m) Bt) (h1 : IsMatrixMonoidHom P1) (h2 : IsMatrixMonoidHom P2) (hC : C * C' = 1) (hC' : C' * C = 1)
    (cj1 : ∀ γ, C * P2 γ = P1 (θ γ) * C) (cj2 : ∀ γ, C' * P1 γ = P2 (θ γ) * C')
    (ho : pol → (∀ γ, P1 γ * (P2 γ)ᵀ = alg (a γ) • 1) ∧ C * C'ᵀ = 1)
    (hz1 : ∀ γ, (P1 γ).map z = (s γ).toBlocks₁₁) (hz2 : ∀ γ, (P2 γ).map z = (s γ).toBlocks₂₂)
    (hzC : C.map z = sc.toBlocks₁₂) (hzC' : C'.map z = sc.toBlocks₂₁) (htr : ∀ γ, (P1 γ).trace = X γ)
    (hc1 : ∀ γ, Cng x (P1 γ) ((s γ).toBlocks₁₁.map alg)) (hc2 : ∀ γ, Cng x (P2 γ) ((s γ).toBlocks₂₂.map alg))
    (hcC : Cng x C (sc.toBlocks₁₂.map alg)) (hcC' : Cng x C' (sc.toBlocks₂₁.map alg)) :
    ∃ (ρ : Δ → BlockMatrix₃ m Bt) (ρc : BlockMatrix₃ m Bt), GRep pol θ (fun γ => alg (a γ)) ρ ρc ∧ ρc.map z = sc ∧
      Cng x ρc (sc.map alg) ∧ ∀ γ, (ρ γ).map z = s γ ∧ (ρ γ).toBlocks₁₁.trace = X γ ∧
        Cng x (ρ γ) ((s γ).map alg) := by
  have ev : ∀ γ, OffDiagonalBlocksVanish (s γ) := hs.ev
  have od : DiagonalBlocksVanish sc := hs.od
  refine ⟨_, _, blockRep_fromBlocks (fun γ => alg (a γ)) P1 P2 C C' h1 h2 hC hC' cj1 cj2 ho, ?_, ?_, fun γ => ⟨?_, ?_, ?_⟩⟩
  · rw [ba_eq od, Matrix.fromBlocks_map, hzC, hzC']; simp
  · rw [ba_eq od, Matrix.fromBlocks_map]
    exact matrixCongr_fromBlocks (by simpa using matrixCongr_refl x (0 : Matrix (Fin m) (Fin m) Bt)) hcC hcC'
      (by simpa using matrixCongr_refl x (0 : Matrix (Fin m) (Fin m) Bt))
  · rw [bd_eq (ev γ), Matrix.fromBlocks_map, hz1, hz2]; simp
  · simp [htr]
  · rw [bd_eq (ev γ), Matrix.fromBlocks_map]
    exact matrixCongr_fromBlocks (hc1 γ) (by simpa using matrixCongr_refl x (0 : Matrix (Fin m) (Fin m) Bt))
      (by simpa using matrixCongr_refl x (0 : Matrix (Fin m) (Fin m) Bt)) (hc2 γ)

end FramedDeformation.BlockRepresentationConclusion
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.PolarizationScalarRelation
open FramedDeformation.GlobalPatchedRing FramedDeformation.BlockMatrixCongruence FramedDeformation.BlockRepresentationConstruction

section
variable {m : ℕ} {T : Type} [CommRing T]

theorem scal_eq (hm : 0 < m) {c d : T} (h : c • (1 : Matrix (Fin m) (Fin m) T) = d • 1) : c = d := by
  simpa using congrFun (congrFun h ⟨0, hm⟩) ⟨0, hm⟩

theorem det_unit' [IsLocalRing T] {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι T)
    (h : ∀ i j, (X - 1) i j ∈ maximalIdeal T) : IsUnit X.det := by
  have h1 : (residue T).mapMatrix X = 1 := by
    ext i j
    have := (residue_eq_zero_iff _).2 (h i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simpa [Matrix.one_apply, apply_ite (residue T)] using this
  have h2 : residue T X.det = 1 := by rw [RingHom.map_det, h1, Matrix.det_one]
  by_contra hu
  have h3 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu)
  rw [h2] at h3; exact one_ne_zero h3

theorem matrixCongr_one_of_mul_eq_one {x : T} {g h : Matrix (Fin m) (Fin m) T} (hg : Cng x g 1) (e : h * g = 1) : Cng x h 1 := by
  have := matrixCongr_mul (matrixCongr_refl x h) hg
  rw [e, Matrix.mul_one] at this
  exact matrixCongr_symm this

variable {Δ : Type} [Group Δ] {θ : Δ →* Δ} {pol : Prop} {a : Δ → T} {t : Δ → BlockMatrix₃ m T} {tc : BlockMatrix₃ m T}

theorem toBlocks22_eq_smul_contragredient (h : GRep pol θ a t tc) (hp : pol) (γ : Δ) :
    (t γ).toBlocks₂₂ = a γ • ((t γ⁻¹).toBlocks₁₁)ᵀ := by
  obtain ⟨h1, -, -, -, -, -, ho⟩ := blockRep_toBlocks h
  have u : (t γ⁻¹).toBlocks₁₁ * (t γ).toBlocks₁₁ = 1 := by
    rw [← h1.1, inv_mul_cancel, h1.2]
  have e : ((t γ).toBlocks₂₂)ᵀ = a γ • (t γ⁻¹).toBlocks₁₁ := by
    rw [← Matrix.one_mul ((t γ).toBlocks₂₂)ᵀ, ← u, Matrix.mul_assoc, (ho hp).1 γ, Matrix.mul_smul, Matrix.mul_one]
  rw [← Matrix.transpose_transpose (t γ).toBlocks₂₂, e, Matrix.transpose_smul]

theorem a_one (hm : 0 < m) (h : GRep pol θ a t tc) (hp : pol) : a 1 = 1 := by
  obtain ⟨h1, h2, -, -, -, -, ho⟩ := blockRep_toBlocks h
  have := (ho hp).1 1
  simp only [h1.2, h2.2, Matrix.transpose_one, Matrix.mul_one] at this
  exact (scal_eq hm (by rw [← this, one_smul])).symm

theorem a_mul (hm : 0 < m) (h : GRep pol θ a t tc) (hp : pol) (γ γ' : Δ) : a (γ * γ') = a γ * a γ' := by
  obtain ⟨h1, h2, -, -, -, -, ho⟩ := blockRep_toBlocks h
  have e := (ho hp).1 (γ * γ')
  have m1 : (t (γ * γ')).toBlocks₁₁ = (t γ).toBlocks₁₁ * (t γ').toBlocks₁₁ := h1.1 γ γ'
  have m2 : (t (γ * γ')).toBlocks₂₂ = (t γ).toBlocks₂₂ * (t γ').toBlocks₂₂ := h2.1 γ γ'
  rw [m1, m2, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (t γ').toBlocks₁₁, (ho hp).1 γ',
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, (ho hp).1 γ, smul_smul] at e
  exact scal_eq hm (by rw [← e, mul_comm])

theorem a_theta (hm : 0 < m) (h : GRep pol θ a t tc) (hp : pol) (γ : Δ) : a (θ γ) = a γ := by
  obtain ⟨h1, h2, hK, hK', cj1, cj2, ho⟩ := blockRep_toBlocks h
  have e1 : (t (θ γ)).toBlocks₁₁ = tc.toBlocks₁₂ * (t γ).toBlocks₂₂ * tc.toBlocks₂₁ := by
    rw [cj1, Matrix.mul_assoc, hK, Matrix.mul_one]
  have e2 : (t (θ γ)).toBlocks₂₂ = tc.toBlocks₂₁ * (t γ).toBlocks₁₁ * tc.toBlocks₁₂ := by
    rw [cj2, Matrix.mul_assoc, hK', Matrix.mul_one]
  have k1 : tc.toBlocks₂₁ * tc.toBlocks₁₂ᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose (ho hp).2
  have k2 : (t γ).toBlocks₂₂ * ((t γ).toBlocks₁₁)ᵀ = a γ • 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose ((ho hp).1 γ)
  have e := (ho hp).1 (θ γ)
  rw [e1, e2, Matrix.transpose_mul, Matrix.transpose_mul] at e
  have : tc.toBlocks₁₂ * (t γ).toBlocks₂₂ * tc.toBlocks₂₁ *
      (tc.toBlocks₁₂ᵀ * (((t γ).toBlocks₁₁)ᵀ * tc.toBlocks₂₁ᵀ)) = a γ • 1 := by
    rw [show tc.toBlocks₁₂ * (t γ).toBlocks₂₂ * tc.toBlocks₂₁ *
      (tc.toBlocks₁₂ᵀ * (((t γ).toBlocks₁₁)ᵀ * tc.toBlocks₂₁ᵀ)) = tc.toBlocks₁₂ * (t γ).toBlocks₂₂ *
      (tc.toBlocks₂₁ * tc.toBlocks₁₂ᵀ) * ((t γ).toBlocks₁₁)ᵀ * tc.toBlocks₂₁ᵀ by simp only [Matrix.mul_assoc],
      k1, Matrix.mul_one, Matrix.mul_assoc _ (t γ).toBlocks₂₂, k2, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, (ho hp).2]
  exact scal_eq hm (e.symm.trans this)

theorem tr_rel (h : GRep pol θ a t tc) (hp : pol) (γ : Δ) :
    (t (θ γ)).toBlocks₁₁.trace = a γ * (t γ⁻¹).toBlocks₁₁.trace := by
  obtain ⟨-, -, hK, hK', cj1, -, -⟩ := blockRep_toBlocks h
  have e1 : (t (θ γ)).toBlocks₁₁ = tc.toBlocks₁₂ * (t γ).toBlocks₂₂ * tc.toBlocks₂₁ := by
    rw [cj1, Matrix.mul_assoc, hK, Matrix.mul_one]
  rw [e1, Matrix.trace_mul_cycle, hK', Matrix.one_mul, toBlocks22_eq_smul_contragredient h hp, Matrix.trace_smul, Matrix.trace_transpose,
    smul_eq_mul]
end

end FramedDeformation.PolarizationScalarRelation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.PolarizationSymmetry
open FramedDeformation.GlobalPatchedRing FramedDeformation.PolarizationScalarRelation

variable {m : ℕ} {T : Type} [CommRing T] {Δ : Type} [Group Δ] {θ : Δ →* Δ}

theorem intertwining_swap_of_inverse (hθ : ∀ γ, θ (θ γ) = γ) {P1 P2 : Δ → Matrix (Fin m) (Fin m) T} {C C' : Matrix (Fin m) (Fin m) T}
    (hC : C * C' = 1) (hC' : C' * C = 1) (cj1 : ∀ γ, C * P2 γ = P1 (θ γ) * C) (γ : Δ) :
    C' * P1 γ = P2 (θ γ) * C' := by
  have e := cj1 (θ γ)
  rw [hθ] at e
  calc C' * P1 γ = C' * (P1 γ * C) * C' := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, Matrix.mul_one]
    _ = P2 (θ γ) * C' := by rw [← e, ← Matrix.mul_assoc, hC', Matrix.one_mul]

theorem sym_mult (hθ : ∀ γ, θ (θ γ) = γ) (ρ1 : Δ → Matrix (Fin m) (Fin m) T) (hρ : IsMatrixMonoidHom ρ1) (c : Δ → T)
    (hc : ∀ γ, c γ * c (θ γ⁻¹) = 1) {C C' : Matrix (Fin m) (Fin m) T} (hC : C * C' = 1) (hC' : C' * C = 1)
    (cj1 : ∀ γ, C * (c γ • (ρ1 γ⁻¹)ᵀ) = ρ1 (θ γ) * C)
    (hcent : ∀ Y : Matrix (Fin m) (Fin m) T, (∀ γ, Y * ρ1 (θ γ) = ρ1 (θ γ) * Y) → ∃ ν : T, Y = ν • 1) :
    ∃ ν : T, Cᵀ = ν • C := by
  have cj2 := intertwining_swap_of_inverse hθ hC hC' cj1
  have key : ∀ γ, ρ1 (θ γ) * Cᵀ = c γ • (Cᵀ * (ρ1 γ⁻¹)ᵀ) := by
    intro γ
    have hδ : c γ * c (θ γ⁻¹) = 1 := hc γ
    have hδ1 : (θ γ⁻¹)⁻¹ = θ γ := by rw [map_inv, inv_inv]
    have hδ2 : θ (θ γ⁻¹) = γ⁻¹ := hθ _
    have e := congrArg Matrix.transpose (cj1 (θ γ⁻¹))
    rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_mul,
      hδ1, hδ2] at e
    calc ρ1 (θ γ) * Cᵀ = (c γ * c (θ γ⁻¹)) • (ρ1 (θ γ) * Cᵀ) := by rw [hδ, one_smul]
      _ = c γ • (Cᵀ * (ρ1 γ⁻¹)ᵀ) := by rw [mul_smul, ← Matrix.smul_mul, e]
  obtain ⟨ν, hν⟩ := hcent (Cᵀ * C') fun γ => by
    rw [Matrix.mul_assoc, cj2 (θ γ), hθ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, key, Matrix.mul_smul,
      Matrix.smul_mul]
  refine ⟨ν, ?_⟩
  calc Cᵀ = Cᵀ * C' * C := by rw [Matrix.mul_assoc, hC', Matrix.mul_one]
    _ = ν • C := by rw [hν, Matrix.smul_mul, Matrix.one_mul]

theorem orth_of {C C' : Matrix (Fin m) (Fin m) T} (hC' : C' * C = 1) (h : Cᵀ = C) : C * C'ᵀ = 1 := by
  have : (C' * C)ᵀ = 1 := by rw [hC', Matrix.transpose_one]
  rw [Matrix.transpose_mul, h] at this
  exact this

end FramedDeformation.PolarizationSymmetry
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.PolarizedTraceRelation
open FramedDeformation.GlobalPatchedRing FramedDeformation.BlockMatrixCongruence FramedDeformation.BlockRepresentationConstruction FramedDeformation.PolarizationScalarRelation

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem pi_ne {ϖ : OE E} (hϖ : Unif ϖ) : ϖ ≠ 0 := fun h => by
  obtain ⟨k, hk⟩ := hϖ.2 _ LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  rw [h, zero_mul] at hk
  have := congrArg (fun o : OE E => (o : Ql l)) hk
  simp only [ZeroMemClass.coe_zero] at this
  exact LocalLiftingRing.l_ne (by simpa using this)

theorem alg_pi_ne {ϖ : OE E} (hϖ : Unif ϖ) {B : CompleteNoetherianLocalAlgebra E} (z : OPt B) : algebraMap (OE E) B.R ϖ ≠ 0 := fun h => by
  have := congrArg z h
  rw [AlgHom.commutes, map_zero] at this
  exact pi_ne hϖ this

theorem alg_pi_max {ϖ : OE E} (hϖ : Unif ϖ) {B : CompleteNoetherianLocalAlgebra E} (z : OPt B) :
    algebraMap (OE E) B.R ϖ ∈ maximalIdeal B.R := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 := hu.map z
  rw [AlgHom.commutes] at h1
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 h1
  have := congrArg (fun o : OE E => ‖(o : Ql l)‖) hv
  simp only [Algebra.algebraMap_self, RingHom.id_apply, MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one,
    norm_one] at this
  have h2 := LocalLiftingRing.nle v
  have h3 := hϖ.1
  nlinarith [norm_nonneg ((ϖ : OE E) : Ql l), norm_nonneg ((v : OE E) : Ql l)]

theorem l_ne_B {B : CompleteNoetherianLocalAlgebra E} (z : OPt B) : (l : B.R) ≠ 0 := fun h => by
  have := congrArg z h
  rw [map_natCast, map_zero] at this
  have := congrArg (fun o : OE E => (o : Ql l)) this
  simp only [SubringClass.coe_natCast, ZeroMemClass.coe_zero] at this
  exact LocalLiftingRing.l_ne this

theorem trB {m : ℕ} {pol : Prop} {Δ : Type} [Group Δ] {θ : Δ →* Δ} {a : Δ → OE E} (fd : FiniteDimensional ℚ_[l] E)
    (hPZ : FramedDeformation.PatchedFullnessStatements.PointsDetectZero) (hp : pol) {B : CompleteNoetherianLocalAlgebra E} (z : OPt B) (X : Δ → B.R) (g : B.R) (hB : IsDomain B.R)
    (hg : g ≠ 0) (hpts : ∀ w : Pt B, w g ≠ 0 → ∃ (t : Δ → BlockMatrix₃ m (Ql l)) (tc : BlockMatrix₃ m (Ql l)),
      GRep pol θ (fun γ => (a γ : Ql l)) t tc ∧ ∀ γ, (t γ).toBlocks₁₁.trace = w (X γ)) (γ : Δ) :
    X (θ γ) = algebraMap (OE E) B.R (a γ) * X γ⁻¹ := by
  rw [← sub_eq_zero]
  refine hPZ l E B _ g fd hB (l_ne_B z) hg fun w hw => ?_
  obtain ⟨t, tc, hgr, htr⟩ := hpts w hw
  rw [map_sub, map_mul, ← htr, ← htr, AlgHom.commutes, tr_rel hgr hp γ]
  exact sub_self _

end FramedDeformation.PolarizedTraceRelation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.FramedLiftTruncation
open FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {B : CompleteNoetherianLocalAlgebra E} {j : Pt B}

theorem mem_max_of (fd : FiniteDimensional ℚ_[l] E) {c : B.R} (hc : ‖j c‖ < 1) : c ∈ maximalIdeal B.R := by
  by_contra h
  have hu : IsUnit c := by
    by_contra h'
    exact h ((mem_maximalIdeal _).2 h')
  obtain ⟨u, rfl⟩ := hu
  have e : j u * j (↑u⁻¹ : B.R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have h1 := (LocalLiftingRing.ptInt l E B j fd).1 (↑u⁻¹ : B.R)
  have h2 : ‖j u‖ * ‖j (↑u⁻¹ : B.R)‖ = 1 := by rw [← norm_mul, e, norm_one]
  nlinarith [norm_nonneg (j u), norm_nonneg (j (↑u⁻¹ : B.R))]

theorem l_max (j : Pt B) (fd : FiniteDimensional ℚ_[l] E) : (l : B.R) ∈ maximalIdeal B.R :=
  mem_max_of (j := j) fd (by rw [map_natCast]; exact LocalLiftingRing.norm_l)

structure IntegralPointHypotheses (B : CompleteNoetherianLocalAlgebra E) (j : Pt B) (E' : Cf l) : Prop where
  fd : FiniteDimensional ℚ_[l] E
  inj : Function.Injective j
  surj : ∀ o : OE E', (∃ o₀ : OE E, ‖(o : Ql l) - o₀‖ < 1) → ∃ b, j b = o

theorem wd (H : IntegralPointHypotheses B j E') {K : ℕ} {o o' : OE E'}
    (h : (Ideal.Quotient.mk (Ideal.span {(l : OE E') ^ (K + 1)}) o) = Ideal.Quotient.mk _ o')
    {b b' : B.R} (hb : j b = o) (hb' : j b' = o') : b - b' ∈ maximalIdeal B.R ^ K := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  obtain ⟨c, hc⟩ := H.surj ((l : OE E') * u) ⟨0, by
    have h1 : ‖((u : OE E') : Ql l)‖ ≤ 1 := LocalLiftingRing.nle u
    have h2 := LocalLiftingRing.norm_l (l := l)
    push_cast
    rw [sub_zero, norm_mul]
    nlinarith [norm_nonneg ((u : OE E') : Ql l), norm_nonneg (l : Ql l)]⟩
  have hu' := congrArg (fun z : OE E' => (z : Ql l)) hu
  push_cast at hu'
  have e : b - b' = (l : B.R) ^ K * c := H.inj (by
    rw [map_sub, map_mul, map_pow, map_natCast, hb, hc, hb']
    push_cast
    linear_combination -hu')
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (l_max j H.fd) K)

def th (j : Pt B) (K : ℕ) (t : Trc E' (K + 1)) : B.R ⧸ maximalIdeal B.R ^ K :=
  if h : ∃ b : B.R, ∃ o : OE E', Ideal.Quotient.mk _ o = t ∧ j b = o then Ideal.Quotient.mk _ h.choose else 0

theorem th_eq (H : IntegralPointHypotheses B j E') {K : ℕ} {t : Trc E' (K + 1)} {o : OE E'} {b : B.R}
    (ho : Ideal.Quotient.mk _ o = t) (hb : j b = o) : th j K t = Ideal.Quotient.mk _ b := by
  have h : ∃ b : B.R, ∃ o : OE E', Ideal.Quotient.mk _ o = t ∧ j b = o := ⟨b, o, ho, hb⟩
  rw [th, dif_pos h]
  obtain ⟨o', ho', hb'⟩ := h.choose_spec
  exact Ideal.Quotient.eq.2 (wd H (ho'.trans ho.symm) hb' hb)

def Gd (E : Cf l) {K : ℕ} (t : Trc E' (K + 1)) : Prop := ∃ o : OE E', Ideal.Quotient.mk _ o = t ∧ ∃ o₀ : OE E, ‖(o : Ql l) - o₀‖ < 1

end FramedDeformation.FramedLiftTruncation
end
end
