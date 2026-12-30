import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FamiliesAwayFromEll
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.BlockPath
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.CommutatorLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.ComplexConjugations
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation
namespace OfDataG
variable {m : ℕ} {A : Type} [CommRing A]

def lc (β : Bool) (M : BlockMatrix₃ m A) : Matrix (Fin m) (Fin m) A := if β then M.toBlocks₁₁ else M.toBlocks₂₁
def rc (β : Bool) (M : BlockMatrix₃ m A) : Matrix (Fin m) (Fin m) A := if β then M.toBlocks₁₁ else M.toBlocks₁₂

variable {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A}

theorem diag_form (hr : IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) (hL : g ∈ Gal L) :
    ∃ p q, r g = Matrix.fromBlocks p 0 0 q :=
  ⟨_, _, by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (r g)]
    rw [(hr.ev g hg hL).1, (hr.ev g hg hL).2]⟩

theorem off_form (hr : IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) (hL : g ∉ Gal L) :
    ∃ p q, r g = Matrix.fromBlocks 0 p q 0 :=
  ⟨_, _, by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (r g)]
    rw [(hr.od g hg hL).1, (hr.od g hg hL).2]⟩

theorem blk_conj (hr : IsBlockInducedHom pol L H a r) {γ h : G} (hγ : γ ∈ H) (hh : h ∈ H) (hhL : h ∈ Gal L)
    (β : Bool) (hβ : γ ∈ Gal L ↔ β = true) :
    OfSt.blk β (r (γ * h * γ⁻¹)) = lc β (r γ) * (r h).toBlocks₁₁ * rc β (r γ⁻¹) ∧
      lc β (r γ) * rc β (r γ⁻¹) = 1 ∧ rc β (r γ⁻¹) * lc β (r γ) = 1 := by
  have hγ' := H.inv_mem hγ
  have e1 : r γ * r γ⁻¹ = 1 := by rw [← hr.hom _ hγ _ hγ', mul_inv_cancel, hr.one]
  have e2 : r γ⁻¹ * r γ = 1 := by rw [← hr.hom _ hγ' _ hγ, inv_mul_cancel, hr.one]
  have e3 : r (γ * h * γ⁻¹) = r γ * r h * r γ⁻¹ := by
    rw [hr.hom _ (H.mul_mem hγ hh) _ hγ', hr.hom _ hγ _ hh]
  obtain ⟨h1, h2, hH⟩ := diag_form hr hh hhL
  rw [e3, hH]
  cases β with
  | true =>
    have g1 : γ ∈ Gal L := hβ.2 rfl
    obtain ⟨p1, p2, hP⟩ := diag_form hr hγ g1
    obtain ⟨q1, q2, hQ⟩ := diag_form hr hγ' ((Gal L).inv_mem g1)
    rw [hP, hQ] at e1 e2 ⊢
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at e1 e2
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at e1 e2
    simp [OfSt.blk, lc, rc, Matrix.fromBlocks_multiply, e1.1, e2.1]
  | false =>
    have g1 : γ ∉ Gal L := fun h => Bool.false_ne_true (hβ.1 h)
    obtain ⟨p1, p2, hP⟩ := off_form hr hγ g1
    obtain ⟨q1, q2, hQ⟩ := off_form hr hγ' fun h => g1 (by simpa using (Gal L).inv_mem h)
    rw [hP, hQ] at e1 e2 ⊢
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at e1 e2
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at e1 e2
    simp [OfSt.blk, lc, rc, Matrix.fromBlocks_multiply, e1.2.2.2, e2.1, Matrix.mul_assoc]

theorem conj_intertwines_smul {K : Type} [Field K] (s : K) (A₁ A₂ B₁ B₂ X R₁ R₂ : Matrix (Fin m) (Fin m) K)
    (hA : A₂ * A₁ = 1) (hB : B₂ * B₁ = 1) (hX : R₁ * X = X * R₂) :
    A₁ * R₁ * A₂ * (s • (A₁ * X * B₂)) = s • (A₁ * X * B₂) * (B₁ * R₂ * B₂) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
  calc A₁ * R₁ * A₂ * (A₁ * X * B₂) = A₁ * (R₁ * X) * B₂ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc A₂, ← Matrix.mul_assoc A₂, hA, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = A₁ * X * (B₂ * B₁) * R₂ * B₂ := by rw [hX, hB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end OfDataG
end FramedDeformation
end
end
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation
namespace OfDataR

def Good (B : Finset ℕ) (l : ℕ) (Q : Ideal Zb) : Prop := Q.IsMaximal ∧ ¬ Off B Q ∧ (l : Zb) ∉ Q

theorem under_fin (k : Fld) [FiniteDimensional ℚ k] (B : Finset ℕ) (l : ℕ) :
    {I : Ideal (𝓞 k) | ∃ Q, Good B l Q ∧ Q.under (𝓞 k) = I}.Finite := by
  haveI : NumberField k := ⟨⟩
  refine (Set.Finite.biUnion (s := (B : Set ℕ))
    (t := fun p => {I : Ideal (𝓞 k) | p.Prime ∧ I ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 k)})
    B.finite_toSet fun p _ => ?_).subset ?_
  · by_cases hp : p.Prime
    · haveI : Fact p.Prime := ⟨hp⟩
      haveI := Int.ideal_span_isMaximal_of_prime p
      exact (IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 k)).subset fun I h => h.2
    · exact Set.finite_empty.subset fun I h => (hp h.1).elim
  · rintro _ ⟨Q, ⟨hQ, hB, -⟩, rfl⟩
    simp only [Off, not_forall, not_not] at hB
    obtain ⟨p, hpB, hp, hpQ⟩ := hB
    haveI : Fact p.Prime := ⟨hp⟩
    haveI := hQ.isPrime
    refine Set.mem_biUnion (x := p) hpB ⟨hp, Ideal.IsPrime.under _ _, ⟨?_⟩⟩
    rw [Ideal.under_under]
    refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p) Ideal.IsPrime.ne_top' ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show (algebraMap ℤ Zb) (p : ℤ) ∈ Q
    simpa using hpQ

theorem reps (k : Fld) [FiniteDimensional ℚ k] (B : Finset ℕ) (l : ℕ) :
    ∃ S : Finset (Ideal Zb), (∀ P ∈ S, Good B l P) ∧
      ∀ Q : Ideal Zb, Good B l Q → ∃ P ∈ S, ∃ γ ∈ Gal k, Q = γ • P := by
  classical
  set T := {I : Ideal (𝓞 k) | ∃ Q, Good B l Q ∧ Q.under (𝓞 k) = I}
  have hT := under_fin k B l
  let f : Ideal (𝓞 k) → Ideal Zb := fun I => if h : I ∈ T then Classical.choose h else ⊥
  have hf : ∀ I ∈ T, Good B l (f I) ∧ (f I).under (𝓞 k) = I := fun I h => by
    simp only [f, dif_pos h]; exact Classical.choose_spec h
  refine ⟨hT.toFinset.image f, fun P hP => ?_, fun Q hQ => ?_⟩
  · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hP
    exact (hf I (hT.mem_toFinset.1 hI)).1
  · have hI : Q.under (𝓞 k) ∈ T := ⟨Q, hQ, rfl⟩
    obtain ⟨h1, h2⟩ := hf _ hI
    have := h1.1.isPrime
    have := hQ.1.isPrime
    obtain ⟨γ, hγ, e⟩ := trans_primes k (f (Q.under (𝓞 k))) Q h2
    exact ⟨_, Finset.mem_image.2 ⟨_, hT.mem_toFinset.2 hI, rfl⟩, γ, hγ, e⟩

end OfDataR
end FramedDeformation
end
end
section

open scoped NumberField Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation
namespace OfDataH
open OfDataG OfDataR
variable {m : ℕ} {A : Type} [CommRing A]

theorem lc_ex (β : Bool) (i j : Fin m) : ∃ i' j', ∀ M : BlockMatrix₃ m A, lc β M i j = M i' j' := by
  cases β
  · exact ⟨_, _, fun M => rfl⟩
  · exact ⟨_, _, fun M => rfl⟩

theorem rc_ex (β : Bool) (i j : Fin m) : ∃ i' j', ∀ M : BlockMatrix₃ m A, rc β M i j = M i' j' := by
  cases β
  · exact ⟨_, _, fun M => rfl⟩
  · exact ⟨_, _, fun M => rfl⟩

theorem good_smul {B : Finset ℕ} {l : ℕ} {P : Ideal Zb} (g : G) (h : Good B l P) : Good B l (g • P) := by
  have hn : ∀ n : ℕ, (n : Zb) ∈ g • P ↔ (n : Zb) ∈ P := fun n => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rw [show g⁻¹ • (n : Zb) = n from map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) n]
  refine ⟨?_, ?_, ?_⟩
  · rw [Ideal.pointwise_smul_eq_comap]; haveI := h.1; exact Ideal.comap_isMaximal_of_equiv _
  · intro hB; exact h.2.1 fun p hp hpp => by rw [← hn]; exact hB p hp hpp
  · rw [hn]; exact h.2.2

theorem exists_finite_orbit_representatives_primes (k L : Fld) [FiniteDimensional ℚ k] (B : Finset ℕ) (l : ℕ) (c₀ : G) (hc : c₀ ∈ Gal k)
    (hcL : c₀ ∉ Gal L) (two : ∀ g ∈ Gal k, ∀ h ∈ Gal k, g ∉ Gal L → h ∉ Gal L → g * h ∈ Gal L) :
    ∃ S : Finset (Ideal Zb), (∀ P ∈ S, Good B l P) ∧
      ∀ Q : Ideal Zb, Good B l Q → ∀ β : Bool, ∃ P ∈ S, ∃ γ ∈ Gal k, Q = γ • P ∧ (γ ∈ Gal L ↔ β = true) := by
  classical
  obtain ⟨S, hS, hQ⟩ := reps k B l
  refine ⟨S ∪ S.image (c₀⁻¹ • ·), fun P hP => ?_, fun Q hQg β => ?_⟩
  · rcases Finset.mem_union.1 hP with h | h
    · exact hS P h
    · obtain ⟨P', h', rfl⟩ := Finset.mem_image.1 h; exact good_smul _ (hS P' h')
  obtain ⟨P, hP, γ, hγ, rfl⟩ := hQ Q hQg
  by_cases hb : (γ ∈ Gal L ↔ β = true)
  · exact ⟨P, Finset.mem_union_left _ hP, γ, hγ, rfl, hb⟩
  refine ⟨c₀⁻¹ • P, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP), γ * c₀,
    (Gal k).mul_mem hγ hc, by rw [mul_smul, smul_inv_smul], ?_⟩
  have : γ * c₀ ∈ Gal L ↔ γ ∉ Gal L := by
    constructor
    · intro h hg; exact hcL (by simpa using (Gal L).mul_mem ((Gal L).inv_mem hg) h)
    · intro hg; exact two γ hγ c₀ hc hg hcL
  rw [this]; tauto

theorem conj_ex (L : Fld) (hL : CM (kp L) L) : ∃ c ∈ Gal (kp L), c ∉ Gal L := by
  obtain ⟨c, hc⟩ := exists_conj (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := Qb)).toRingHom
  refine ⟨c, mem_Gal.2 fun y hy => ?_, hL.cx c ⟨_, hc⟩⟩
  have hy' : y ∈ L ⊓ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) := hy
  exact (IntermediateField.mem_fixedField_iff _ _).1 (IntermediateField.mem_inf.1 hy').2 c
    (Subgroup.subset_closure (show GreenbergWilesCohomology.Conj c from ⟨_, hc⟩))

theorem field_ex {l : ℕ} [Fact l.Prime] (E₀ : Cf l) [FiniteDimensional ℚ_[l] E₀] (F : Finset (Ql l)) :
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ E₀ ≤ E₁ ∧ ∀ y ∈ F, y ∈ E₁ := by
  have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (F : Set (Ql l))) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  exact ⟨E₀ ⊔ IntermediateField.adjoin ℚ_[l] (F : Set (Ql l)), inferInstance, le_sup_left,
    fun y hy => le_sup_right (a := E₀) (IntermediateField.subset_adjoin _ _ hy)⟩

end OfDataH
end FramedDeformation
end
end
section

open scoped NumberField Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation
namespace OfDataK
open OfDataG OfDataR OfDataH

theorem data_of (hE : T.ElemPath) : OfSt.Data := by
  intro l _ m pol L B a R R' x c hP hO hx hx1 hRR
  classical
  have hCM : CM (kp L) L := hP.fd.1
  haveI : FiniteDimensional ℚ L := hCM.fd
  haveI : FiniteDimensional ℚ (kp L) := FiniteDimensional.of_injective
    (IntermediateField.inclusion hCM.le).toLinearMap (IntermediateField.inclusion_injective hCM.le)
  obtain ⟨c₀, hc₀, hc₀L⟩ := conj_ex L hCM
  obtain ⟨S, hS, hSQ⟩ := exists_finite_orbit_representatives_primes (kp L) L B l c₀ hc₀ hc₀L hCM.two
  have hX : ∀ P ∈ S, ∃ (X : Matrix (Fin m) (Fin m) (Ql l)) (N : Fld), FiniteDimensional ℚ N ∧ X.det = 1 ∧
      ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N, (R g).toBlocks₁₁ * X = X * (R' g).toBlocks₁₁ := by
    intro P hPS
    obtain ⟨hmax, hoff, hl⟩ := hS P hPS
    obtain ⟨X, N, hN, hXN⟩ := (hO P hmax hoff hl).1
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq X.val.det hP.pos
    have hd : X.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero
    have hδ0 : δ ≠ 0 := by rintro rfl; exact hd (by rw [← hδ, zero_pow hP.pos.ne'])
    refine ⟨δ⁻¹ • X.val, N, hN, ?_, fun g hg => ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hδ, inv_mul_cancel₀ hd]
    · rw [Matrix.mul_smul, Matrix.smul_mul, hXN g hg]
  choose! X N hNfd hXdet hXint using hX
  obtain ⟨E₀, hE₀fd, hE₀⟩ := hP.rat
  haveI := hE₀fd
  obtain ⟨E₁, hE₁fd, hE₀₁, hFE₁⟩ := field_ex E₀
    (insert x (S.biUnion fun P => Finset.univ.image fun ij : Fin m × Fin m => X P ij.1 ij.2))
  have hxE : x ∈ E₁ := hFE₁ x (Finset.mem_insert_self _ _)
  have hXE : ∀ P ∈ S, ∀ i j, X P i j ∈ E₁ := fun P hPS i j => hFE₁ _ (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.2 ⟨P, hPS, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩))
  have hOE : ∀ y, y ∈ OE E₀ → y ∈ OE E₁ := fun y h => mem_coefficientRing_iff.2 ⟨hE₀₁ (mem_coefficientRing_iff.1 h).1, (mem_coefficientRing_iff.1 h).2⟩
  have hU : ∀ P ∈ S, ∃ (e : ℕ) (u v : Matrix (Fin m) (Fin m) (Polynomial (Ql l))),
      u * v = 1 ∧ u.map (Polynomial.eval 0) = 1 ∧ u.map (Polynomial.eval x) = X P ∧
      ∀ i j n, (l : Ql l) ^ e * (u i j).coeff n ∈ OE E₁ ∧ (l : Ql l) ^ e * (v i j).coeff n ∈ OE E₁ :=
    fun P hPS => hE l m E₁ x (X P) hx hxE (hXE P hPS) (hXdet P hPS)
  choose! e₀ u₀ v₀ hUV hU0 hUx hUc using hU
  have hε : (0 : ℝ) < ‖(l : Ql l)‖ ^ (c + 1 + 2 * S.sup e₀) := pow_pos (norm_pos_iff.2 l_ne) _
  obtain ⟨N₀, hN₀fd, hN₀⟩ := hP.cont _ hε
  haveI := hN₀fd
  haveI := IntermediateField.finiteDimensional_iSup_of_finset' (s := S) (t := N) hNfd
  obtain ⟨N', hN'fd, hN₁N', hN'n⟩ := exists_normal (N₀ ⊔ L ⊔ ⨆ P ∈ S, N P)
  have hG₀ : Gal N' ≤ Gal N₀ := Gal_anti (le_sup_left.trans (le_sup_left.trans hN₁N'))
  have hGL : Gal N' ≤ Gal L := Gal_anti (le_sup_right.trans (le_sup_left.trans hN₁N'))
  have hGP : ∀ P ∈ S, Gal N' ≤ Gal (N P) := fun P hPS =>
    Gal_anti ((le_iSup₂_of_le P hPS le_rfl).trans (le_sup_right.trans hN₁N'))
  refine ⟨N', E₁, S.sup e₀, hN'fd, hE₁fd, fun g hg hgN i j => (hN₀ g hg (hG₀ hgN) i j).2, ?_⟩
  intro Q hQm hQoff hQl β _
  obtain ⟨P, hPS, γ, hγ, rfl, hβ⟩ := hSQ Q ⟨hQm, hQoff, hQl⟩ β
  have hk1 : (1 : G) ∈ Gal (kp L) := one_mem _
  have hL1 : (1 : G) ∈ Gal L := one_mem _
  have hBB := (blk_conj hP.gh' hγ hk1 hL1 β hβ).2.1
  have hγ' : γ⁻¹ ∈ Gal (kp L) := inv_mem hγ
  have hA : ∀ i j, lc β (R γ) i j ∈ OE E₁ := fun i j => by
    obtain ⟨i', j', h⟩ := lc_ex (A := Ql l) β i j; rw [h]; exact hOE _ ((hE₀ γ hγ).2 i' j').1
  have hB : ∀ i j, lc β (R' γ) i j ∈ OE E₁ := fun i j => by
    obtain ⟨i', j', h⟩ := lc_ex (A := Ql l) β i j; rw [h]; exact hOE _ ((hE₀ γ hγ).2 i' j').2
  have hB' : ∀ i j, rc β (R' γ⁻¹) i j ∈ OE E₁ := fun i j => by
    obtain ⟨i', j', h⟩ := rc_ex (A := Ql l) β i j; rw [h]; exact hOE _ ((hE₀ γ⁻¹ hγ').2 i' j').2
  have hAB : ∀ i j, ‖lc β (R γ) i j - lc β (R' γ) i j‖ ≤ ‖x‖ ^ 2 := fun i j => by
    obtain ⟨i', j', h⟩ := lc_ex (A := Ql l) β i j; rw [h, h]; exact hRR γ hγ i' j'
  obtain ⟨u, w, d, hBD, hu0, hux⟩ := OfDataP.path x hx hxE hx1.le (S.sup e₀) (e₀ P) (Finset.le_sup hPS)
    (u₀ P) (v₀ P) (hUV P hPS) (hU0 P hPS) (hUc P hPS) _ _ _ hA hB hB' hBB hAB
  refine ⟨u, w, d, hBD, hu0, fun g hg => ?_⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = γ * h * γ⁻¹ := ⟨γ⁻¹ * g * γ, by group⟩
  have hhN : h ∈ Gal N' := by simpa [mul_assoc] using hN'n γ⁻¹ _ hg.2
  have hhI : h ∈ Ine P := by simpa [mul_assoc] using mem_Ine_smul.1 hg.1.1
  have hhL : h ∈ Gal L := hGL hhN
  have hhk : h ∈ Gal (kp L) := Gal_anti hCM.le hhL
  obtain ⟨e1, -, e2⟩ := blk_conj hP.gh hγ hhk hhL β hβ
  obtain ⟨f1, -, f2⟩ := blk_conj hP.gh' hγ hhk hhL β hβ
  rw [e1, f1, hux, hUx P hPS]
  exact conj_intertwines_smul _ _ _ _ _ _ _ _ e2 f2 (hXint P hPS h ⟨⟨hhI, hhL⟩, hGP P hPS hhN⟩)

end OfDataK
end FramedDeformation
end
end
section

theorem FramedDeformation.OfSt.data_holds (hE : FramedDeformation.T.ElemPath) : FramedDeformation.OfSt.Data := FramedDeformation.OfDataK.data_of hE

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation
namespace OfGenA

section grp
variable {l : ℕ} [Fact l.Prime]

lemma eps_mul (a b : G) : eps l (a * b) = eps l a * eps l b := by
  have : (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv := rfl
  simp [eps, this]

lemma eps_conj (c g : G) : eps l (c * g * c⁻¹) = eps l g := by
  have h1 : eps l c * eps l c⁻¹ = 1 := by
    have e1 : (1 : G).toRingEquiv = 1 := rfl
    rw [← eps_mul, mul_inv_cancel]; simp [eps, e1]
  rw [eps_mul, eps_mul, mul_comm (eps l c), mul_assoc, h1, mul_one]

lemma exists_odd {L : Fld} (hL : Fd L) : ∃ c ∈ Gal (kp L), c ∉ Gal L := by
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj ((IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom)
  have hcj : GreenbergWilesCohomology.Conj c := ⟨_, hc⟩
  refine ⟨c, mem_Gal.2 fun x hx => ?_, hL.1.cx c hcj⟩
  have hx2 : x ∈ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) := hx.2
  exact (IntermediateField.mem_fixedField_iff _ _).1 hx2 c (Subgroup.subset_closure hcj)

lemma smul_max (s : G) {P : Ideal Zb} (hP : P.IsMaximal) : (s • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)

lemma nat_mem_smul (s : G) (P : Ideal Zb) (n : ℕ) : (n : Zb) ∈ s • P ↔ (n : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : s⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) n
  rw [this]

lemma off_smul (s : G) {B : Finset ℕ} {P : Ideal Zb} (h : ¬ Off B P) : ¬ Off B (s • P) :=
  fun h' => h fun p hp hpp hm => h' p hp hpp ((nat_mem_smul s P p).2 hm)

lemma dec_conj {s h : G} {P : Ideal Zb} (hh : h ∈ Dec (s • P)) : s⁻¹ * h * s ∈ Dec P := by
  have e : h • s • P = s • P := hh
  show (s⁻¹ * h * s) • P = P
  rw [mul_smul, mul_smul, e, inv_smul_smul]

lemma gal_conj {s h : G} {F : Fld} (hh : h ∈ Gal (F.map (s : Qb →ₐ[ℚ] Qb))) : s⁻¹ * h * s ∈ Gal F := by
  refine mem_Gal.2 fun x hx => ?_
  have h1 : h (s x) = s x := mem_Gal.1 hh _ ⟨x, hx, rfl⟩
  show s⁻¹ (h (s x)) = x
  rw [h1]; simp

lemma fd_map (s : G) {F : Fld} (hF : FiniteDimensional ℚ F) :
    FiniteDimensional ℚ (F.map (s : Qb →ₐ[ℚ] Qb)) :=
  LinearEquiv.finiteDimensional (IntermediateField.equivMap F (s : Qb →ₐ[ℚ] Qb)).toLinearEquiv

end grp
end OfGenA
end FramedDeformation

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation
namespace OfGenB

section mat
variable {K X Y : Type} [CommRing K] {m : ℕ}

lemma toBlocks11_map₂ (M : BlockMatrix₃ m X) (f : X → Y) : (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f := rfl
lemma toBlocks22_map₂ (M : BlockMatrix₃ m X) (f : X → Y) : (M.map f).toBlocks₂₂ = M.toBlocks₂₂.map f := rfl

lemma toBlocks11_mul_mul_of_blockDiagonal {U V W : BlockMatrix₃ m K} (hU1 : U.toBlocks₁₁ = 0) (hU2 : U.toBlocks₂₂ = 0)
    (hV1 : V.toBlocks₁₁ = 0) (hV2 : V.toBlocks₂₂ = 0) (hW1 : W.toBlocks₁₂ = 0) (hW2 : W.toBlocks₂₁ = 0) :
    (U * W * V).toBlocks₁₁ = U.toBlocks₁₂ * W.toBlocks₂₂ * V.toBlocks₂₁ := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, U = Matrix.fromBlocks a b c d :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks U).symm⟩
  obtain ⟨a', b', c', d', rfl⟩ : ∃ a b c d, V = Matrix.fromBlocks a b c d :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks V).symm⟩
  obtain ⟨p, q, r, s, rfl⟩ : ∃ a b c d, W = Matrix.fromBlocks a b c d :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks W).symm⟩
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁] at *
  subst hU1 hU2 hV1 hV2 hW1 hW2
  simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]

lemma blk_inv {U V : BlockMatrix₃ m K} (hU1 : U.toBlocks₁₁ = 0) (hV1 : V.toBlocks₁₁ = 0) (h : U * V = 1) :
    U.toBlocks₁₂ * V.toBlocks₂₁ = 1 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, U = Matrix.fromBlocks a b c d :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks U).symm⟩
  obtain ⟨a', b', c', d', rfl⟩ : ∃ a b c d, V = Matrix.fromBlocks a b c d :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks V).symm⟩
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁] at *
  subst hU1 hV1
  have := congrArg Matrix.toBlocks₁₁ h
  have e : (1 : BlockMatrix₃ m K).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  rw [e, Matrix.fromBlocks_multiply] at this
  simpa using this

end mat

end OfGenB

namespace OfGenB

theorem gen_aux : OfSt.Gen := by
  intro l _ m pol L B a R R' hp hoff E F' P r' hF hkp hP hB hl hloc hag
  have hval : ∀ g ∈ AutomorphyLiftingStatement.loc F' P, (r' g).map ((↑) : OE E → Ql l) = R' g := fun g hg => hag g hg.2
  refine ⟨fun X hX => ?_, fun _ X hX => ?_⟩
  · refine (hoff P hP hB hl).2 F' hF X fun g hg => ?_
    have hg' : g ∈ AutomorphyLiftingStatement.loc F' P := ⟨hg.1.1, hg.2⟩
    have h1 := hX g hg'
    beta_reduce at h1
    rwa [← toBlocks11_map₂, hval g hg'] at h1
  · obtain ⟨c, hc, hcL⟩ := OfGenA.exists_odd hp.fd
    have gh := hp.gh'
    have hci : c⁻¹ ∈ Gal (kp L) := (Gal (kp L)).inv_mem hc
    have hciL : c⁻¹ ∉ Gal L := fun h => hcL (by simpa using (Gal L).inv_mem h)
    obtain ⟨hU1, hU2⟩ := gh.od c hc hcL
    obtain ⟨hV1, hV2⟩ := gh.od _ hci hciL
    have hUV : R' c * R' c⁻¹ = 1 := by rw [← gh.hom c hc _ hci, mul_inv_cancel, gh.one]
    have hAB := blk_inv hU1 hV1 hUV
    have hBA : (R' c⁻¹).toBlocks₂₁ * (R' c).toBlocks₁₂ = 1 := mul_eq_one_comm.1 hAB
    have key : ∀ g ∈ AutomorphyLiftingStatement.loc F' P, (R' (c * g * c⁻¹)).toBlocks₁₁ =
        (R' c).toBlocks₁₂ * (R' g).toBlocks₂₂ * (R' c⁻¹).toBlocks₂₁ := by
      intro g hg
      have hgk : g ∈ Gal (kp L) := Gal_anti hkp hg.2
      obtain ⟨hY1, hY2⟩ := gh.ev g hgk (hloc hg)
      rw [gh.hom _ ((Gal _).mul_mem hc hgk) _ hci, gh.hom _ hc _ hgk]
      exact toBlocks11_mul_mul_of_blockDiagonal hU1 hU2 hV1 hV2 hY1 hY2
    have hW : (R' c).toBlocks₁₂ * X * (R' c⁻¹).toBlocks₂₁ = 0 := by
      refine (hoff (c • P) (OfGenA.smul_max c hP) (OfGenA.off_smul c hB)
        (fun h => hl ((OfGenA.nat_mem_smul c P l).1 h))).2 _ (OfGenA.fd_map c hF) _ fun h hh => ?_
      have hg : c⁻¹ * h * c ∈ AutomorphyLiftingStatement.loc F' P := ⟨OfGenA.dec_conj hh.1.1, OfGenA.gal_conj hh.2⟩
      obtain ⟨g, hg2, rfl⟩ : ∃ g ∈ AutomorphyLiftingStatement.loc F' P, h = c * g * c⁻¹ := ⟨_, hg, by simp [mul_assoc]⟩
      have hx := hX _ hg2
      beta_reduce at hx
      rw [← toBlocks22_map₂, hval _ hg2] at hx
      rw [key _ hg2, OfGenA.eps_conj]
      generalize (R' c).toBlocks₁₂ = A at hAB hBA ⊢
      generalize (R' c⁻¹).toBlocks₂₁ = B' at hAB hBA ⊢
      generalize (R' g).toBlocks₂₂ = Y at hx ⊢
      calc A * X * B' * (A * Y * B') = A * (X * (B' * A) * Y) * B' := by simp only [Matrix.mul_assoc]
        _ = A * (X * Y) * B' := by rw [hBA, Matrix.mul_one]
        _ = eps l g • (A * (Y * (B' * A) * X) * B') := by
          rw [hBA, Matrix.mul_one, hx, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    calc X = ((R' c⁻¹).toBlocks₂₁ * (R' c).toBlocks₁₂) * X * ((R' c⁻¹).toBlocks₂₁ * (R' c).toBlocks₁₂) := by
          rw [hBA, Matrix.one_mul, Matrix.mul_one]
      _ = (R' c⁻¹).toBlocks₂₁ * ((R' c).toBlocks₁₂ * X * (R' c⁻¹).toBlocks₂₁) * (R' c).toBlocks₁₂ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hW, Matrix.mul_zero, Matrix.zero_mul]

end OfGenB
end FramedDeformation

end
end
section

theorem FramedDeformation.OfSt.gen_holds : FramedDeformation.OfSt.Gen := FramedDeformation.OfGenB.gen_aux

end
section

namespace FramedDeformation

theorem offFam_holds (hE : T.ElemPath) : T.OffFam :=
  OfAsm.offFam_of (OfSt.data_holds hE) OfSt.blk_holds OfSt.gen_holds OfAsm.genCj_holds

end FramedDeformation

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace ChainPointScalars

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem map_mem_spanAlgebraMapPow₂ {R S : Type} [CommRing R] [CommRing S] [Algebra (OE E) R] [Algebra (OE E) S]
    (φ : R →ₐ[OE E] S) {ϖ : OE E} {c : ℕ} {a : R} (h : a ∈ spanAlgebraMapPow ϖ c R) : φ a ∈ spanAlgebraMapPow ϖ c S := by
  unfold spanAlgebraMapPow at *
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 h
  exact Ideal.mem_span_singleton'.2 ⟨φ d, by rw [map_mul, map_pow, AlgHom.commutes]⟩

theorem algebraMap_mem_spanAlgebraMapPow {R : Type} [CommRing R] [Algebra (OE E) R] {ϖ : OE E} {c : ℕ} {o : OE E}
    (h : o ∈ spanAlgebraMapPow ϖ c (OE E)) : algebraMap (OE E) R o ∈ spanAlgebraMapPow ϖ c R := by
  simpa using map_mem_spanAlgebraMapPow₂ (Algebra.ofId (OE E) R) h

theorem spanAlgebraMapPow_le_of_dvd {R : Type} [CommRing R] [Algebra (OE E) R] {ϖ : OE E} {c N : ℕ} (h : ϖ ^ c ∣ ϖ ^ N) :
    spanAlgebraMapPow ϖ N R ≤ spanAlgebraMapPow ϖ c R := by
  unfold spanAlgebraMapPow
  obtain ⟨d, hd⟩ := h
  exact Ideal.span_singleton_le_span_singleton.2
    ⟨algebraMap _ R d, by rw [← map_pow, hd, map_mul, map_pow]⟩

theorem spanAlgebraMapPow_self {ϖ : OE E} {c : ℕ} : spanAlgebraMapPow ϖ c (OE E) = Ideal.span {ϖ ^ c} := by
  simp [spanAlgebraMapPow]

theorem mem_spanAlgebraMapPow_of_mem_span {R : Type} [CommRing R] [Algebra (OE E) R] {ϖ x : OE E} {c : ℕ} {w : R}
    (h : w ∈ Ideal.span {algebraMap (OE E) R (ϖ ^ c * x)}) : w ∈ spanAlgebraMapPow ϖ c R := by
  unfold spanAlgebraMapPow
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 h
  exact Ideal.mem_span_singleton'.2 ⟨d * algebraMap _ R x, by rw [map_mul, map_pow]; ring⟩

theorem mem_span_of_mem_spanAlgebraMapPow {ϖ x : OE E} {c N : ℕ} (h : ϖ ^ c * x ∣ ϖ ^ N) {o : OE E} (ho : o ∈ spanAlgebraMapPow ϖ N (OE E)) :
    o ∈ Ideal.span {ϖ ^ c * x} := by
  rw [spanAlgebraMapPow_self] at ho
  exact Ideal.span_singleton_le_span_singleton.2 h ho

theorem gh_mono {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H H' : Subgroup G} {a : G → A}
    {r : G → BlockMatrix₃ m A} (h : IsBlockInducedHom pol L H a r) (hH : H' ≤ H) : IsBlockInducedHom pol L H' a r :=
  ⟨fun x hx y hy => h.hom x (hH hx) y (hH hy), h.one, fun g hg => h.ev g (hH hg),
    fun g hg => h.od g (hH hg), fun hp g hg => h.orth hp g (hH hg)⟩

theorem isIntegralLift_mono {pol : Prop} {L : Fld} {a : G → OE E} {r₀ r : G → BlockMatrix₃ m (OE E)} {H H' : Subgroup G}
    (h : IsIntegralLift pol L a r₀ H r) (hH : H' ≤ H) : IsIntegralLift pol L a r₀ H' r :=
  ⟨gh_mono h.gh hH, fun ε hε => (h.cont ε hε).imp fun _ h' => ⟨h'.1, fun g hg => h'.2 g (hH hg)⟩,
    fun g hg => h.red g (hH hg)⟩

theorem decompositionGroup_le_gal₄ (F : Fld) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F) (v : FramedPlace F T) :
    dgp F T c v ≤ Gal F := by
  cases v with
  | inl P => exact inf_le_right
  | inr v => exact (Subgroup.zpowers_le).2 (c v).2

theorem loc_eq (D : GlobalLiftingData l E m) (hD : D.Ok) (P : Ideal Zb) (hP : P ∈ D.T) :
    AutomorphyLiftingStatement.loc D.F P = AutomorphyLiftingStatement.loc D.L P := by
  have h1 : Gal D.L ≤ Gal D.F := IntermediateField.fixingSubgroup_antitone hD.cm.le
  exact le_antisymm (le_inf inf_le_left (hD.split P hP)) (inf_le_inf_left _ h1)

theorem map_comp' {R S U : Type} [CommRing R] [CommRing S] [CommRing U] [Algebra (OE E) R]
    [Algebra (OE E) S] [Algebra (OE E) U] (M : BlockMatrix₃ m R) (φ : R →ₐ[OE E] S) (ψ : S →ₐ[OE E] U) :
    M.map (ψ.comp φ) = (M.map φ).map ψ := by
  ext; rfl

theorem map_alg_pt {A : CompleteNoetherianLocalAlgebra E} (M : BlockMatrix₃ m (OE E)) (y : OPt A) :
    (M.map (algebraMap (OE E) A.R)).map y = M := by
  ext; simp

theorem genB_congr {pol : Prop} {H : Subgroup G} {σ σ' : G → BlockMatrix₃ m (OE E)} (h : ∀ g ∈ H, σ g = σ' g)
    (hs : BothBlocksGeneric pol H σ) : BothBlocksGeneric pol H σ' :=
  ⟨fun X hX => hs.1 X fun g hg => by simpa only [h g hg] using hX g hg,
    fun hp X hX => hs.2 hp X fun g hg => by simpa only [h g hg] using hX g hg⟩

theorem l_ne_of_pt {B : CompleteNoetherianLocalAlgebra E} (b : OPt B) : (l : B.R) ≠ 0 := by
  intro h
  have := congrArg (fun z => ((b z : OE E) : Ql l)) h
  simp [(Fact.out : l.Prime).ne_zero] at this

theorem lam_of {o : OE E} (ho : ‖(o : Ql l)‖ < 1) {w : OE E} (h : w ∈ Ideal.span {o}) :
    w ∈ maximalIdealExtension E (OE E) := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 h
  exact Ideal.mul_mem_left _ d (Ideal.subset_span ⟨o, ho, by simp⟩)

end ChainPointScalars
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace ChainFirstLink
open ChainPointScalars

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem one_alg {R : Type} [CommRing R] [Algebra (OE E) R] (i i' : Fin m ⊕ Fin m) :
    algebraMap (OE E) R ((1 : BlockMatrix₃ m (OE E)) i i') = (1 : BlockMatrix₃ m R) i i' := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem one_cong {D : GlobalLiftingData l E m} {ϖ : OE E} {N : ℕ} {r : G → BlockMatrix₃ m (OE E)} {A Λ : CompleteNoetherianLocalAlgebra E}
    {j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {a₀ a₁ : OPt A} {rt : G → BlockMatrix₃ m Λ.R}
    (hP : FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt) {g : G} (hg : g ∈ Gal D.F) (h1 : rt g = 1)
    (i i' : Fin m ⊕ Fin m) :
    D.R' g i i' - (1 : BlockMatrix₃ m (OE E)) i i' ∈ spanAlgebraMapPow ϖ N (OE E) ∧
    r g i i' - (1 : BlockMatrix₃ m (OE E)) i i' ∈ spanAlgebraMapPow ϖ N (OE E) ∧
    (∀ s : A.R, Ideal.Quotient.mk _ s = j (rt g i i') → s - (1 : BlockMatrix₃ m A.R) i i' ∈ spanAlgebraMapPow ϖ N A.R) ∧
    ∀ s : A.R, Ideal.Quotient.mk _ s = j (rt g i i') →
      a₁ s - (1 : BlockMatrix₃ m (OE E)) i i' ∈ spanAlgebraMapPow ϖ N (OE E) := by
  have e1 : Ideal.Quotient.mk (spanAlgebraMapPow ϖ N A.R) ((1 : BlockMatrix₃ m A.R) i i') = j (rt g i i') := by
    rw [h1, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have e2 : ∀ y : OPt A, y ((1 : BlockMatrix₃ m A.R) i i') = (1 : BlockMatrix₃ m (OE E)) i i' := fun y => by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  obtain ⟨k0, k1⟩ := hP.ends g hg i i' _ e1
  have k2 : ∀ s : A.R, Ideal.Quotient.mk _ s = j (rt g i i') → s - (1 : BlockMatrix₃ m A.R) i i' ∈ spanAlgebraMapPow ϖ N A.R :=
    fun s hs => Ideal.Quotient.eq.1 (hs.trans e1.symm)
  refine ⟨by rw [← e2 a₀]; exact k0, by rw [← e2 a₁]; exact k1, k2, fun s hs => ?_⟩
  have := map_mem_spanAlgebraMapPow₂ a₁ (k2 s hs)
  rwa [map_sub, e2 a₁] at this

def firstIntermediatePoint (D : GlobalLiftingData l E m) (r : G → BlockMatrix₃ m (OE E)) : FramedPlace D.F D.T → G → BlockMatrix₃ m (OE E) :=
  Sum.elim (fun _ => D.R') (fun _ => r)

theorem link1 (hB : ChainStatements.ConstantLift) (hE : ChainStatements.FamLink) (hF : ChainStatements.RealFam) (hG : ChainStatements.DiscDom)
    {D : GlobalLiftingData l E m} {ϖ x : OE E} {c N : ℕ} {r : G → BlockMatrix₃ m (OE E)} {A Λ : CompleteNoetherianLocalAlgebra E} {t : A.R}
    {j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {a₀ a₁ : OPt A} {rt : G → BlockMatrix₃ m Λ.R}
    {x₀ : D.R₀.R →ₐ[OE E] Λ.R} {y₀ : OPt D.R₀} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R}
    {f : Rp.R →ₐ[OE E] D.R₀.R} {Jp : Ideal Rp.R}
    (hD : D.Ok) (hU : Unif ϖ) (hx : x ≠ 0) (hdiv : ϖ ^ c * x ∣ ϖ ^ N) (hA : IsDisc A t)
    (h0 : a₀ t = x) (h1 : a₁ t = 0) (hP : FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt)
    (hrt : ∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1)
    (hx₀ : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g ∧ (D.ρ v g).map y₀ = D.R' g)
    (hL : D.AtL Rp ρ f) (hJ : D.J = Jp.map f) (hJ0 : Jp ≤ RingHom.ker (y₀.comp f)) :
    ∃ y : OPt D.R₀, (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y = firstIntermediatePoint D r v g) ∧
      Link ϖ c N D.J (j.comp x₀) (y₀, a₀) (y, a₁) := by
  have fd := hD.fd
  have hdvd : ϖ ^ c ∣ ϖ ^ N := dvd_of_mul_right_dvd hdiv
  choose σR hσR using fun v => hF l E m D ϖ x c N r A Λ t j a₀ a₁ rt v hD hU hx hdiv hA h0 h1 hP
  let σ : FramedPlace D.F D.T → G → BlockMatrix₃ m A.R :=
    Sum.elim (fun _ g => (D.R' g).map (algebraMap (OE E) A.R)) σR
  have hLft : ∀ v, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) A (σ v) := by
    rintro (P | v)
    · exact hB l E m D.pol D.L D.a D.R' D.R' _ A fd (isIntegralLift_mono hD.lift (decompositionGroup_le_gal₄ _ _ _ _))
    · exact (hσR v).1
  obtain ⟨φ₁, hφ₁, -⟩ := hD.locR.2 A σ hLft
  refine ⟨a₁.comp φ₁, fun v g hg => ?_, ?_⟩
  · rw [map_comp', hφ₁ v g hg]
    cases v with
    | inl P => exact map_alg_pt _ _
    | inr v => exact ((hσR v).2.2 g hg).2
  have := hE l E m D ϖ c N A Λ A j rt x₀ Rp ρ f Jp (AlgHom.id _ _)
    ((Algebra.ofId _ A.R).comp (y₀.comp f)) σ a₀ a₁ y₀ (a₁.comp φ₁) hD hU hdvd hL hJ
    (hG l E A t fd hA) (l_ne_of_pt a₀) ?_ hLft (fun v g hg => (hx₀ v g hg).1) ?_ ?_ ?_
  · simpa using this
  · intro w hw
    have h2 := hJ0 hw
    simp only [RingHom.mem_ker, AlgHom.comp_apply] at h2 ⊢
    rw [h2, map_zero]
  · intro P g hg
    have hg' : g ∈ dgp D.F D.T D.c (Sum.inl P.1) := by
      show g ∈ AutomorphyLiftingStatement.loc D.F P.1.1
      rw [loc_eq D hD P.1.1 P.1.2]; exact hg
    rw [map_comp', map_comp', hL.2 P g hg, (hx₀ _ g hg').2]
    rfl
  · rintro (P | v) g hg i i' s hs
    · obtain ⟨k0, -, k2, -⟩ := one_cong hP (decompositionGroup_le_gal₄ _ _ _ _ hg) (hrt P g hg) i i'
      have := sub_mem (algebraMap_mem_spanAlgebraMapPow (R := A.R) k0) (k2 s hs)
      rw [map_sub, one_alg, sub_sub_sub_cancel_right] at this
      exact spanAlgebraMapPow_le_of_dvd hdvd (by simpa [σ] using this)
    · exact (hσR v).2.1 g hg i i' s hs
  · intro v g hg
    refine ⟨?_, by rw [map_comp', hφ₁ v g hg]⟩
    cases v with
    | inl P => rw [(hx₀ _ g hg).2]; exact (map_alg_pt _ _).symm
    | inr v => exact ((hx₀ _ g hg).2).trans ((hσR v).2.2 g hg).1.symm

end ChainFirstLink
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace ChainSecondLink
open ChainPointScalars ChainFirstLink

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def secondIntermediatePoint (D : GlobalLiftingData l E m) (r : G → BlockMatrix₃ m (OE E)) (τ : D.T → G → BlockMatrix₃ m (OE E)) :
    FramedPlace D.F D.T → G → BlockMatrix₃ m (OE E) :=
  Sum.elim (fun P => if (l : Zb) ∈ P.1 then D.R' else τ P) (fun _ => r)

theorem link2 (hB : ChainStatements.ConstantLift) (hE : ChainStatements.FamLink) (hG : ChainStatements.DiscDom)
    {D : GlobalLiftingData l E m} {ϖ x : OE E} {c N : ℕ} {r : G → BlockMatrix₃ m (OE E)} {A Λ : CompleteNoetherianLocalAlgebra E} {t : A.R}
    {j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {a₀ a₁ : OPt A} {rt : G → BlockMatrix₃ m Λ.R}
    {x₀ : D.R₀.R →ₐ[OE E] Λ.R} {y₀ : OPt D.R₀} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R}
    {f : Rp.R →ₐ[OE E] D.R₀.R} {Jp : Ideal Rp.R} (σA : D.T → G → BlockMatrix₃ m A.R)
    (hD : D.Ok) (hU : Unif ϖ) (hdiv : ϖ ^ c * x ∣ ϖ ^ N) (hA : IsDisc A t)
    (hP : FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt)
    (hrt : ∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1)
    (hx₀ : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g ∧ (D.ρ v g).map y₀ = D.R' g)
    (hL : D.AtL Rp ρ f) (hJ : D.J = Jp.map f) (hJ0 : Jp ≤ RingHom.ker (y₀.comp f))
    (hoff : ∀ P : D.T, (l : Zb) ∉ P.1 → IsContinuousLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1) A (σA P) ∧
      OneMod (AutomorphyLiftingStatement.loc D.F P.1) (Ideal.span {algebraMap _ A.R (ϖ ^ c * x)}) (σA P) ∧
      ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, (σA P g).map a₁ = D.R' g)
    (y : OPt D.R₀) (hy : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y = firstIntermediatePoint D r v g) :
    ∃ y' : OPt D.R₀, (∀ v, ∀ g ∈ dgp D.F D.T D.c v,
        (D.ρ v g).map y' = secondIntermediatePoint D r (fun P g => (σA P g).map a₀) v g) ∧
      Link ϖ c N D.J (j.comp x₀) (y, a₁) (y', a₁) := by
  have fd := hD.fd
  have hdvd : ϖ ^ c ∣ ϖ ^ N := dvd_of_mul_right_dvd hdiv
  let σ : FramedPlace D.F D.T → G → BlockMatrix₃ m A.R :=
    Sum.elim (fun P => if (l : Zb) ∈ P.1 then fun g => (D.R' g).map (algebraMap (OE E) A.R) else σA P)
      (fun _ g => (r g).map (algebraMap (OE E) A.R))
  have hLft : ∀ v, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) A (σ v) := by
    rintro (P | v)
    · by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, Sum.elim_inl, if_pos h]
        exact hB l E m D.pol D.L D.a D.R' D.R' _ A fd (isIntegralLift_mono hD.lift (decompositionGroup_le_gal₄ _ _ _ _))
      · simp only [σ, Sum.elim_inl, if_neg h]
        exact (hoff P h).1
    · exact hB l E m D.pol D.L D.a D.R' r _ A fd (isIntegralLift_mono hP.liftR (decompositionGroup_le_gal₄ _ _ _ _))
  obtain ⟨φ₂, hφ₂, -⟩ := hD.locR.2 A σ hLft
  let e : A.R →ₐ[OE E] A.R := (Algebra.ofId _ A.R).comp a₁
  have e1 : a₁.comp e = a₁ := by ext w; simp [e]
  have e2 : a₀.comp e = a₁ := by ext w; simp [e]
  refine ⟨a₀.comp φ₂, fun v g hg => ?_, ?_⟩
  · rw [map_comp', hφ₂ v g hg]
    cases v with
    | inl P =>
      by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, secondIntermediatePoint, Sum.elim_inl, if_pos h]; exact map_alg_pt _ _
      · simp only [σ, secondIntermediatePoint, Sum.elim_inl, if_neg h]
    | inr v => exact map_alg_pt _ _
  have := hE l E m D ϖ c N A Λ A j rt x₀ Rp ρ f Jp e
    ((Algebra.ofId _ A.R).comp (y₀.comp f)) σ a₁ a₀ y (a₀.comp φ₂) hD hU hdvd hL hJ
    (hG l E A t fd hA) (l_ne_of_pt a₀) ?_ hLft (fun v g hg => (hx₀ v g hg).1) ?_ ?_ ?_
  · rwa [e1, e2] at this
  · intro w hw
    have h2 := hJ0 hw
    simp only [RingHom.mem_ker, AlgHom.comp_apply] at h2 ⊢
    rw [h2, map_zero]
  · intro P g hg
    have hg' : g ∈ dgp D.F D.T D.c (Sum.inl P.1) := by
      show g ∈ AutomorphyLiftingStatement.loc D.F P.1.1
      rw [loc_eq D hD P.1.1 P.1.2]; exact hg
    rw [map_comp', map_comp', hL.2 P g hg, (hx₀ _ g hg').2]
    simp only [σ, Sum.elim_inl, if_pos P.2]
    rfl
  · rintro (P | v) g hg i i' s hs
    · obtain ⟨k0, -, -, k3⟩ := one_cong hP (decompositionGroup_le_gal₄ _ _ _ _ hg) (hrt P g hg) i i'
      by_cases h : (l : Zb) ∈ P.1
      · have := algebraMap_mem_spanAlgebraMapPow (R := A.R) (sub_mem k0 (k3 s hs))
        rw [sub_sub_sub_cancel_right, map_sub] at this
        exact spanAlgebraMapPow_le_of_dvd hdvd (by simpa [σ, e, if_pos h] using this)
      · have h5 := mem_spanAlgebraMapPow_of_mem_span ((hoff P h).2.1 g hg i i')
        have h6 := spanAlgebraMapPow_le_of_dvd hdvd (algebraMap_mem_spanAlgebraMapPow (R := A.R) (k3 s hs))
        have := sub_mem h5 h6
        rw [map_sub, one_alg, Matrix.sub_apply, sub_sub_sub_cancel_right] at this
        simpa [σ, e, if_neg h] using this
    · have := algebraMap_mem_spanAlgebraMapPow (R := A.R) (hP.ends g (decompositionGroup_le_gal₄ _ _ _ _ hg) i i' s hs).2
      rw [map_sub] at this
      exact spanAlgebraMapPow_le_of_dvd hdvd (by simpa [σ, e] using this)
  · intro v g hg
    refine ⟨?_, by rw [map_comp', hφ₂ v g hg]⟩
    rw [hy v g hg]
    cases v with
    | inl P =>
      by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, firstIntermediatePoint, Sum.elim_inl, if_pos h]; exact (map_alg_pt _ _).symm
      · simp only [σ, firstIntermediatePoint, Sum.elim_inl, if_neg h]; exact ((hoff P h).2.2 g hg).symm
    | inr v => exact (map_alg_pt _ _).symm

end ChainSecondLink
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace ChainThirdLink
open ChainPointScalars ChainFirstLink ChainSecondLink

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem alg_one {R S : Type} [CommRing R] [CommRing S] [Algebra (OE E) R] [Algebra (OE E) S]
    (φ : R →ₐ[OE E] S) (i i' : Fin m ⊕ Fin m) : φ ((1 : BlockMatrix₃ m R) i i') = (1 : BlockMatrix₃ m S) i i' := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem span_pt {A : CompleteNoetherianLocalAlgebra E} (y : OPt A) {o : OE E} {w : A.R}
    (h : w ∈ Ideal.span {algebraMap (OE E) A.R o}) : y w ∈ Ideal.span {o} := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 h
  exact Ideal.mem_span_singleton'.2 ⟨y d, by simp⟩

theorem link3 (hA' : ChainStatements.MapPreservesLift) (hB : ChainStatements.ConstantLift) (hC : ChainStatements.LiftSpecialisesIntegral) (hE : ChainStatements.FamLink)
    (hH : ChainStatements.PowerSeriesCompleteLocalDomain) (hI : ChainStatements.OffLin) (hK : ChainStatements.PtMax) (h2 : T.LinPath)
    {D : GlobalLiftingData l E m} {ϖ x : OE E} {c N : ℕ} {r : G → BlockMatrix₃ m (OE E)} {A Λ : CompleteNoetherianLocalAlgebra E} {t : A.R}
    {j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {a₀ a₁ : OPt A} {rt : G → BlockMatrix₃ m Λ.R}
    {x₀ : D.R₀.R →ₐ[OE E] Λ.R} {y₀ y₁ : OPt D.R₀} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R}
    {f : Rp.R →ₐ[OE E] D.R₀.R} {Jp : Ideal Rp.R} (σA : D.T → G → BlockMatrix₃ m A.R)
    (hD : D.Ok) (hU : Unif ϖ) (hx : x ≠ 0) (hdiv : ϖ ^ c * x ∣ ϖ ^ N) (hA : IsDisc A t)
    (h0 : a₀ t = x) (hP : FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt)
    (hrt : ∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1)
    (hx₀ : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g ∧ (D.ρ v g).map y₀ = D.R' g ∧
      (D.ρ v g).map y₁ = r g)
    (hL : D.AtL Rp ρ f) (hJ : D.J = Jp.map f)
    (hBex : ∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rp.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ Jp ≤ RingHom.ker φ ∧
      (∀ P, OneMod (AutomorphyLiftingStatement.loc D.L P.1.1) (spanAlgebraMapPow ϖ c B.R) fun g => (ρ P g).map φ) ∧
      b.comp φ = y₀.comp f ∧ b'.comp φ = y₁.comp f)
    (hoff : ∀ P : D.T, (l : Zb) ∉ P.1 → IsContinuousLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1) A (σA P) ∧
      OneMod (AutomorphyLiftingStatement.loc D.F P.1) (Ideal.span {algebraMap _ A.R (ϖ ^ c * x)}) (σA P) ∧
      ∀ g ∈ Ine P.1 ⊓ Gal D.F, (σA P g).map a₀ = r g)
    (y : OPt D.R₀)
    (hy : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y = secondIntermediatePoint D r (fun P g => (σA P g).map a₀) v g) :
    Link ϖ c N D.J (j.comp x₀) (y, a₁) (y₁, a₁) := by
  have fd := hD.fd
  have hdvd : ϖ ^ c ∣ ϖ ^ N := dvd_of_mul_right_dvd hdiv
  obtain ⟨B, φB, b, b', hBd, hJB, hOne, hb, hb'⟩ := hBex
  obtain ⟨B', ι, s, hB'd, hs, hpt⟩ := hH l E B fd hBd
  have hxn : ‖(x : Ql l)‖ < 1 := by
    have := hK l E A a₀ t (hA.mem 0); rwa [h0] at this
  obtain ⟨b₀, hb₀, hb₀s⟩ := hpt b 0 (by simp)
  obtain ⟨b₁, hb₁, hb₁s⟩ := hpt b' x hxn
  choose σO hσO using fun (P : D.T) (h : (l : Zb) ∉ P.1) =>
    hI l E m D.pol D.L D.F P.1 D.a D.R' r (fun g => (σA P g).map a₀) B' s x (ϖ ^ c) h2 fd
      hD.cm.tr.1 (hD.reps.1 P.1 P.2) (hD.split P.1 P.2) hxn hx hs (isIntegralLift_mono hP.liftR inf_le_right)
      (hC l E m D.pol D.L D.a D.R' _ A (σA P) a₀ fd (hoff P h).1)
      (fun g hg i i' => by
        rw [Matrix.sub_apply]
        exact mem_span_of_mem_spanAlgebraMapPow hdiv (one_cong hP (decompositionGroup_le_gal₄ D.F D.T D.c (Sum.inl P) hg) (hrt P g hg) i i').2.1)
      (fun g hg i i' => by
        have := span_pt a₀ ((hoff P h).2.1 g hg i i')
        rwa [Matrix.sub_apply, map_sub, alg_one] at this)
      (fun g hg => ((hoff P h).2.2 g hg).symm)
  let σ : FramedPlace D.F D.T → G → BlockMatrix₃ m B'.R :=
    Sum.elim (fun P => if h : (l : Zb) ∈ P.1 then fun g => (ρ ⟨P, h⟩ g).map (ι.comp φB) else σO P h)
      (fun _ g => (r g).map (algebraMap (OE E) B'.R))
  have hlocL : ∀ P : D.T, ∀ g ∈ dgp D.F D.T D.c (Sum.inl P), g ∈ AutomorphyLiftingStatement.loc D.L P.1 := fun P g hg => by
    rw [← loc_eq D hD P.1 P.2]; exact hg
  have hLft : ∀ v, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) B' (σ v) := by
    rintro (P | v)
    · by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, Sum.elim_inl, dif_pos h]
        show IsContinuousLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1) B' _
        rw [loc_eq D hD P.1 P.2]
        exact hA' l E m D.pol D.L D.a D.R' _ Rp B' (ρ ⟨P, h⟩) (ι.comp φB) (hL.1.1 ⟨P, h⟩)
      · simp only [σ, Sum.elim_inl, dif_neg h]
        exact (hσO P h).1
    · exact hB l E m D.pol D.L D.a D.R' r _ B' fd (isIntegralLift_mono hP.liftR (decompositionGroup_le_gal₄ _ _ _ _))
  let e : A.R →ₐ[OE E] B'.R := (Algebra.ofId _ B'.R).comp a₁
  have e1 : b₀.comp e = a₁ := by ext w; simp [e]
  have e2 : b₁.comp e = a₁ := by ext w; simp [e]
  have := hE l E m D ϖ c N A Λ B' j rt x₀ Rp ρ f Jp e (ι.comp φB) σ b₀ b₁ y y₁ hD hU hdvd hL hJ
    hB'd (l_ne_of_pt b₀) ?_ hLft (fun v g hg => (hx₀ v g hg).1) ?_ ?_ ?_
  · rwa [e1, e2] at this
  · intro w hw
    have h3 := hJB hw
    simp only [RingHom.mem_ker, AlgHom.comp_apply] at h3 ⊢
    rw [h3, map_zero]
  · intro P g hg
    simp only [σ, Sum.elim_inl, dif_pos P.2]
  · rintro (P | v) g hg i i' s' hs'
    · obtain ⟨-, -, -, k3⟩ := one_cong hP (decompositionGroup_le_gal₄ _ _ _ _ hg) (hrt P g hg) i i'
      have h6 := spanAlgebraMapPow_le_of_dvd (R := B'.R) hdvd (algebraMap_mem_spanAlgebraMapPow (k3 s' hs'))
      rw [map_sub, one_alg] at h6
      by_cases h : (l : Zb) ∈ P.1
      · have h5 := map_mem_spanAlgebraMapPow₂ ι (hOne ⟨P, h⟩ g (hlocL P g hg) i i')
        rw [Matrix.sub_apply, map_sub, alg_one] at h5
        have := sub_mem h5 h6
        rw [sub_sub_sub_cancel_right] at this
        simpa [σ, e, dif_pos h] using this
      · have h5 : (σO P h g - 1) i i' ∈ spanAlgebraMapPow ϖ c B'.R := by
          unfold spanAlgebraMapPow; rw [← map_pow]; exact (hσO P h).2.1 g hg i i'
        rw [Matrix.sub_apply] at h5
        have := sub_mem h5 h6
        rw [sub_sub_sub_cancel_right] at this
        simpa [σ, e, dif_neg h] using this
    · have := algebraMap_mem_spanAlgebraMapPow (R := B'.R) (hP.ends g (decompositionGroup_le_gal₄ _ _ _ _ hg) i i' s' hs').2
      rw [map_sub] at this
      exact spanAlgebraMapPow_le_of_dvd hdvd (by simpa [σ, e] using this)
  · intro v g hg
    rw [hy v g hg, (hx₀ v g hg).2.2]
    cases v with
    | inl P =>
      by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, secondIntermediatePoint, Sum.elim_inl, if_pos h, dif_pos h]
        rw [← map_comp', ← map_comp', ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hb₀, hb₁, hb, hb',
          map_comp', map_comp', hL.2 ⟨P, h⟩ g (hlocL P g hg), (hx₀ _ g hg).2.1, (hx₀ _ g hg).2.2]
        exact ⟨rfl, rfl⟩
      · simp only [σ, secondIntermediatePoint, Sum.elim_inl, if_neg h, dif_neg h]
        exact ⟨((hσO P h).2.2 b₀).1 hb₀s g hg |>.symm, (((hσO P h).2.2 b₁).2 hb₁s g hg).symm⟩
    | inr v => exact ⟨(map_alg_pt _ _).symm, (map_alg_pt _ _).symm⟩

end ChainThirdLink
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace ChainExistenceTangent
open ChainPointScalars ChainFirstLink ChainSecondLink ChainThirdLink

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem tan_at (h1 : T.TanBd) (hDp : ChainStatements.DependsOnlyOnEllComponents) {D : GlobalLiftingData l E m} {Rp : CompleteNoetherianLocalAlgebra E}
    {ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R} {f : Rp.R →ₐ[OE E] D.R₀.R} {Jp : Ideal Rp.R} {dp : ℕ} {y₀ y : OPt D.R₀}
    (hD : D.Ok) (hL : D.AtL Rp ρ f) (hJ : D.J = Jp.map f) (htan : TanLe Jp dp (y₀.comp f))
    (hl : ∀ P : D.PlacesAboveResidueChar₂, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1.1,
      (D.ρ (Sum.inl P.1) g).map y = (D.ρ (Sum.inl P.1) g).map y₀)
    (hoff : ∀ P : D.T, (l : Zb) ∉ P.1 → OneMod (AutomorphyLiftingStatement.loc D.F P.1) (maximalIdealExtension E (OE E)) D.R' ∧
      BothBlocksGeneric D.pol (AutomorphyLiftingStatement.loc D.F P.1) fun g => (D.ρ (Sum.inl P) g).map y) :
    TanLe D.J (D.dim dp) y := by
  rw [hJ]
  have e := hDp l E m D Rp ρ f y y₀ hD hL hl
  exact h1 l E m D Rp ρ f Jp dp y hD hL hoff (by rw [e]; exact htan)

theorem norm_lt {ϖ x : OE E} {c : ℕ} (hU : Unif ϖ) (hc : 0 < c) : ‖((ϖ ^ c * x : OE E) : Ql l)‖ < 1 := by
  have h1 : ‖((ϖ ^ c * x : OE E) : Ql l)‖ = ‖(ϖ : Ql l)‖ ^ c * ‖(x : Ql l)‖ := by
    push_cast; rw [norm_mul, norm_pow]
  rw [h1]
  calc ‖(ϖ : Ql l)‖ ^ c * ‖(x : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ c * 1 :=
        mul_le_mul_of_nonneg_left (nle x) (pow_nonneg (norm_nonneg _) _)
    _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) hU.1 hc.ne'

theorem chainEx_of (h1 : T.TanBd) (h2 : T.LinPath) (hA' : ChainStatements.MapPreservesLift) (hB : ChainStatements.ConstantLift)
    (hC : ChainStatements.LiftSpecialisesIntegral) (hDp : ChainStatements.DependsOnlyOnEllComponents) (hE : ChainStatements.FamLink) (hF : ChainStatements.RealFam) (hK : ChainStatements.PtMax)
    (hG : ChainStatements.DiscDom) (hH : ChainStatements.PowerSeriesCompleteLocalDomain) (hI : ChainStatements.OffLin) : T.ChainEx := by
  intro l _ E m D ϖ x c N dp r A Λ t j a₀ a₁ rt x₀ y₀ y₁ Rp ρ f Jp hD hU hc hx hdiv hA h0 h1' hP hrt
    hx₀ hL hJ htan hBex hoff
  have hJ0 : Jp ≤ RingHom.ker (y₀.comp f) := by
    obtain ⟨B, φB, b, -, -, hJB, -, hb, -⟩ := hBex
    intro w hw
    rw [RingHom.mem_ker, ← hb, AlgHom.comp_apply, RingHom.mem_ker.1 (hJB hw), map_zero]
  choose hgen σP hσP using hoff
  let σA : D.T → G → BlockMatrix₃ m A.R := fun P => if h : (l : Zb) ∈ P.1 then fun _ => 1 else σP P h
  have hσA : ∀ P (h : (l : Zb) ∉ P.1), σA P = σP P h := fun P h => dif_neg h
  have hx₀' : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g ∧ (D.ρ v g).map y₀ = D.R' g :=
    fun v g hg => ⟨(hx₀ v g hg).1, (hx₀ v g hg).2.1⟩
  have hlam : ∀ P : D.T, (l : Zb) ∉ P.1 → OneMod (AutomorphyLiftingStatement.loc D.F P.1) (maximalIdealExtension E (OE E)) D.R' :=
    fun P h g hg i i' => by
      have := span_pt a₁ ((hσP P h).2.1 g hg i i')
      rw [Matrix.sub_apply, map_sub, alg_one] at this
      rw [← (hσP P h).2.2.1 g hg]
      exact lam_of (norm_lt hU hc) this
  obtain ⟨ym1, hym1, L1⟩ := link1 hB hE hF hG hD hU hx hdiv hA h0 h1' hP hrt hx₀' hL hJ hJ0
  obtain ⟨ym2, hym2, L2⟩ := link2 hB hE hG σA hD hU hdiv hA hP hrt hx₀' hL hJ hJ0
    (fun P h => by rw [hσA P h]; exact ⟨(hσP P h).1, (hσP P h).2.1, (hσP P h).2.2.1⟩) ym1 hym1
  have L3 := link3 hA' hB hC hE hH hI hK h2 σA hD hU hx hdiv hA h0 hP hrt hx₀ hL hJ hBex
    (fun P h => by rw [hσA P h]; exact ⟨(hσP P h).1, (hσP P h).2.1, (hσP P h).2.2.2.2⟩) ym2 hym2
  have T0 : TanLe D.J (D.dim dp) y₀ := tan_at h1 hDp hD hL hJ htan (fun _ _ _ => rfl)
    (fun P h => ⟨hlam P h, genB_congr (fun g hg => ((hx₀ (Sum.inl P) g hg).2.1).symm) (hgen P h)⟩)
  have T1 : TanLe D.J (D.dim dp) ym1 := tan_at h1 hDp hD hL hJ htan
    (fun P g hg => (hym1 (Sum.inl P.1) g hg).trans ((hx₀ (Sum.inl P.1) g hg).2.1).symm)
    (fun P h => ⟨hlam P h, genB_congr (fun g hg => (hym1 (Sum.inl P) g hg).symm) (hgen P h)⟩)
  have T2 : TanLe D.J (D.dim dp) ym2 := tan_at h1 hDp hD hL hJ htan
    (fun P g hg => by
      rw [hym2 (Sum.inl P.1) g hg, (hx₀ (Sum.inl P.1) g hg).2.1]
      simp only [secondIntermediatePoint, Sum.elim_inl, if_pos P.2])
    (fun P h => ⟨hlam P h, genB_congr (fun g hg => by
      rw [hym2 (Sum.inl P) g hg]; simp only [secondIntermediatePoint, Sum.elim_inl, if_neg h, hσA P h])
      (hσP P h).2.2.2.1⟩)
  exact ⟨T0, .head ⟨T0, L1⟩ (.head ⟨T1, L2⟩ (.single ⟨T2, L3⟩))⟩

end ChainExistenceTangent
end FramedDeformation
end
end
section

namespace FramedDeformation
namespace ChainExistenceOfFamily

theorem chain_of_real (hF : ChainStatements.RealFam) (h1 : T.TanBd) (h2 : T.LinPath) : T.ChainEx :=
  ChainExistenceTangent.chainEx_of h1 h2 ChainStatements.mapPreservesLift_holds ChainStatements.constantLift_holds ChainStatements.liftSpecialisesIntegral_holds ChainStatements.lPart_holds
    (ChainStatements.famLink_holds ChainStatements.mapPreservesLift_holds) hF ChainStatements.ptMax_holds ChainStatements.discDom_holds ChainStatements.pSer_holds
    (ChainStatements.offLin_holds h2)

end ChainExistenceOfFamily

theorem chainEx_holds (h1 : T.TanBd) (h2 : T.LinPath) : T.ChainEx :=
  ChainExistenceOfFamily.chain_of_real ChainStatements.realFam_holds h1 h2

end FramedDeformation

end
