import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar intMat)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange)

namespace ToriHomEmbeddingRigidity

theorem sp_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (h : S →+* T) : sp (h.comp f) = sp h ≫ sp f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom h)

theorem exists_cancel {R S U : Type} [CommRing R] [CommRing S] [CommRing U] {f : R →+* S} (h : S →+* U) {X : Over (Spec (.of R))} [GrpObj X]
    {Y : Over (Spec (.of S))} [GrpObj Y] {Z : Over (Spec (.of U))} [GrpObj Z] {p : Y.left ⟶ X.left} {q : Z.left ⟶ X.left}
    (hp : IsBaseChange f X Y p) (hq : IsBaseChange (h.comp f) X Z q) : ∃ r : Z.left ⟶ Y.left, r ≫ p = q ∧ IsBaseChange h Y Z r := by
  have hs : Spec.map (CommRingCat.ofHom (h.comp f)) = Spec.map (CommRingCat.ofHom h) ≫ Spec.map (CommRingCat.ofHom f) := sp_comp f h
  have hw : q ≫ X.hom = (Z.hom ≫ Spec.map (CommRingCat.ofHom h)) ≫ Spec.map (CommRingCat.ofHom f) := by rw [hq.isPullback.w, hs, Category.assoc]
  have r1 := hp.isPullback.lift_fst q _ hw
  have r2 := hp.isPullback.lift_snd q _ hw
  generalize hp.isPullback.lift q _ hw = r at r1 r2
  refine ⟨r, r1, IsPullback.of_right (by rw [r1, ← hs]; exact hq.isPullback) r2 hp.isPullback, fun T x y x' y' hx hy => ?_⟩
  refine hp.isPullback.hom_ext ?_ ((Over.w (x' * y')).trans (by rw [Category.assoc, r2, Over.w_assoc]; rfl))
  let d : (T ⟶ Z) → (Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom (h.comp f))) ⟶ X) := fun z => Over.homMk (z.left ≫ q) (by
    change (z.left ≫ q) ≫ X.hom = T.hom ≫ _
    rw [Category.assoc, hq.isPullback.w, Over.w_assoc])
  let w : Over.mk ((Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom h))).hom ≫ Spec.map (CommRingCat.ofHom f)) ⟶ Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom (h.comp f))) :=
    Over.homMk (𝟙 T.left) (by
      change 𝟙 T.left ≫ T.hom ≫ _ = (T.hom ≫ _) ≫ _
      rw [Category.id_comp, hs, Category.assoc])
  have key : ∀ (z : T ⟶ Z) (z' : Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom h)) ⟶ Y), z'.left = z.left ≫ r → (w ≫ d z).left = z'.left ≫ p := fun z z' e => by
    rw [e]
    change 𝟙 T.left ≫ z.left ≫ q = (z.left ≫ r) ≫ p
    rw [Category.id_comp, Category.assoc, r1]
  have e1 := hp.mul _ x' y' _ _ (key x x' hx) (key y y' hy)
  have e2 := hq.mul T x y (d x) (d y) rfl rfl
  rw [← MonObj.comp_mul] at e1
  refine e1.symm.trans ((Category.id_comp _).trans (e2.trans ?_))
  rw [Category.assoc, r1]

theorem pt_injective {R k : Type} [CommRing R] [Field k] {𝒳 : AbelianScheme R} {φ : R →+* k} (F : Fibre 𝒳 φ) {P Q : F.B.Pt}
    (h : F.pt P = F.pt Q) : P = Q := F.isBase.hom_ext h

theorem epi_specMap {k k' : Type} [Field k] [Field k'] (e : k →+* k') : Epi (sp e) := Flat.epi_of_flat_of_surjective _

theorem exists_move {R R' k k' : Type} [CommRing R] [CommRing R'] [Field k] [Field k'] {𝒳 : AbelianScheme R} {𝒴 : AbelianScheme R'}
    {φ : R →+* k} {ψ : R' →+* k} (τ : k →+* k') (F : Fibre 𝒳 φ) (G : Fibre 𝒴 ψ) (F' : Fibre 𝒳 (τ.comp φ)) (G' : Fibre 𝒴 (τ.comp ψ))
    (Φ : F.B.X ⟶ G.B.X) (hΦ : IsMonHom Φ) : ∃ Φ' : F'.B.X ⟶ G'.B.X, IsMonHom Φ' ∧
      ∀ (P : F.B.Pt) (P' : F'.B.Pt), F'.pt P' = sp τ ≫ F.pt P → G'.pt (P' ≫ Φ') = sp τ ≫ G.pt (P ≫ Φ) := by
  obtain ⟨r, hr, br⟩ := exists_cancel τ F.isBase F'.isBase
  obtain ⟨s, hs, bs⟩ := exists_cancel τ G.isBase G'.isBase
  obtain ⟨Φ', h'⟩ := bs.exists_up F'.B.X (r ≫ Φ.left) (by rw [Category.assoc, Over.w, br.isPullback.w])
  refine ⟨Φ', br.isMonHom bs Φ Φ' h', fun P P' h => ?_⟩
  have e : P'.left ≫ r = sp τ ≫ P.left := by
    refine F.isBase.isPullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (P'.left ≫ ·) hr).trans (h.trans (Category.assoc _ _ _).symm))
    · have e1 : (P'.left ≫ r) ≫ F.B.X.hom = sp (algebraMap k' k') ≫ sp τ := by
        rw [Category.assoc, br.isPullback.w, Over.w_assoc]; rfl
      have e2 : (sp τ ≫ P.left) ≫ F.B.X.hom = sp τ ≫ sp (algebraMap k k) :=
        (Category.assoc _ _ _).trans (congrArg (sp τ ≫ ·) (Over.w P))
      exact e1.trans (((sp_comp τ (algebraMap k' k')).symm.trans (sp_comp (algebraMap k k) τ)).trans e2.symm)
  have e3 : (P'.left ≫ Φ'.left) ≫ G'.pr = (P'.left ≫ r) ≫ Φ.left ≫ G.pr := by
    rw [← hs, Category.assoc, Category.assoc, reassoc_of% h']
  refine e3.trans ((congrArg (· ≫ Φ.left ≫ G.pr) e).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (sp τ ≫ ·) (Category.assoc _ _ _).symm

variable {ℓ : ℕ} [Fact ℓ.Prime]

def frac {ν : Type} (z : ν → ℤ_[ℓ]) (j : ℕ) : ν → ℚ_[ℓ] := fun i => z i / ℓ ^ j

theorem mulVec_frac {ν κ : Type} [Fintype κ] (N : Matrix ν κ ℤ_[ℓ]) (a : κ → ℤ) (j : ℕ) :
    (N.map (↑) *ᵥ fun i => (a i : ℚ_[ℓ]) / ℓ ^ j) = frac (N *ᵥ fun i => (a i : ℤ_[ℓ])) j := by
  funext i
  have := map_sum PadicInt.Coe.ringHom (fun k => N i k * (a k : ℤ_[ℓ])) Finset.univ
  change ∑ k, (N i k : ℚ_[ℓ]) * ((a k : ℚ_[ℓ]) / ℓ ^ j) = PadicInt.Coe.ringHom (∑ k, N i k * (a k : ℤ_[ℓ])) / ℓ ^ j
  rw [this, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_intCast, mul_div_assoc]; rfl

theorem norm_frac {ν : Type} [Fintype ν] (z w : ν → ℤ_[ℓ]) (j : ℕ) : ‖frac (z + (ℓ : ℤ_[ℓ]) ^ j • w) j - frac z j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have h0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  have : (frac (z + (ℓ : ℤ_[ℓ]) ^ j • w) j - frac z j) i = w i := by
    simp only [frac, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [this]
  exact (w i).2

theorem exists_int {ν : Type} (z : ν → ℤ_[ℓ]) (j : ℕ) : ∃ (a : ν → ℤ) (w : ν → ℤ_[ℓ]), z = (fun i => (a i : ℤ_[ℓ])) + (ℓ : ℤ_[ℓ]) ^ j • w := by
  have h (i) : ∃ w, z i - (z i).appr j = (ℓ : ℤ_[ℓ]) ^ j * w := Ideal.mem_span_singleton.1 (PadicInt.appr_spec j (z i))
  choose w hw using h
  refine ⟨fun i => (z i).appr j, w, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hw, Int.cast_natCast]
  ring

theorem isUnit_of_injective {ν : Type} [Fintype ν] [DecidableEq ν] (N : Matrix ν ν ℤ_[ℓ])
    (h : ∀ (a : ν → ℤ) (w : ν → ℤ_[ℓ]), (N *ᵥ fun i => (a i : ℤ_[ℓ])) = (ℓ : ℤ_[ℓ]) • w → ∀ i, (ℓ : ℤ) ∣ a i) : IsUnit N := by
  have ker (a : ℤ_[ℓ]) : PadicInt.toZMod a = 0 ↔ a ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
  rw [isUnit_iff_isUnit_det]
  by_contra n
  have h0 : (N.map (PadicInt.toZMod (p := ℓ))).det = 0 := ((PadicInt.toZMod (p := ℓ)).map_det N).symm.trans ((ker _).2 n)
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2 h0
  choose a ha using fun i => ZMod.intCast_surjective (v i)
  have h1 (i) : ∃ w, (N *ᵥ fun i => (a i : ℤ_[ℓ])) i = (ℓ : ℤ_[ℓ]) * w := by
    refine Ideal.mem_span_singleton.1 ?_
    rw [← PadicInt.maximalIdeal_eq_span_p, ← ker, RingHom.map_mulVec]
    have : (PadicInt.toZMod (p := ℓ) ∘ fun i => (a i : ℤ_[ℓ])) = v := funext fun k => by simp [ha]
    rw [this, e]; rfl
  choose w hw using h1
  refine hv (funext fun i => ?_)
  rw [← ha]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h a w (funext hw) i)

theorem cpt_frac (hL : HomomorphismMatrix ℓ) {g : ℕ} {M : Type} [Group M] (S : Coord ℓ (g + g) M) (z w : HomologyBasisIndex g → ℤ_[ℓ]) (j : ℕ) :
    cpt S (frac (z + (ℓ : ℤ_[ℓ]) ^ j • w) j) = cpt S (frac z j) := ((hL g M S).2.1 _ _).2 (norm_frac z w j)

variable {g g' d d' : ℕ} {U : Univ g d} {U' : Univ g' d'} {ζ ζ' : ℕ → Qbar} {ε ε' : ℤ} (C : Choice ℓ U ζ ε) (C' : Choice ℓ U' ζ' ε')
  {φ : U.R →+* Qbar} {ψ : U'.R →+* Qbar}

theorem isUnit_betti (hL : HomomorphismMatrix ℓ) {e : Qbar →+* ℂ} {b} (hb : C.IsBetti φ e b) : IsUnit b := by
  refine isUnit_of_injective b fun a w h i => ?_
  have h1 := hb a 1
  have h2 := hb 0 1
  rw [mulVec_frac] at h1 h2
  have h3 : C.tp φ (frac (b *ᵥ fun i => (a i : ℤ_[ℓ])) 1) = C.tp φ (frac (b *ᵥ fun i => ((0 : HomologyBasisIndex g → ℤ) i : ℤ_[ℓ])) 1) := by
    refine congrArg (C.fq φ).pt (Eq.trans ?_ (cpt_frac hL _ _ w 1))
    have : (fun i => ((0 : HomologyBasisIndex g → ℤ) i : ℤ_[ℓ])) = 0 := funext fun _ => Int.cast_zero
    rw [h, this, mulVec_zero, zero_add, pow_one]
  have h4 := pt_injective (C.fc (e.comp φ)) (h1.symm.trans ((congrArg (sp e ≫ ·) h3).trans h2))
  obtain ⟨k, hk⟩ := ((C.unif (e.comp φ)).ker _).1 (h4.trans (((C.unif (e.comp φ)).ker _).2 fun i => ⟨0, by simp⟩)) i
  have h0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  rw [pow_one, div_eq_iff h0] at hk
  exact ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩

theorem pt_comp {e : Qbar →+* ℂ} {c} (hc : C'.IsBetti ψ e c) {f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ} {L : E g →L[ℂ] E g'}
    {Φ : (C.fc (e.comp φ)).B.X ⟶ (C'.fc (e.comp ψ)).B.X}
    (h : ∀ a, L ((C.unif (e.comp φ)).period a) = (C'.unif (e.comp ψ)).period (intMat ℝ f *ᵥ a))
    (hΦ : ∀ w, (C'.unif (e.comp ψ)).e (.ofAdd (L w)) = (C.unif (e.comp φ)).e (.ofAdd w) ≫ Φ) (a : HomologyBasisIndex g → ℤ) (j : ℕ) :
    (C'.fc (e.comp ψ)).pt ((C.unif (e.comp φ)).e (.ofAdd ((C.unif (e.comp φ)).period fun i => a i / ℓ ^ j)) ≫ Φ) =
      sp e ≫ C'.tp ψ (frac ((c * intMat ℤ_[ℓ] f) *ᵥ fun i => (a i : ℤ_[ℓ])) j) := by
  have h1 := hc (f *ᵥ a) j
  have h2 : (fun i => ((f *ᵥ a) i : ℤ_[ℓ])) = intMat ℤ_[ℓ] f *ᵥ fun i => (a i : ℤ_[ℓ]) :=
    funext fun i => RingHom.map_mulVec (Int.castRingHom ℤ_[ℓ]) f a i
  have h3 : (fun i => ((f *ᵥ a) i : ℝ) / ℓ ^ j) = intMat ℝ f *ᵥ fun i => (a i : ℝ) / ℓ ^ j := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc, add_div]
  rw [mulVec_frac, h2, mulVec_mulVec, h3, ← h] at h1
  rw [← hΦ]
  exact h1.symm

theorem exists_hom (h₁ : AbelianSchemeFibreProperties) (h₃ : HomomorphismMatrix ℓ) (h₄ : LLinear) (h₅ : ChowLatticeMapIsHomomorphism) {e : Qbar →+* ℂ} (τ : ℂ →+* ℂ) {b b' c c'}
    (hb : C.IsBetti φ e b) (hb' : C.IsBetti φ (τ.comp e) b') (hc : C'.IsBetti ψ e c) (hc' : C'.IsBetti ψ (τ.comp e) c')
    {f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ} {L : E g →L[ℂ] E g'} {u : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ_[ℓ]}
    (h : ∀ a, L ((C.unif (e.comp φ)).period a) = (C'.unif (e.comp ψ)).period (intMat ℝ f *ᵥ a)) (hu : u * b = c * intMat ℤ_[ℓ] f) :
    ∃ (f' : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) (L' : E g →L[ℂ] E g'),
      (∀ a, L' ((C.unif ((τ.comp e).comp φ)).period a) = (C'.unif ((τ.comp e).comp ψ)).period (intMat ℝ f' *ᵥ a)) ∧
      u * b' = c' * intMat ℤ_[ℓ] f' := by
  have s (χ) := (((h₁ g _ _ U.𝒜).2.2 ℂ χ).2 (C.fc χ)).1
  have s' (χ) := (((h₁ g' _ _ U'.𝒜).2.2 ℂ χ).2 (C'.fc χ)).1
  obtain ⟨Φ, m, hΦ⟩ := h₅ g g' _ _ (C.unif (e.comp φ)) (C'.unif (e.comp ψ)) f L (s _) (s' _) h
  obtain ⟨Φ', m', mv⟩ := exists_move τ (C.fc (e.comp φ)) (C'.fc (e.comp ψ)) (C.fc ((τ.comp e).comp φ)) (C'.fc ((τ.comp e).comp ψ)) Φ m
  obtain ⟨f', L', h', hΦ'⟩ := h₄ g g' _ _ (C.unif ((τ.comp e).comp φ)) (C'.unif ((τ.comp e).comp ψ)) Φ' (s _) (s' _) m'
  refine ⟨f', L', h', (h₃ g' _ (C'.tate ψ)).2.2.2.2.1 g _ _ fun a j => ?_⟩
  obtain ⟨β, rfl⟩ := isUnit_betti C h₃ hb
  obtain ⟨a₀, w, hw⟩ := exists_int ((β⁻¹.1 * b') *ᵥ fun i => (a i : ℤ_[ℓ])) j
  have e1 : (b' *ᵥ fun i => (a i : ℤ_[ℓ])) = (β.1 *ᵥ fun i => (a₀ i : ℤ_[ℓ])) + (ℓ : ℤ_[ℓ]) ^ j • (β.1 *ᵥ w) := by
    rw [← mulVec_smul, ← mulVec_add, ← hw, mulVec_mulVec, Units.mul_inv_cancel_left]
  have e2 : ((u * b') *ᵥ fun i => (a i : ℤ_[ℓ])) =
      ((c * intMat ℤ_[ℓ] f) *ᵥ fun i => (a₀ i : ℤ_[ℓ])) + (ℓ : ℤ_[ℓ]) ^ j • (u *ᵥ (β.1 *ᵥ w)) := by
    rw [← mulVec_mulVec, e1, mulVec_add, mulVec_smul, mulVec_mulVec, hu]
  have k := hb a₀ j
  have k' := hb' a j
  rw [mulVec_frac] at k k'
  have e3 : C.tp φ (frac (b' *ᵥ fun i => (a i : ℤ_[ℓ])) j) = C.tp φ (frac (β.1 *ᵥ fun i => (a₀ i : ℤ_[ℓ])) j) := by
    rw [e1]; exact congrArg (C.fq φ).pt (cpt_frac h₃ _ _ _ j)
  rw [e3, sp_comp, Category.assoc, k] at k'
  have e4 := ((pt_comp C C' hc' h' hΦ' a j).symm.trans (mv _ _ k'.symm)).trans (congrArg (sp τ ≫ ·) (pt_comp C C' hc h hΦ a₀ j))
  have := epi_specMap (τ.comp e)
  have e5 := (cancel_epi _).1 (e4.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (sp_comp e τ).symm)))
  rw [mulVec_frac, mulVec_frac, e2, cpt_frac h₃]
  exact (pt_injective (C'.fq ψ) e5).symm

end ToriHomEmbeddingRigidity

theorem rigid (ℓ : ℕ) [Fact ℓ.Prime] (h₁ : AbelianSchemeFibreProperties) (h₂ : LOn) (h₃ : HomomorphismMatrix ℓ) (h₄ : LLinear) (h₅ : ChowLatticeMapIsHomomorphism) (h₆ : EmbeddingsDifferByEndomorphism) : HRigid ℓ := by
  intro d W g g' x y c u e e' _ _ hx hy ⟨f, L, _, hL, hu⟩
  obtain ⟨τ, rfl⟩ := h₆ e e'
  obtain ⟨φ, rfl⟩ := (((h₂ g d (W.U g)).2 Qbar).1 x).1 hx
  obtain ⟨ψ, rfl⟩ := (((h₂ g' d (W.U g')).2 Qbar).1 y).1 hy
  have p (n : ℕ) (χ : (W.U n).R →+* Qbar) (k : Qbar →+* ℂ) :
      (W.family n).period (k ∘ (W.U n).co χ) = ((W.D n).unif (k.comp χ)).period := (W.D n).period_spec (k.comp χ)
  obtain ⟨f', L', h', hu'⟩ := ToriHomEmbeddingRigidity.exists_hom (W.D g).toChoice (W.D g').toChoice h₁ h₃ h₄ h₅ τ ((W.D g).betti_spec φ e)
    ((W.D g).betti_spec φ (τ.comp e)) ((W.D g').betti_spec ψ e) ((W.D g').betti_spec ψ (τ.comp e)) (f := f) (L := L)
    (fun a => by rw [← p, ← p]; exact hL a) hu
  refine ⟨‖L'‖, f', L', le_rfl, fun a => ?_, hu'⟩
  rw [← p, ← p] at h'
  exact h' a

end AbelianMotives.ClassicalResults₂.VersalFamily
