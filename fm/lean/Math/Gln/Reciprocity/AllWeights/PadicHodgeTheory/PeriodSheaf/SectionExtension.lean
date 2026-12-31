import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.WittVectorQuotients
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.GradedPieces
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.FiniteColimits
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def WittModKerThetaPow (k : ℕ) : PerfectTestObject p ⥤ CommRingCat.{0} where
  obj c := .of (WittVector p c.T ⧸ RingHom.ker c.θ ^ k)
  map a := CommRingCat.ofHom (Ideal.quotientMap _ (WittVector.map a.f.f) (ker_pow_le a k))
  map_id _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ =>
    congrArg (Ideal.Quotient.mk _) (WittVector.ext fun _ => rfl)))
  map_comp _ _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ =>
    congrArg (Ideal.Quotient.mk _) (WittVector.ext fun _ => rfl)))

abbrev WittModKerThetaPowOver (h : PerfectTestObject p ⥤ Type) (k : ℕ) : h.Elements ⥤ CommRingCat.{0} := CategoryOfElements.π h ⋙ WittModKerThetaPow p k

def WittModKerThetaPow.mk (c : PerfectTestObject p) (k : ℕ) : WittVector p c.T →+* (WittModKerThetaPow p k).obj c := Ideal.Quotient.mk _

def toPeriodQuotient (c : PerfectTestObject p) (k n : ℕ) : (WittModKerThetaPow p k).obj c →+* AA c k n := Ideal.Quotient.factor (le_sup_left : _ ≤ WittIdealKerThetaPowSupPPow c k n)

theorem WittModKerThetaPow.tf (k : ℕ) (c : PerfectTestObject p) (n : ℕ) (a : (WittModKerThetaPow p k).obj c) (hn : n ≠ 0) (h : n • a = 0) : a = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := RingHom.ker c.θ ^ k) a
  refine Ideal.Quotient.eq_zero_iff_mem.2 (OntoA.mem_of_natCast_mul p
    ((WittVector.map c.s).comp (algebraMap ℤ_[p] (Ainf p))) _ (mem_of_p_mul c k) hn x (Ideal.Quotient.eq_zero_iff_mem.1 ?_))
  rw [← nsmul_eq_mul, map_nsmul]
  exact h

theorem WittModKerThetaPow.idem {k : ℕ} (hk : 0 < k) (c : PerfectTestObject p) (ε : (WittModKerThetaPow p k).obj c) (h : IsIdempotentElem ε) :
    ∃ τ : c.T, IsIdempotentElem τ ∧ WittModKerThetaPow.mk c k (WittVector.teichmuller p τ) = ε := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := RingHom.ker c.θ ^ k) ε
  obtain ⟨τ, ⟨hτ, e⟩, -⟩ := (basic c).idem _ (OntoA.idempotent_of_pow c.θ hk x h)
  exact ⟨τ, hτ, OntoA.mk_eq_of_idempotent c.θ k _ x ((hτ.map (WittVector.teichmuller p)).map _) h e⟩

theorem PieceA.map_mk (k : ℕ) {c c' : PerfectTestObject p} (u : c ⟶ c') (x : WittVector p c.T) :
    ((WittModKerThetaPow p k).map u).hom (WittModKerThetaPow.mk c k x) = WittModKerThetaPow.mk c' k (WittVector.map u.f.f x) := rfl

theorem PieceA.sh_eq_one (c : PerfectTestObject p) {τ : c.T} (h : IsIdempotentElem τ) (e : c.sh τ = 1) : τ = 1 :=
  ((basic c).idem 1 .one).unique ⟨h, e⟩ ⟨.one, map_one _⟩

theorem WittModKerThetaPow.map_eq_one {k : ℕ} (hk : 0 < k) {c c' : PerfectTestObject p} (u : c ⟶ c') {τ : c.T} (h : IsIdempotentElem τ) :
    (((WittModKerThetaPow p k).map u).hom (WittModKerThetaPow.mk c k (WittVector.teichmuller p τ)) = 1 ↔ u.f.f τ = 1) ∧ (u.g (c.sh τ) = 1 ↔ u.f.f τ = 1) := by
  rw [PieceA.map_mk, WittVector.map_teichmuller, (basic c).hom_sh c' u]
  refine ⟨⟨fun e => PieceA.sh_eq_one c' (h.map _) ?_, fun e => by rw [e, map_one, map_one]⟩,
    PieceA.sh_eq_one c' (h.map _), fun e => by rw [e, map_one]⟩
  have e' : WittVector.teichmuller p (u.f.f τ) - 1 ∈ RingHom.ker c'.θ ^ k := Ideal.Quotient.eq.1 e
  have e'' := Ideal.pow_le_self hk.ne' e'
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at e''
  exact e''

theorem exists_piece {k : ℕ} (hk : 0 < k) (h : PerfectTestObject p ⥤ Type) (c : h.Elements) (τ : c.1.T) (hτ : IsIdempotentElem τ) :
    ∃ (c' : h.Elements) (u : c ⟶ c'), IsPiece (WittModKerThetaPowOver h k) u (WittModKerThetaPow.mk c.1 k (WittVector.teichmuller p τ)) ∧
      Function.Surjective u.1.g ∧ RingHom.ker u.1.g = Ideal.span {1 - c.1.sh τ} ∧
      ∀ n (x : AA c.1 k n), AA.map u.1 k n x = 0 → AA.mk c.1 k n (WittVector.teichmuller p τ) * x = 0 := by
  obtain ⟨d, a, s₁, k₁, s₂, k₂, fac⟩ := piece.ob c.1 τ hτ
  obtain ⟨h₁, h₀⟩ := OntoA.of_ker a.f.f hτ k₁
  refine ⟨h.elementsMk d (h.map a c.2), ⟨a, rfl⟩, ⟨PieceA.surjective a s₁ k, ?_, fun e b hb => ?_⟩, s₂, k₂, PieceA.mul_eq_zero' a hτ s₁ h₀ k⟩
  · exact OntoA.ker_eq ((WittModKerThetaPow p k).map a).hom ((WittModKerThetaPow.map_eq_one hk a hτ).1.2 h₁) (PieceA.mul_eq_zero a hτ s₁ h₀ k)
  · obtain ⟨b', hb', -⟩ := fac e.1 b.1 ((WittModKerThetaPow.map_eq_one hk b.1 hτ).1.1 hb)
    exact ⟨⟨b', (h.map_comp_apply a b' c.2).symm.trans ((congrArg (fun t => h.map t c.2) hb').trans b.2)⟩, CategoryTheory.Functor.Elements.hom_ext hb'⟩

theorem nonempty_tensor_periodRing {k : ℕ} (hk : 0 < k) (h : PerfectTestObject p ⥤ Type) : Nonempty (Tens (WittModKerThetaPowOver h k)) :=
  nonempty_tens _ (fun c => WittModKerThetaPow.tf k c.1) fun c ε hε => by
    obtain ⟨τ, hτ, rfl⟩ := WittModKerThetaPow.idem hk c.1 ε hε
    obtain ⟨c', u, hu, -⟩ := exists_piece hk h c τ hτ
    exact ⟨c', u, hu⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
