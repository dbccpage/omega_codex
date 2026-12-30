import Gln.Results.AllFields.SenTheory.Statement
import Gln.PadicHodgeTheory.PeriodRings.SenTheorem
import Gln.ForMathlib.Lattices.LatticeLemmas
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Comparison
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.PeriodRing
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Main

set_option autoImplicit false

open Matrix Filter Topology PadicHodge Kronecker

noncomputable section
namespace SectionsAndComplements.Close.SenTheory
open MainClauses.ArithmeticGeometry.Ring

variable {p n : ℕ} [Fact p.Prime]

theorem exists_rational (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n : ℕ) : ∃ (m : ℕ) (δ : Fin m → Γ p) (Q : Matrix (Fin n × Fin m) (Fin n × Fin m) (Qp p)), 0 < m ∧ Q.det ≠ 0 ∧
    ∀ A : Matrix (Fin n) (Fin n) (Qp p), (∀ a b, A a b ∈ E) → ∃ X : Matrix (Fin n × Fin m) (Fin n × Fin m) ℚ_[p],
      Q * X.map (algebraMap _ _) = blockDiagonal (fun t => A.map (δ t)) * Q := by
  let b := Module.finBasis ℚ_[p] E
  let e : Fin (Module.finrank ℚ_[p] E) ≃ (E →ₐ[ℚ_[p]] Qp p) := Fintype.equivOfCardEq ((Fintype.card_fin _).trans (AlgHom.card ℚ_[p] E (Qp p)).symm)
  have ext (φ : E →ₐ[ℚ_[p]] Qp p) : ∃ γ : Γ p, ∀ x : E, γ x = φ x :=
    ⟨AlgEquiv.ofBijective (φ.liftNormal (Qp p)) (Algebra.IsAlgebraic.algHom_bijective _), fun x => φ.liftNormal_commutes (Qp p) x⟩
  choose γ hγ using ext
  let P := Algebra.embeddingsMatrixReindex ℚ_[p] (Qp p) b e
  have hP (i t) : P i t = e t (b i) := rfl
  have ne : P.det ≠ 0 := fun z => Algebra.discr_not_zero_of_basis ℚ_[p] b ((algebraMap ℚ_[p] (Qp p)).injective (by
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ_[p] (Qp p) b e, map_zero]
    exact (congrArg (· ^ 2) z).trans (zero_pow two_ne_zero)))
  refine ⟨_, fun t => γ (e t), 1 ⊗ₖ Pᵀ, Module.finrank_pos, by simp [det_kronecker, ne], fun A mem =>
    ⟨.of fun x y => b.repr (⟨_, mem x.1 y.1⟩ * b y.2) x.2, ?_⟩⟩
  ext ⟨a, t⟩ ⟨c, j⟩
  have s := congrArg (e t) (b.sum_repr (⟨_, mem a c⟩ * b j))
  rw [map_mul (e t), ← hγ (e t) ⟨_, mem a c⟩, map_sum] at s
  simp only [Algebra.smul_def, map_mul (e t), AlgHom.commutes] at s
  simp only [mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, transpose_apply, hP, map_apply, of_apply, blockDiagonal_apply,
    ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans s

theorem mem_inertia {g : Γ p} (h : Deg g 0 0) : g ∈ PeriodRingTheory.inertia ℤ_[p] ℚ_[p] := PeriodRingTheory.mem_inertia.2 fun x u => by
  obtain ⟨y, hy⟩ := u.exists_right_inv
  have one : (g x.val - x.val) * y.val = 1 := congrArg Subtype.val hy
  have a := h x.val (FontaineMazurTheory.Checks.DeRhamExamples.isIntegral_iff_norm.1 x.2)
  rw [pow_zero, pow_one, pow_one] at a
  have := (mul_le_of_le_one_right (norm_nonneg _) (FontaineMazurTheory.Checks.DeRhamExamples.isIntegral_iff_norm.1 y.2)).trans_lt a
  rw [← norm_mul, one, norm_one] at this
  exact this.false

variable {H : Subgroup (Γ p)} {r : LRep p n}

theorem sen (h : IsRepL H r) (hb : ∀ δ, W.HasWeightEigenbasis₂ r δ fun _ => 0) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ PeriodRingTheory.inertia ℤ_[p] ℚ_[p] → r g = 1 := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen h.1).isCompact
  obtain ⟨E, _, mem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field (MonoidHom.mk' (fun g : H => r g) fun a b => h.2.1 _ a.2 _ b.2)
    (continuousOn_iff_continuous_domRestrict.1 h.2.2)
  obtain ⟨m, δ, Q, pos, ne, rat⟩ := exists_rational E n
  obtain ⟨f, value, moves⟩ := FontaineMazurTheory.Automorphy.CMFields.Comparison.exists_ofComplex p
  choose U A hU hA using fun t => hb (δ t)⁻¹
  choose V hV fix using fun z : (Fin n × Fin m) × Fin n × Fin m => G.open_stab (Q z.1 z.2)
  let L := H ⊓ (⨅ t, U t) ⊓ ⨅ z, V z
  have hL : IsOpen (L : Set (Γ p)) := by
    simp only [L, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (h.1.inter (isOpen_iInter_of_finite hU)).inter (isOpen_iInter_of_finite hV)
  let D (g : L) := blockDiagonal fun t => (r g).val.map (δ t)
  choose X hX using fun g : L => rat _ (mem ⟨g, g.2.1.1⟩)
  replace hX (g : L) : Q * (X g).map (algebraMap _ _) = D g * Q := hX g
  have u : IsUnit Q := (isUnit_iff_isUnit_det Q).2 ne.isUnit
  have inj {Y Z : Matrix (Fin n × Fin m) (Fin n × Fin m) ℚ_[p]} (e : Q * Y.map (algebraMap _ _) = Q * Z.map (algebraMap _ _)) : Y = Z :=
    Matrix.map_injective (algebraMap ℚ_[p] (Qp p)).injective (u.mul_left_cancel e)
  have one : r 1 = 1 := by simpa using h.2.1 1 H.one_mem 1 H.one_mem
  have Dm (a b : L) : D (a * b) = D a * D b := by
    simp only [D, ← blockDiagonal_mul, ← Matrix.map_mul, Subgroup.coe_mul, h.2.1 _ a.2.1.1 _ b.2.1.1, Units.val_mul]
  have D1 : D 1 = 1 := by
    simp only [D, Subgroup.coe_one, one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    exact blockDiagonal_one
  let ρ₀ : L →* Matrix (Fin n × Fin m) (Fin n × Fin m) ℚ_[p] :=
    ⟨⟨X, inj (by rw [hX, D1, Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul])⟩, fun a b => inj (by
      rw [hX, Matrix.map_mul, ← mul_assoc, hX, mul_assoc, hX, Dm, mul_assoc])⟩
  have cD : Continuous D := Continuous.matrix_blockDiagonal (continuous_pi fun t =>
    (h.2.2.comp_continuous continuous_subtype_val fun g : L => g.2.1.1).matrix_map (AddMonoidHomClass.isometry_of_norm (δ t) (norm_gal (δ t))).continuous)
  have cX : Continuous X := continuous_matrix fun a b => (algebraMap_isometry ℚ_[p] (Qp p)).isEmbedding.continuous_iff.2
    (((continuous_const (y := Q⁻¹).matrix_mul (cD.matrix_mul (continuous_const (y := Q)))).matrix_elem a b).congr fun g => by
      rw [← hX, nonsing_inv_mul_cancel_left _ _ ne.isUnit]; rfl)
  let ρ := ((reindexAlgEquiv ℚ_[p] ℚ_[p] (finProdFinEquiv (m := n) (n := m))).toMonoidHom.comp ρ₀).toHomUnits
  have cρ : Continuous ρ := Units.continuous_iff.2 ⟨cX.matrix_reindex _ _, (cX.comp continuous_inv).matrix_reindex _ _⟩
  let c := PeriodRingTheory.toC ℤ_[p] ℚ_[p]
  let B := blockDiagonal fun t => (A t).val.map f
  have neB : B.det ≠ 0 := by
    rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.2 fun t _ => (f.map_det _).symm.trans_ne ((map_ne_zero f).2 (A t).det_ne_zero)
  have neQ : (Q.map c).det ≠ 0 := (c.map_det _).symm.trans_ne ((map_ne_zero c).2 ne)
  obtain ⟨M, hM⟩ : ∃ M, Q.map c * M = B := ⟨_, mul_nonsing_inv_cancel_left _ B neQ.isUnit⟩
  have key (g : L) : (X g).map (c.comp (algebraMap ℚ_[p] _)) * M.map (g.val • ·) = M := by
    let s := MulSemiringAction.toRingHom _ (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[p] ℚ_[p]) g.val
    have q : (Q.map c).map s = Q.map c := Matrix.ext fun a b => (PeriodRingTheory.smul_toCompletion _ _).trans (congrArg c (fix (a, b) _ (Subgroup.mem_iInf.1 g.2.2 _)))
    have b : (D g).map c * B.map s = B := by
      simp only [D, B, blockDiagonal_map _ _ (map_zero _), ← blockDiagonal_mul]
      refine congrArg _ (funext fun t => ?_)
      have := congrArg (·.map f) (hA t g (Subgroup.mem_iInf.1 g.2.1.2 t))
      simp only [zpow_zero, diagonal_one, mul_one, Matrix.map_mul] at this
      refine Eq.trans (congrArg₂ _ (Matrix.ext fun a b => (value _).symm) (Matrix.ext fun a b => (moves _ _).symm)) this
    have x := congrArg (·.map c) (hX g)
    simp only [Matrix.map_mul] at x
    refine ((isUnit_iff_isUnit_det _).2 neQ.isUnit).mul_left_cancel ?_
    change _ * (((X g).map (algebraMap _ _)).map c * M.map s) = _
    rw [← mul_assoc, x, mul_assoc, hM, ← q, ← Matrix.map_mul, hM, b]
  obtain ⟨T, hT, triv⟩ := PeriodRingTheory.sen p (c.comp (algebraMap ℚ_[p] _))
    (fun x le => PeriodRingTheory.norm_toCompletion_le_one_iff.2 (FontaineMazurTheory.Checks.DeRhamExamples.isIntegral_iff_norm.2 ((norm_algebraMap' _ x).trans_le le)))
    L (L.isClosed_of_isOpen hL) (mem_of_superset (hL.mem_nhds L.one_mem) fun _ a _ => a) ρ cρ (reindex finProdFinEquiv finProdFinEquiv M)
    (by rw [det_reindex_self]; exact right_ne_zero_of_mul (((det_mul _ _).symm.trans (congrArg det hM)).trans_ne neB)) fun g => by
      refine Eq.trans ?_ (congrArg (reindex finProdFinEquiv finProdFinEquiv) (key g))
      exact submatrix_mul_equiv ((X g).map (c.comp (algebraMap ℚ_[p] _))) (M.map (g.val • ·)) _ finProdFinEquiv.symm _
  refine ⟨T ⊓ L, hT.inter hL, fun g hg i => Units.ext (Matrix.ext fun a b => (δ ⟨0, pos⟩).injective ?_)⟩
  have x : X ⟨g, hg.2⟩ = 1 := (reindexAlgEquiv ℚ_[p] ℚ_[p] (finProdFinEquiv (m := n) (n := m))).injective
    ((congrArg Units.val (triv ⟨g, hg.2⟩ hg.1 i)).trans (map_one _).symm)
  have d : D ⟨g, hg.2⟩ = 1 := u.mul_right_cancel (by rw [← hX, x, Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul])
  have := congrFun₂ d (a, ⟨0, pos⟩) (b, ⟨0, pos⟩)
  simpa [D, one_apply, apply_ite (δ ⟨0, pos⟩)] using this

theorem finite_of_basis (h : IsRepL H r) (hb : ∀ δ, W.HasWeightEigenbasis₂ r δ fun _ => 0) : (r '' {g | g ∈ H ∧ Deg g 0 0}).Finite := by
  obtain ⟨U, hU, triv⟩ := sen h hb
  let J := H ⊓ PeriodRingTheory.inertia ℤ_[p] ℚ_[p]
  let φ : J →* GL (Fin n) (Qp p) := .mk' (fun g => r g) fun a b => h.2.1 _ a.2.1 _ b.2.1
  have := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := U.finiteIndex_of_finite_quotient
  have k : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := U.subgroupOf J) fun g m => triv g m g.2.2
  have fin : Finite φ.range := Nat.finite_of_card_ne_zero (Subgroup.index_ker φ ▸ k.index_ne_zero)
  exact (Set.finite_coe_iff.1 fin).subset fun _ ⟨g, m, e⟩ => MonoidHom.mem_range.2 ⟨⟨g, m.1, mem_inertia m.2⟩, e⟩

theorem basis_of {δ} (o : IsOpen (H : Set (Γ p))) (h : HasHT H r δ (Multiset.replicate n 0)) : W.HasWeightEigenbasis₂ r δ fun _ => 0 := by
  obtain ⟨a, eq, k⟩ := W.exists_hodgeTateBasis_of_card_eq o h (Multiset.card_replicate ..)
  rwa [show a = fun _ => 0 from funext fun l => Multiset.eq_of_mem_replicate (eq ▸ Multiset.mem_map_of_mem a (Finset.mem_univ_val l))] at k

theorem has_of {δ} (h : IsRepL H r) (k : W.HasWeightEigenbasis₂ r δ fun _ => 0) : HasHT H r δ (Multiset.replicate n 0) := by
  simpa using k.has h

theorem of_finite (h : IsRepL H r) (fin : (r '' {g | g ∈ H ∧ Deg g 0 0}).Finite) : DeR H r ∧ ∀ δ, HasHT H r δ (Multiset.replicate n 0) := by
  have one : r 1 = 1 := by simpa using h.2.1 1 H.one_mem 1 H.one_mem
  have near := (h.2.2.continuousAt (h.1.mem_nhds H.one_mem)).eventually_mem
    (((fin.image Units.val).sdiff (t := {1})).isClosed.isOpen_compl.mem_nhds fun m => m.2 (congrArg Units.val one))
  obtain ⟨E, _, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 near
  have k : IsRepL (H ⊓ E.fixingSubgroup) r := ⟨h.1.inter E.fixingSubgroup_isOpen, fun a x b y => h.2.1 a x.1 b y.1, h.2.2.mono fun _ x => x.1⟩
  obtain ⟨c, w⟩ := (local_admissibility_laws p).unr n _ r k fun g m d => Units.ext (not_not.1 fun ne => sub m.2 ⟨⟨_, ⟨g, ⟨m.1, d⟩, rfl⟩, rfl⟩, ne⟩)
  exact ⟨((local_admissibility_laws p).desc n H _ r inf_le_left h).1 ((local_admissibility_laws p).cris_dR n _ r c), fun δ => has_of h (basis_of k.1 (w δ))⟩

theorem isRepL {K : PadicCoeffField p} (h : IsRep K r) : IsRepL K.fixingSubgroup r :=
  have := h.finite
  ⟨K.fixingSubgroup_isOpen, h.mul, h.continuous⟩

theorem localSen : Local := fun p _ n K r h => by
  have k := isRepL h
  obtain ⟨A, -, -, F, -⟩ := functors p n K r h
  tfae_have 1 → 3 := fun fin => by
    obtain ⟨d, w⟩ := of_finite k fin
    refine ⟨A.deRham.2.2 d, fun τ => ?_⟩
    obtain ⟨h', -, -, count, iff⟩ := (F (A.deRham.2.2 d)).weights τ
    rwa [(iff _).1 (w τ)]
  tfae_have 3 → 2 := fun ⟨d, w⟩ τ => by
    obtain ⟨h', -, -, count, iff⟩ := (F d).weights τ
    exact (iff _).2 (Multiset.ext.2 fun a => (w τ a).symm.trans (count a))
  tfae_have 2 → 1 := fun w => finite_of_basis k fun δ => basis_of k.1 (w δ)
  tfae_finish

end SectionsAndComplements.Close.SenTheory
