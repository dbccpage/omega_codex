import Gln.Results.Clauses.EtaleCohomology.SmoothProper.PuritySteps
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Main
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs

set_option autoImplicit false

noncomputable section

open Matrix TensorProduct PadicHodge MainClauses.ArithmeticGeometry.Ring MainClauses.ArithmeticGeometry.Ring.WeilMatrix

namespace MainClauses.ArithmeticGeometry.Proper

namespace PadicSummands

variable {p n n' : ℕ} [Fact p.Prime] {K L : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (Qp p)} {ρ' : Γ p → GL (Fin n') (Qp p)}
  {A : Matrix (Fin n') (Fin n) (Qp p)} {C : Matrix (Fin n) (Fin n') (Qp p)}

section

variable {T : Type} [CommRing T] [Algebra (Qp p) T] {σ : Γ p → T →ₐ[Qp p] T} {φ : T →ₐ[Qp p] T} {D : T →ₗ[Qp p] T}

theorem ac_up {m : Type} {g} (h : (ρ' g).val * A = A * (ρ g).val) (B : Matrix (Fin n) m T) : ac σ ρ' g (up T A * B) = up T A * ac σ ρ g B := by
  rw [WeilMatrix.ac, WeilMatrix.ac, Matrix.map_mul, up_map, ← Matrix.mul_assoc, ← up_mul, h, up_mul, Matrix.mul_assoc]

theorem functorial (S : Setup σ φ D) {e} (he : IsPrimitiveInvariantIdempotent σ φ L e) (le : K ≤ L) (hA : ∀ g ∈ K.fixingSubgroup, (ρ' g).val * A = A * (ρ g).val)
    {V : GL (Fin n) T} {V' : GL (Fin n') T} (i : IsInvariantMatrix σ ρ L V.val) (i' : IsInvariantMatrix σ ρ' L V'.val) {r N r' N'} (w : IsWeilDeligneMatrix σ φ D ρ K V.val r N)
    (w' : IsWeilDeligneMatrix σ φ D ρ' K V'.val r' N') :
    ∃ X : Matrix (Fin n') (Fin n) (Qp p), up T A * e • V.val = e • V'.val * up T X ∧ N' * X = X * N ∧
      ∀ g ∈ K.fixingSubgroup, ∀ i j, HasDegree g i j → r' g * X = X * r g := by
  obtain ⟨X, hX⟩ := he.quot i' (B := up T A * V.val) fun g hg => by
    rw [ac_up (hA g (IntermediateField.fixingSubgroup_antitone le hg)), i g hg]
  rw [← Matrix.mul_smul] at hX
  have w := S.smul he.finite he.fixed w
  have w' := S.smul he.finite he.fixed w'
  refine ⟨X, hX, cancel (W := V') (S.ne he) ?_, fun g hg i j d => S.cancel (W := V') (S.ne he) i ?_⟩
  · have lin (B : Matrix (Fin n) (Fin n) T) : (up T A * B).map D = up T A * B.map D :=
      Matrix.ext fun i j => by simp [up, mul_apply, ← Algebra.smul_def]
    rw [up_mul, up_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← w'.mono, ← mul_up_D, ← hX, lin, w.mono, Matrix.mul_assoc]
  · have move : ac σ ρ' g (e • V'.val) * up T X = up T A * ac σ ρ g (e • V.val) := by rw [← ac_up (hA g hg), hX, ac_mul, up_map]
    rw [up_mul, up_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← w'.weil g hg i j d, ← mul_up_map _ _ X, ← mul_up_map _ _ X, ← hX, move,
      Matrix.map_mul, Matrix.map_mul, up_map, up_map, w.weil g hg i j d, Matrix.mul_assoc]

end

variable (one : C * A = 1) (hC : ∀ g ∈ K.fixingSubgroup, (ρ g).val * C = C * (ρ' g).val)
include one hC

theorem isRep (h : IsRep K ρ') : IsRep K ρ := by
  have eq (g) (hg : g ∈ K.fixingSubgroup) : (ρ g).val = C * (ρ' g).val * A := by rw [← hC g hg, Matrix.mul_assoc, one, Matrix.mul_one]
  refine ⟨h.finite, fun a ha b hb => Units.ext ?_, ContinuousOn.congr ?_ eq⟩
  · rw [eq _ (mul_mem ha hb), h.mul a ha b hb, Units.val_mul, Units.val_mul, eq b hb, ← Matrix.mul_assoc, ← hC a ha]
    simp only [Matrix.mul_assoc]
  · exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn h.continuous

theorem span {B : Type} [CommRing B] [Algebra ℤ_[p] B] {σ : Γ p → B →ₐ[ℤ_[p]] B}
    (h : Submodule.span (Qp p ⊗[ℤ_[p]] B) (D σ K ρ').carrier = ⊤) : Submodule.span (Qp p ⊗[ℤ_[p]] B) (D σ K ρ).carrier = ⊤ := by
  have le : Submodule.span _ (D σ K ρ').carrier ≤ (Submodule.span _ (D σ K ρ).carrier).comap (up (Qp p ⊗[ℤ_[p]] B) C).mulVecLin :=
    Submodule.span_le.2 fun d hd => Submodule.subset_span (Admissible.mem_D.2 fun g hg => by
      have := ac_up (σ := fun g => coeffTensorMap (Qp p) (σ g)) (hC g hg) (replicateCol Unit d)
      exact (funext fun l => congrFun₂ this l ()).trans (congrArg (up _ C *ᵥ ·) (Admissible.mem_D.1 hd g hg)))
  refine top_unique fun y _ => ?_
  have := le (x := up _ A *ᵥ y) (h ▸ trivial)
  rwa [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← up_mul, one, up_one, one_mulVec] at this

theorem pure (hA : ∀ g ∈ K.fixingSubgroup, (ρ' g).val * A = A * (ρ g).val) {r N r' N'} (h : IsWeilDeligneBasis K ρ r N) (h' : IsWeilDeligneBasis K ρ' r' N')
    {g} (hg : g ∈ K.fixingSubgroup) {j : ℕ} (d : HasDegree g 0 j) {Q w} (k : ReciprocityAllWeights.WeightMonodromy₂.IsPure (r' g) N' Q w) : ReciprocityAllWeights.WeightMonodromy₂.IsPure (r g) N Q w := by
  obtain ⟨L, V, le, _, i, h⟩ := FontaineWeilDeligne.basis_iff.1 h
  obtain ⟨L', V', -, _, i', h'⟩ := FontaineWeilDeligne.basis_iff.1 h'
  obtain ⟨e, he, -⟩ := WeilConstants.exists_prim (base p) (L := L ⊔ L') inferInstance 1
  have S := WeilConstants.setup (base p)
  obtain ⟨X, x, a, b⟩ := functorial S he (le.trans le_sup_left) hA (i.mono le_sup_left) (i'.mono le_sup_right) h h'
  obtain ⟨Y, y, a', b'⟩ := functorial S he (le.trans le_sup_left) hC (i'.mono le_sup_right) (i.mono le_sup_left) h' h
  refine k.of_retract (cancel (W := V) (S.ne he) ?_) (b g hg _ _ d) (b' g hg _ _ d) a a'
  rw [up_mul, ← Matrix.mul_assoc, ← y, Matrix.mul_assoc, ← x, ← Matrix.mul_assoc, ← up_mul, one, up_one, Matrix.one_mul, Matrix.mul_one]

omit one hC in
theorem exists_field {H : Subgroup (Γ p)} (h : IsOpen (H : Set (Γ p))) : ∃ K : PadicCoeffField p, K.fixingSubgroup = H :=
  ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen h⟩⟩

end PadicSummands

open PadicSummands in
theorem atP : PadicPurityOfSummands := by
  rintro p r r' _ H ρ ρ' ⟨A, C, one, h⟩
  have hC (g hg) := (h g hg).2.symm
  have W := (base p).words
  refine ⟨fun s => ?_, fun w ⟨dR, ⟨D', N', wd'⟩, k⟩ => ?_⟩
  · obtain ⟨K, rfl⟩ := exists_field s.1.1
    obtain ⟨rep, s⟩ := (W.adm _ K ρ').2.1.1 s
    have F := (functors p r K ρ (isRep one hC rep)).1.semistable
    exact F.2.1.1 (F.1.2 (span one hC (Admissible.span_of_basis s)))
  · obtain ⟨K, rfl⟩ := exists_field dR.1.1
    obtain ⟨rep, s⟩ := (W.adm _ K ρ').2.2.1 dR
    obtain ⟨F, -, G, -⟩ := functors p r K ρ (isRep one hC rep)
    have dR := F.deRham.1.2 (span one hC (Admissible.span_of_basis s))
    refine ⟨F.deRham.2.1 dR, (G.exists_iff.1 dR).imp fun D => .imp fun N => (G.agrees D N).1, fun D N wd Φ mem j pos d => ⟨?_,
      pure one hC (fun g hg => (h g hg).1) ((W.wd _ _ _ _ _).1 wd).2 ((W.wd _ _ _ _ _).1 wd').2 mem ((W.deg _ _ _).1 d)
        (k D' N' wd' Φ mem j pos d).2⟩⟩
    simpa using ((G.laws D N ((G.agrees D N).2 wd)).2.2 Φ mem 0 j ((W.deg _ _ _).1 d)).1

end MainClauses.ArithmeticGeometry.Proper
