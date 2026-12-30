import Gln.Results.Clauses.AutomorphicForms.Functoriality.LinearAlgebraSteps
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ZariskiClosure
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.TensorRepresentations
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.UnitaryPart
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.JordanDecomposition
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.BurnsideBlocks
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.KleinInequality
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HarmonicForm
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HarmonicAdjoint
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HarmonicOperations
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Mostow
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.SelfAdjointGroups
import Gln.Results.Clauses.Motives.Projectors.NewtonIdentities

set_option autoImplicit false

open Matrix

namespace MainClauses.ArithmeticGeometry.FunctorialOperations

open SatoTateMaximalCompact

namespace AlgebraicSemisimplicity

section
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem stable_span {S S' : Set (Matrix n n ℂ)} (h : S' ⊆ Submodule.span ℂ S) {U : Submodule ℂ (n → ℂ)} (hU : Stable S U) : Stable S' U := by
  intro x hx v hv
  have hx' : x ∈ Submodule.span ℂ S := h hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hU y hy v hv
  | zero => simp
  | add a b _ _ ha hb => rw [add_mulVec]; exact U.add_mem ha hb
  | smul c a _ ha => rw [smul_mulVec]; exact U.smul_mem c ha

omit [DecidableEq n] in
theorem semisimple_span {S S' : Set (Matrix n n ℂ)} (h : S ⊆ Submodule.span ℂ S') (h' : S' ⊆ Submodule.span ℂ S) (hS : SatoTateMaximalCompact.IsSemisimple S) :
    SatoTateMaximalCompact.IsSemisimple S' := fun U hU => (hS U (stable_span h hU)).imp fun _ e => ⟨e.1, stable_span h' e.2⟩

theorem mem_zariskiClosure_unitary {H : Subgroup (GL n ℂ)} (hH : IsAlg H) (hA : IsSelfAdj H) {h : GL n ℂ} (hh : h ∈ H) : h ∈ zariskiClosureGL (SelfAdj.uni H : Set (GL n ℂ)) := by
  obtain ⟨u, hu, s, rfl, -, -, hz⟩ := SelfAdj.polar (st_sqrt zariskiClosureProperties_holds st_part (st_jordan zariskiClosureProperties_holds st_part)) hH hA hh
  obtain ⟨G, hG⟩ := zariskiClosureProperties_holds.group (SelfAdj.uni H)
  have hu' := subset_zariskiClosureGL _ hu
  rw [← hG] at hz hu' ⊢
  exact G.mul_mem hu' hz

theorem exists_conj {M M' s s' : Matrix n n ℂ} (e : M.charpoly = M'.charpoly) (h : IsPart id M s) (h' : IsPart id M' s') :
    ∃ X : GL n ℂ, X.val * s = s' * X.val := by
  classical
  have f (α : ℂ) : GeneralisedEigenspaceScalar.E M α ≃ₗ[ℂ] GeneralisedEigenspaceScalar.E M' α := LinearEquiv.ofFinrankEq _ _ (by rw [GeneralisedEigenspaceScalar.finrank_E, GeneralisedEigenspaceScalar.finrank_E, e])
  let a := LinearEquiv.ofBijective (DirectSum.coeLinearMap (GeneralisedEigenspaceScalar.E M)) (GeneralisedEigenspaceScalar.internal M)
  let a' := LinearEquiv.ofBijective (DirectSum.coeLinearMap (GeneralisedEigenspaceScalar.E M')) (GeneralisedEigenspaceScalar.internal M')
  let L : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) := a.symm.trans ((DirectSum.congrLinearEquiv f).trans a')
  have hL (α : ℂ) (v : GeneralisedEigenspaceScalar.E M α) : L v = f α v := by
    have : a.symm v = DirectSum.lof ℂ ℂ (fun α => GeneralisedEigenspaceScalar.E M α) α v := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_lof (GeneralisedEigenspaceScalar.E M) α v).symm
    show a' (DirectSum.lmap (fun α => (f α).toLinearMap) (a.symm v)) = _
    rw [this, DirectSum.lmap_lof]
    exact DirectSum.coeLinearMap_lof (GeneralisedEigenspaceScalar.E M') α _
  refine ⟨⟨LinearMap.toMatrix' L.toLinearMap, LinearMap.toMatrix' L.symm.toLinearMap, ?_, ?_⟩, SatoTateMaximalCompact.GeneralisedEigenspaceScalar.ext M fun α k v hv => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · obtain ⟨k', hk⟩ := GeneralisedEigenspaceScalar.mem_E.1 (f α ⟨v, GeneralisedEigenspaceScalar.mem_E.2 ⟨k, hv⟩⟩).2
    rw [← hL] at hk
    rw [← mulVec_mulVec, ← mulVec_mulVec, h α k v hv, mulVec_smul, LinearMap.toMatrix'_mulVec]
    exact (h' α k' _ hk).symm
end

variable {n m l : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ}

theorem newton (M M' : Matrix (Fin n) (Fin n) ℂ) (h : ∀ j : ℕ, (M ^ j).trace = (M' ^ j).trace) : M.charpoly = M'.charpoly := by
  obtain ⟨Q, hQ⟩ := Projector.Image.exists_charpoly ℂ fun j => (M' ^ j).trace
  rw [hQ ℂ (RingHom.id ℂ) n M h, hQ ℂ (RingHom.id ℂ) n M' fun _ => rfl]

theorem trace_part (hr : IsAlgebraic r) {g s : GL (Fin n) ℂ} (h : IsPart id g.val s.val) : (r g).val.trace = (r s).val.trace := by
  have := (st_jordan zariskiClosureProperties_holds st_part).map (H := ⊤) ((Units.coeHom _).comp (r.comp (Subgroup.subtype _))) ⟨g, trivial⟩ ⟨s, trivial⟩
    (fun i j => ⟨_, hr i j, fun _ => rfl⟩) ⟨rfl, fun _ _ _ _ => rfl⟩ h
  refine .trans ?_ (st_part.trace this).symm
  rw [Multiset.map_id]
  exact trace_eq_sum_roots_charpoly _

theorem trace_congr (hr : IsAlgebraic r) {g g' : GL (Fin n) ℂ} (e : g.val.charpoly = g'.val.charpoly) : (r g).val.trace = (r g').val.trace := by
  obtain ⟨s, hs⟩ := st_part.unit (ψ := id) g fun _ h => h
  obtain ⟨s', hs'⟩ := st_part.unit (ψ := id) g' fun _ h => h
  obtain ⟨X, hX⟩ := exists_conj e hs hs'
  obtain rfl : s' = X * s * X⁻¹ := eq_mul_inv_of_mul_eq (Units.ext hX.symm)
  rw [trace_part hr hs, trace_part hr hs', map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, trace_units_conj]

theorem charpoly (hr : IsAlgebraic r) {g g' : GL (Fin n) ℂ} (e : g.val.charpoly = g'.val.charpoly) : (r g).val.charpoly = (r g').val.charpoly := by
  refine newton _ _ fun j => ?_
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow]
  refine trace_congr hr (newton _ _ fun i => ?_)
  simp only [Units.val_pow_eq_pow_val, trace_eq_sum_roots_charpoly, Projector.Image.roots_pow, e]

theorem pull (hr : IsAlgebraic r) : ∀ f ∈ regularFunctionsGL (Fin m), (fun g => f (r g)) ∈ regularFunctionsGL (Fin n) :=
  ZariskiClosure.ind (P := fun f => (fun g => f (r g)) ∈ regularFunctionsGL (Fin n)) hr (fun i j => by simpa only [map_inv] using ZariskiClosure.inv _ (hr i j)) ZariskiClosure.const_mem
    (fun _ _ => ZariskiClosure.add_mem') fun _ _ => ZariskiClosure.mul_mem'

theorem semisimple {G : Type} [Group G] (ρ : G →* GL (Fin n) ℂ) (hr : IsAlgebraic r) (h : SatoTateMaximalCompact.IsSemisimple (Set.range fun g => (ρ g).val)) :
    SatoTateMaximalCompact.IsSemisimple (Set.range fun g => (r (ρ g)).val) := by
  obtain ⟨Z, hZ⟩ := zariskiClosureProperties_holds.group ρ.range
  have alg : IsAlg Z := by
    show zariskiClosureGL (Z : Set (GL (Fin n) ℂ)) ⊆ Z
    rw [hZ]
    exact zariskiClosure_subset_of_subset le_rfl
  have mem (a : G) : ρ a ∈ Z := by
    rw [← SetLike.mem_coe, hZ]
    exact subset_zariskiClosureGL _ ⟨a, rfl⟩
  have span {p : ℕ} (T : GL (Fin n) ℂ → Matrix (Fin p) (Fin p) ℂ) (hT : ∀ i j, (fun g => T g i j) ∈ regularFunctionsGL (Fin n)) {g} (hg : g ∈ Z) :
      T g ∈ Submodule.span ℂ (Set.range fun a => T (ρ a)) := by
    refine Submodule.span_mono ?_ (zariskiClosureProperties_holds.span ρ.range T hT g (hZ ▸ hg))
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  have ss : SatoTateMaximalCompact.IsSemisimple (subgroupMatrices Z) := by
    refine semisimple_span ?_ ?_ h
    · rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨_, mem a, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact span Units.val ZariskiClosure.entry_mem hg
  obtain ⟨g, hg⟩ := mostowSelfAdjoint_of_parts zariskiClosureProperties_holds st_tens st_blocks (st_harmonicSum (st_harmonic st_klein)) (st_ops st_tens) st_adjoint _ Z alg ss
  have alg' := zariskiClosureProperties_holds.alg_conj g Z alg
  have := isCompact_iff_compactSpace.1 (SelfAdj.compact zariskiClosureProperties_holds alg')
  have : CompactSpace (SelfAdj.uni (conj g Z)) := this
  have hT (i j) : (fun x => (r (g⁻¹ * x * g⁻¹⁻¹)).val i j) ∈ regularFunctionsGL (Fin n) := zariskiClosureProperties_holds.move _ _ _ (hr i j)
  let T : SelfAdj.uni (conj g Z) →* Matrix (Fin m) (Fin m) ℂ := (Units.coeHom _).comp (r.comp ((MulAut.conj g⁻¹).toMonoidHom.comp (Subgroup.subtype _)))
  refine semisimple_span ?_ ?_ ((st_compact zariskiClosureProperties_holds).semisimple T (continuous_matrix fun i j => (zariskiClosureProperties_holds.continuous _ (hT i j)).comp continuous_subtype_val))
  · rintro _ ⟨⟨_, ⟨y, hy, rfl⟩, hu⟩, rfl⟩
    refine span (fun x => (r x).val) hr (g := g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹) ?_
    simpa [mul_assoc] using hy
  · rintro _ ⟨a, rfl⟩
    have e := zariskiClosureProperties_holds.span _ (fun x => (r (g⁻¹ * x * g⁻¹⁻¹)).val) hT _ (mem_zariskiClosure_unitary alg' hg (h := g * ρ a * g⁻¹) ⟨_, mem a, rfl⟩)
    have e' : g⁻¹ * (g * ρ a * g⁻¹) * g⁻¹⁻¹ = ρ a := by group
    simp only [e'] at e
    refine Submodule.span_mono ?_ e
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem dense (f) (hf : f ∈ regularFunctionsGL (Fin n)) (h : ∀ g : GL (Fin n) ℂ, g.val ∈ specialUnitaryGroup (Fin n) ℂ → f g = 0) (g : GL (Fin n) ℂ) (hg : g.val.det = 1) :
    f g = 0 := by
  let H := (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker
  have mem (x : GL (Fin n) ℂ) : x ∈ H ↔ x.val.det = 1 := Units.ext_iff
  have alg : IsAlg H := fun x hx => by
    have := hx ((mvPolynomialX (Fin n) (Fin n) ℂ).det - 1) fun y hy => by rw [map_sub, ZariskiClosure.eval_det, (mem y).1 hy, map_one, sub_self]
    rw [map_sub, ZariskiClosure.eval_det, map_one, sub_eq_zero] at this
    exact (mem x).2 this
  have adj : IsSelfAdj H := fun x hx => ⟨star x, (mem _).2 ((det_conjTranspose x.val).trans (by rw [(mem x).1 hx, star_one])), rfl⟩
  exact zariskiClosureProperties_holds.vanish _ f hf (fun x hx => h x (mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 hx.2, (mem x).1 hx.1⟩)) g
    (mem_zariskiClosure_unitary alg adj ((mem g).2 hg))

end AlgebraicSemisimplicity

theorem st_alg : St_alg where
  semisimple _ _ _ _ _ ρ := AlgebraicSemisimplicity.semisimple ρ
  charpoly _ _ _ _ _ h e := AlgebraicSemisimplicity.charpoly h e
  newton _ := AlgebraicSemisimplicity.newton
  comp _ _ _ _ _ h h' i j := AlgebraicSemisimplicity.pull h _ (h' i j)
  dense := AlgebraicSemisimplicity.dense

end MainClauses.ArithmeticGeometry.FunctorialOperations
