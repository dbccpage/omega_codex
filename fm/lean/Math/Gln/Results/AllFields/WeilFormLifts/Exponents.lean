import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.Results.AllFields.SatoTate.Weights
import Gln.Results.AllFields.WeilForm.Main
import Gln.Results.Clauses.GaloisRepresentations.Artin.RootsOfUnity
import Gln.Results.Clauses.Motives.Projectors.NewtonIdentities
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gr.Fn
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Fld Gal Qb)
open AutomorphicTensorProduct (Isob)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open WeilForm (IsContinuous twist)

open scoped Matrix.Norms.L2Operator in
theorem moduli {m : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (U : ∀ j, unitaryGroup (Fin (d j)) ℂ) (c : ι → ℂ)
    (h : ∀ e : ℕ, (M ^ e).trace = ∑ j, c j ^ e * ((U j).val ^ e).trace) : M.charpoly.roots.map norm = ∑ j, .replicate (d j) ‖c j‖ := by
  rw [← Artin.roots_unique m M (∑ j, (U j).val.charpoly.roots.map (c j * ·)) fun e => ?_]
  · refine (map_sum (Multiset.mapAddMonoidHom norm) _ _).trans (Finset.sum_congr rfl fun j _ => Multiset.eq_replicate.2 ⟨?_, fun x hx => ?_⟩)
    · exact (Multiset.card_map _ _).trans ((Multiset.card_map _ _).trans (Projector.Image.card_roots _))
    · obtain ⟨_, hy, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
      rw [norm_mul, spectrum.norm_eq_one_of_unitary (U j).2 (mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hz)), mul_one]
  · refine (h e).trans ((Finset.sum_congr rfl fun j _ => ?_).trans (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ e))) _ _).symm)
    rw [trace_eq_sum_roots_charpoly, Projector.Image.roots_pow, ← Multiset.sum_map_mul_left]
    show _ = (Multiset.map _ (Multiset.map _ _)).sum
    simp only [Multiset.map_map, Function.comp_def, mul_pow]

theorem moduli_one {m : ℕ} {g T : GL (Fin m) ℂ} {c : ℂ} (U : unitaryGroup (Fin m) ℂ) (h : (T⁻¹ * g * T).val = c • U.val) : g.val.charpoly.roots.map norm = .replicate m ‖c‖ := by
  refine (moduli (fun _ : Unit => U) (fun _ => c) fun e => ?_).trans (Fintype.sum_unique _)
  rw [Fintype.sum_unique, ← smul_eq_mul, ← trace_smul, ← smul_pow, ← h, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    show (T⁻¹ * g * T) ^ e = T⁻¹ * g ^ e * T from by simpa only [inv_inv] using conj_pow (a := T⁻¹) (b := g) (i := e), Units.val_mul, Units.val_mul, trace_units_conj']

variable {𝒲 : Candidate} {s m : ℕ}

theorem weights (W : 𝒲.IsWeil) {k : Fld} [NumberField k] {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)} (hf : ∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i))
    (R : WeilForm.L 𝒲 k f →* GL (Fin m) ℂ) (c : IsContinuous R) {Y} (h : ∀ Y', WeilForm.IsLift (fun b => (R b).val) Y' → Y' = Y) (b) :
    (R b).val.charpoly.roots.map norm = (Gb.ex Y).map fun y => Real.exp (WeilForm.logNorm b.right * y) := by
  have N := WeilForm.s_norm WeilForm.inputs
  obtain ⟨c, d, y, T, cT, -, e⟩ := (WeilForm.s_pieces WeilForm.inputs N 𝒲 W k s E _ m R c).1
  have lift (j) : ∃ X, WeilForm.IsLift (fun a => (T j a).val) X ∧ AutomorphicTensorProduct.Unit X ∧ AutomorphicTensorProduct.rank X = d j := by
    obtain ⟨-, Y, -, -, -, -, -, -, -, -, -, -, -, u, n, -, -, -, -, -, a⟩ := (WeilForm.result.2.2.1 𝒲 W k s E f hf).2.2.1 _ (T j) (cT j)
    exact ⟨Y, (a Y).2 rfl, u, n⟩
  choose X a u n using lift
  let l : WeilForm.L 𝒲 k f →* Multiplicative ℝ := .mk' (fun a => .ofAdd (WeilForm.logNorm a.right)) fun a b => (N 𝒲 W k).2.2.1 _ _
  rw [← h _ ((WeilForm.s_twist N 𝒲 W k s E f hf).2 m c d y _ _ X a e), map_sum, moduli (fun j => T j b) (fun j => exp (y j * WeilForm.logNorm b.right)) fun p => ?_]
  · refine (Finset.sum_congr rfl fun j _ => ?_).trans (map_sum (Multiset.mapAddMonoidHom _) _ _).symm
    rw [Gb.ex_twist (u j), n, ← ofReal_mul, norm_exp_ofReal, mul_comm]
    exact (Multiset.map_replicate (fun y => Real.exp (WeilForm.logNorm b.right * y)) _ _).symm
  · rw [← Units.val_pow_eq_pow_val, ← map_pow, e, show WeilForm.logNorm (b ^ p).right = p • WeilForm.logNorm b.right from map_pow l b p]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, ← Complex.exp_nat_mul, nsmul_eq_mul, ofReal_mul, ofReal_natCast, mul_left_comm]
    rfl

variable {F : Type} [Field F] [NumberField F] {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}

section
variable {J : Qb ≃+* AlgebraicClosure F}
omit [NumberField F] [∀ i, NumberField (E i)] in
def pair {G : Type} [Group G] (l : G →* LGroup ℂ F E n) (μ : G →* Weil 𝒲 J) (h : ∀ w, (l w).right = gal (μ w)) : G →* Form 𝒲 J E n := .mk' (fun w => ⟨(l w).left, μ w⟩) fun w w' =>
  SemidirectProduct.ext ((congrArg SemidirectProduct.left (map_mul l w w')).trans (congrArg (fun g => (l w).left * permute ℂ F E n g (l w').left) (h w))) (map_mul μ w w')

omit [NumberField F] in
theorem right_inf {ψ : ∀ i, AutomorphicRepresentation.Fam (E i) (n i)} {θ l} {μ : _ →* Weil 𝒲 J} (f : IsInf ψ θ l) (g : IsInfMap θ μ) (w) : (l w).right = gal (μ w) :=
  AlgEquiv.ext fun y => θ.injective (ArchimedeanWeilGroup.WeilToGaloisMap.coe_inj (w.1.mul_left_inj.1 ((f.galois w y).trans (g.galois w y).symm)))

omit [NumberField F] [∀ i, NumberField (E i)] in
theorem conj_const (P : ∀ i, GL (Fin (n i)) ℂ) {b b' : Form 𝒲 J E n} (h : ∀ i t, (b.left i t).val * (P i).val = (P i).val * (b'.left i t).val) (e : b.right = b'.right) :
    b * ⟨fun i _ => P i, 1⟩ = ⟨fun i _ => P i, 1⟩ * b' :=
  SemidirectProduct.ext (funext₂ fun i t => Units.ext (h i t)) ((mul_one _).trans (e.trans (one_mul _).symm))
end

theorem block {k : Fld} {K : Fin s → Fld} [∀ i, NumberField (K i)] {A : ∀ i, Isob (K i)} (S : BlockLifts.Splitting k A n) {ξ : ∀ i, Fin (n i) → ℝ} (hξ : ∀ i, Finset.univ.val.map (ξ i) = Gb.ex (A i)) :
    ∃ P : ∀ i, GL (Fin (n i)) ℂ, ∀ (z : ℂ) b, (∀ j t, (b.left j t).val = exp (z * S.x j) • 1) → ∀ i t, (diagonal fun p => exp (z * ξ i p)) * (P i).val = (P i).val * ((S.β b).left i t).val := by
  obtain ⟨e, he⟩ := S.isBlockEmbedding
  have same (i) : Finset.univ.val.map (ξ i) = Finset.univ.val.map fun b => S.x ((e i).symm b).1 := by
    rw [hξ, S.isSplitting.sum (fun _ => Gb.ex) (fun _ => map_zero _) fun _ => map_add _, Gb.map_eq, (e i).symm.sum_comp fun b => ({S.x b.1} : Multiset ℝ), Fintype.sum_sigma,
      Finset.sum_subtype (p := fun j => S.p j = i) _ (by simp)]
    exact Finset.sum_congr rfl fun j _ => by rw [Gb.ex_twist (S.isSplitting.1 j)]; simp [Multiset.nsmul_singleton]
  choose P hP using fun i => Gb.exists_perm (same i)
  refine ⟨P, fun z b v i t => ?_⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective t
  rw [(he _).2, hP i fun y => exp (z * y)]
  simp only [v, smul_one_eq_diagonal, blockDiagonal'_diagonal, reindex_apply, submatrix_diagonal_equiv]
  rfl

variable (C : Chart F E n) {A : ∀ i, Isob (C.K i)} (S : BlockLifts.Splitting C.k A n)

omit [∀ i, NumberField (E i)] in
theorem embed_left (b i t) : (embed 𝒲 C S b).left i (C.emb i t) = (S.β (WeilForm.complexWeilFormToGalois b)).left i t := C.Φ_left _ i t

omit [∀ i, NumberField (E i)] in
theorem conj_embed {ξ : ∀ i, Fin (n i) → ℝ} (hξ : ∀ i, Finset.univ.val.map (ξ i) = Gb.ex (A i))
    (g : Dual ℂ F E n) (w : WeilForm.Weil 𝒲 C.k) (hg : ∀ i t, (g i t).val = diagonal fun p => exp (WeilForm.logNorm w * ξ i p)) :
    ∃ c : Form 𝒲 C.J E n, (⟨g, eqv 𝒲 C.lies w⟩ : Form 𝒲 C.J E n) * c = c * embed 𝒲 C S (twist S.x (⟨1, w⟩ : WeilForm.L 𝒲 C.k S.f)) := by
  obtain ⟨P, hP⟩ := block S hξ
  refine ⟨_, conj_const P (fun i => (C.emb i).surjective.forall.2 fun t => ?_) rfl⟩
  rw [embed_left, ← hP (WeilForm.logNorm w) _ (WeilForm.twist_val S.x (⟨1, w⟩ : WeilForm.L 𝒲 C.k S.f)), ← hg i (C.emb i t)]

end SectionsAndComplements.Close.Gr.Fn
