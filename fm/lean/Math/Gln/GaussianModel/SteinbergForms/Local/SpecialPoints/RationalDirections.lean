import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.Defs
import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.Main
import Gln.GaussianModel.SteinbergForms.Legs.Points.Ideles
import Gln.GaussianModel.SteinbergForms.Local.RationalLines.RationalPeriodPoints
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximations
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.MaximalSubfields

noncomputable section

namespace SteinbergForms.CM
open NumberField Matrix
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Ideles (Place pnorm norm_int_lt_iff)

variable [Datum] {K : Type} [Field K] [NumberField K] [Algebra F K] (f : K →ₐ[F] D) {p : ℕ} [Fact p.Prime] (P : SplitPrime D p)

theorem exists_diagonal_at {e : Fin n → K →+* ℚ_[p]} (i : Function.Injective e) (h : ∀ j, (e j).comp (algebraMap F K) = P.emb) :
    ∃ B : GL (Fin n) ℚ_[p], ∀ x, P.mat (f x) = B⁻¹.1 * diagonal (e · x) * B.1 := by
  obtain ⟨b⟩ : Nonempty (PowerBasis F K) := ⟨Field.powerBasisOfFiniteOfSeparable F K⟩
  have c := charpoly_eq_map_reducedCharpoly_base P.mat P.emb P.mat_algebraMap (f b.gen)
  have u (p) := Polynomial.map_aeval_eq_aeval_map (φ := P.emb) (ψ := P.mat.comp f.toRingHom) (by ext1; simp [P.mat_algebraMap]) p b.gen
  have v (j p) := Polynomial.map_aeval_eq_aeval_map (φ := P.emb) (ψ := e j) (h j).symm p b.gen
  have z : (baseReducedCharpoly (f b.gen)).aeval b.gen = 0 := (P.mat.comp f.toRingHom).injective (by rw [u, ← c, map_zero]; exact aeval_self_charpoly _)
  have (j : Fin n) : ∃ r ≠ 0, r ᵥ* P.mat (f b.gen) = e j b.gen • r := by
    obtain ⟨r, o, q⟩ := exists_vecMul_eq_zero_iff.2 <| (eval_charpoly (P.mat (f b.gen)) (e j b.gen)).symm.trans <| by
      rw [c, ← Polynomial.coe_aeval_eq_eval, ← v, z, map_zero]
    rw [vecMul_sub, sub_eq_zero] at q
    exact ⟨r, o, q.symm.trans (by ext; simp [mul_comm])⟩
  choose r o q using this
  have all (j x) : r j ᵥ* P.mat (f x) = e j x • r j := by
    induction (b.adjoin_gen_eq_top.ge trivial : x ∈ _) using Algebra.adjoin_induction with
    | mem _ m => exact m ▸ q j
    | algebraMap a => rw [f.commutes, P.mat_algebraMap, ← h j, Algebra.algebraMap_eq_smul_one, vecMul_smul, vecMul_one]; rfl
    | add _ _ _ _ a b => simp [vecMul_add, add_smul, a, b]
    | mul _ _ _ _ a b => simp [← vecMul_vecMul, smul_vecMul, mul_smul, a, b]
  obtain ⟨B, rfl⟩ : ∃ B : GL (Fin n) ℚ_[p], B.1 = r := (linearIndependent_rows_iff_isUnit (A := of r)).1 <|
    Module.End.eigenvectors_linearIndependent' (vecMulLinear (P.mat (f b.gen))) (e · b.gen) (fun j k s => i <| RingHom.ext fun x => by
      obtain ⟨p, rfl⟩ := b.exists_eq_aeval' x
      simp only [v, show e j b.gen = e k b.gen from s]) r fun j => ⟨Module.End.mem_eigenspace_iff.2 (q j), o j⟩
  exact ⟨B, fun x => by rw [mul_assoc, B.eq_inv_mul_iff_mul_eq]; ext j k; rw [diagonal_mul]; exact congrFun (all j x) k⟩

theorem adele_injective : Function.Injective (adele f.toRingHom) := fun y z e => by
  obtain ⟨g, l⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 f.injective)
  replace l (a) : g (f a) = a := congr($l a)
  let b := Module.finBasis F K
  refine (SteinbergRankThree.adeleCoords b).injective (funext fun i => ?_)
  let φ := (Alg.basis D FullAdeleRing).constr FullAdeleRing fun k => algebraMap F FullAdeleRing (b.repr (g (basisD D k)) i)
  have k (d) : φ (Alg.of FullAdeleRing d) = algebraMap F FullAdeleRing (b.repr (g d) i) := by
    conv_rhs => rw [← (basisD D).sum_repr d]
    simp only [φ, Module.Basis.constr_apply_fintype, map_sum, Finsupp.finsetSum_apply]; simp
  simpa [-AlgHom.toRingHom_eq_coe, adele_eq_sum f b, k, l, Finsupp.single_apply] using congr(Away.adele (φ $e))

theorem pnorm_place : pnorm P.place = p := by
  obtain ⟨w, h, e, k, l⟩ := SteinbergRankThree.exists_padicCompletion P.emb
  convert h; ext a
  rw [← norm_int_lt_iff, ← norm_int_lt_iff, ← P.norm_emb, ← l, k]

def Special.Splits (x : Special) : Prop := ∃ e : Fin n → x.K →+* ℚ_[p], Function.Injective e ∧ ∀ j, (e j).comp (algebraMap F x.K) = P.emb

theorem exists_splits : ∃ N, ∀ T : Finset (Place F), (∀ v ∈ T, (pnorm v).Prime ∧ N < pnorm v) →
    ∃ x : Special, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place ∈ T → x.Splits P := exists_subfield.imp fun N h T l => by
  obtain ⟨I, h⟩ := h T l
  obtain ⟨f⟩ := I.nonempty_algHom D
  have := I.generates.isGalois
  let := baseFieldEmbedding₂.toAlgebra
  let i : I.M →ₐ[F] Qbar := IsAlgClosed.lift
  obtain ⟨B, b⟩ := Special.exists_frame I.generates.1 f i.comp_algebraMap
  refine ⟨⟨I.M, I.generates.1, f, i, B, (b · |>.1), (b · |>.2)⟩, fun p _ P m => ?_⟩
  obtain ⟨e, k⟩ := (pnorm_place P ▸ h _ m).exists_extension P.emb
  let g := (Finite.equivFinOfCardEq ((IsGalois.card_aut_eq_finrank F I.M).trans I.generates.1)).symm
  exact ⟨fun j => e.comp (g j : I.M →+* I.M), fun _ _ h => g.injective (AlgEquiv.ext fun a => e.injective congr($h a)),
    fun j => RingHom.ext fun a => (congrArg e ((g j).commutes a)).trans congr($k a)⟩

end SteinbergForms.CM

namespace SteinbergForms.Local.Choice
open Matrix
open GaussianFoundations.Motives (Qbar)
open SteinbergRankThree.Half (Cl)

variable [Datum] [SteinbergRankThree.Datum] {c : Choice} {v : Fin n → Qbar} {α : Fin n → ℚ_[ℓ]} {V : GL (Fin n) Qbar}

theorem Conj.directs {Z} (h : c.Conj Z) {t : Cl} (z : t ≠ 0) (e : t • ((c.num ∘ v) ᵥ* Z.1) = algebraMap _ _ ∘ α) : c.IsAlgebraicDirection v α :=
  ⟨Units.mk0 t z • Z, fun d => by simp [h d], by simpa [vecMul_smul]⟩

theorem IsAlgebraicDirection.smul (d : c.IsAlgebraicDirection v α) {t : ℚ_[ℓ]} (z : t ≠ 0) : c.IsAlgebraicDirection v (t • α) :=
  let ⟨_, h, e⟩ := d; h.directs ((map_ne_zero (algebraMap _ _)).2 z) (by rw [e]; ext; simp)

theorem IsAlgebraicDirection.mul (d : c.IsAlgebraicDirection v α) (δ : D) : c.IsAlgebraicDirection (v ᵥ* CM.algebraicMatrixRep δ) (α ᵥ* c.𝔭.mat δ) := d.imp fun Z ⟨h, e⟩ => ⟨h, by
  rw [show c.num ∘ _ = _ from funext (c.num.map_vecMul _ v), vecMul_vecMul, h, ← vecMul_vecMul, e]; exact funext fun _ => (RingHom.map_vecMul ..).symm⟩

variable (c V) in
theorem row_ne (Z : GL (Fin n) Cl) : (c.num ∘ V.1 0) ᵥ* Z.1 ≠ 0 := fun e => (GeneralLinearGroup.map c.num V * Z).det_ne_zero (det_eq_zero_of_row_eq_zero 0 (congrFun e))

theorem IsAlgebraicDirection.ne (d : c.IsAlgebraicDirection (V.1 0) α) : α ≠ 0 := fun z => let ⟨Z, _, e⟩ := d; c.row_ne V Z (by rw [e, z]; ext; simp)

variable (c) in
def HasDirection : Prop := ∃ (V : GL (Fin n) Qbar) (α : _), c.IsAlgebraicDirection (V.1 0) α

theorem HasDirection.dense (h : c.HasDirection) : Dense {α | α ≠ 0 → ∃ V : GL (Fin n) Qbar, c.IsAlgebraicDirection (V.1 0) α} := by
  obtain ⟨V, α, d⟩ := h
  obtain ⟨i, z : α i ≠ 0⟩ := Function.ne_iff.1 d.ne
  have : Function.Surjective fun x : SteinbergForms.Mat ℚ_[ℓ] => α ᵥ* x := fun β => ⟨vecMulVec (Pi.single i (α i)⁻¹) β, by simp [vecMul_vecMulVec, z]⟩
  exact (this.denseRange.comp c.𝔭.denseRange_mat (by fun_prop)).mono <| Set.range_subset_iff.2 fun δ z =>
    ⟨V * CM.glQ (.mk0 δ fun e => z (by simp [e])), d.mul δ⟩

variable (c) in
structure Fixes (x : CM.Special) (o : Fin n) (B : GL (Fin n) ℚ_[ℓ]) : Prop where
  directs : c.IsAlgebraicDirection (x.frame.1 0) (B.1 · o)
  idele {b : GL (Fin n) ℚ_[ℓ]} : b.1.IsDiag → ∃ π, x.idele π = c.adele (B * b * B⁻¹)

theorem exists_fixes {x : CM.Special} (h : x.Splits c.𝔭) : ∃ o B, c.Fixes x o B := by
  obtain ⟨e, i, h⟩ := h
  obtain ⟨⟨P, d⟩, Z, conj⟩ := And.intro (CM.exists_diagonal_at x.incl c.𝔭 i h) c.exists_conj
  let Q := GeneralLinearGroup.map (algebraMap ℚ_[ℓ] Cl) P
  obtain ⟨w, hw⟩ : ∃ w, (c.num ∘ x.frame.1 0) ᵥ* (Z * Q⁻¹).1 = w := ⟨_, rfl⟩
  have eigen {j} (z : w j ≠ 0) (a) : algebraMap _ Cl (e j a) = c.num (x.emb a) := by
    have k : (Z * Q⁻¹).1 * (diagonal (e · a)).map (algebraMap _ Cl) = (CM.algebraicMatrixRep (x.incl a)).map c.num * (Z * Q⁻¹).1 := by
      rw [Units.val_mul, ← mul_assoc _ Z.1, conj, d, Matrix.map_mul, Matrix.map_mul, Units.eq_mul_inv_iff_mul_eq]; simp only [mul_assoc]; rfl
    have : (c.num ∘ x.frame.1 0) ᵥ* (CM.algebraicMatrixRep (x.incl a)).map c.num = c.num (x.emb a) • (c.num ∘ x.frame.1 0) :=
      funext fun _ => by rw [← RingHom.map_vecMul, x.eigen]; simp
    have k := congr(((c.num ∘ x.frame.1 0) ᵥ* $k) j)
    rw [← vecMul_vecMul, ← vecMul_vecMul, this, smul_vecMul, hw] at k
    exact mul_left_cancel₀ z (by simpa [vecMul_diagonal, mul_comm] using k)
  obtain ⟨o, z : w o ≠ 0⟩ := Function.ne_iff.1 (hw ▸ c.row_ne x.frame _)
  have onto (t) : ∃ z, CM.adele x.incl.toRingHom z = c.𝔭.full.single (P⁻¹.1 * diagonal t * P.1) := by
    have smul (r z) : CM.adele x.incl.toRingHom (SteinbergRankThree.adeleMap₃ (algebraMap F x.K) (Away.adele r) * z) = algebraMap FullAdeleRing _ r * CM.adele x.incl.toRingHom z := by
      rw [map_mul, CM.adele_map_algebraMap]; simp
    have := (span_flip_eq_top_iff_linearIndependent (f := fun j a => e j a)).2
      ((linearIndependent_monoidHom x.K ℚ_[ℓ]).comp _ (RingHom.coe_monoidHom_injective.comp i))
    induction (this.ge trivial : t ∈ _) using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨a, rfl⟩ := m
      exact ⟨_, (smul c.𝔭.full.idem (algebraMap _ _ a)).trans (by rw [CM.adele_algebraMap, ← Algebra.smul_def, ← Split.single_mat, SplitPrime.split_of]; exact congrArg _ (d a))⟩
    | zero => exact ⟨0, by simp [Pi.zero_def]⟩
    | add s t _ _ a b => exact ⟨a.choose + b.choose, by rw [map_add, a.choose_spec, b.choose_spec, ← map_add, ← add_mul, ← mul_add, diagonal_add]; rfl⟩
    | smul r t _ a => exact ⟨_, (smul (trd (c.𝔭.full.single (single 0 0 r))) a.choose).trans (by
        rw [a.choose_spec, Split.mul_single, Split.mat_algebraMap, ← Split.trace_mat, Split.mat_single, ← Algebra.smul_def, diagonal_smul]; simp)⟩
  refine ⟨o, contra P⁻¹, conj.directs (inv_ne_zero z) ?_, fun {b} diag => ?_⟩
  · have : w = Pi.single o (w o) := funext fun j => by
      obtain rfl | ne := eq_or_ne j o; · simp
      simpa [ne] using by_contra fun y => ne (i (RingHom.ext fun a => (algebraMap _ Cl).injective ((eigen y a).trans (eigen z a).symm)))
    rw [← inv_mul_cancel_right Z Q, Units.val_mul, ← vecMul_vecMul, hw, inv_smul_eq_iff₀ z]; nth_rw 1 [this]; exact single_vecMul ..
  have lift {b : GL (Fin n) ℚ_[ℓ]} (diag : b⁻¹.1.IsDiag) : ∃ z, CM.adele x.incl.toRingHom z = (c.adele (contra P⁻¹ * b * (contra P⁻¹)⁻¹)).1 := by
    obtain ⟨z, h⟩ := onto ((contra b).1 - 1).diag
    refine ⟨1 + z, ?_⟩
    rw [map_add, h, (IsDiag.sub (A := (contra b).1) diag.transpose isDiag_one).diagonal_diag]
    rw [adele, MonoidHom.comp_apply, Split.val_gl, map_one]; congr 2; simp [-coe_units_inv, mul_sub, sub_mul]
  obtain ⟨⟨y, p⟩, z, q⟩ := And.intro (@lift b (by rw [coe_units_inv, ← diag.diagonal_diag, inv_diagonal]; exact isDiag_diagonal _)) (@lift b⁻¹ diag)
  exact ⟨.mkOfMulEqOne y z (CM.adele_injective x.incl (by rw [map_mul, p, q, ← Units.val_mul, ← map_mul, conj_mul]; simp)), Units.ext p⟩

theorem exists_fixes_sl {x : CM.Special} (h : x.Splits c.𝔭) (o) : ∃ s : SpecialLinearGroup (Fin n) ℚ_[ℓ], c.Fixes x o s.toGL := by
  have mul {i B m} (f : c.Fixes x i B) (d : c.IsAlgebraicDirection (x.frame.1 0) ((B * m).1 · o)) (k : ∀ b : GL (Fin n) ℚ_[ℓ], b.1.IsDiag → (m * b * m⁻¹).1.IsDiag) : c.Fixes x o (B * m) :=
    ⟨d, fun h => (f.idele (k _ h)).imp fun _ e => e.trans (congrArg _ (by group))⟩
  obtain ⟨i, B, f⟩ := exists_fixes h
  obtain ⟨B, f⟩ : ∃ B, c.Fixes x o B := ⟨_, mul (m := GeneralLinearGroup.swap _ i o) f (by simpa using f.directs) fun b h => by
    change (swap _ i o * b.1 * swap _ i o).IsDiag
    simpa [swap, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] using h.submatrix (Equiv.swap i o).injective⟩
  have z := inv_ne_zero B.det_ne_zero
  refine ⟨⟨(B * stretch o B.1.det⁻¹).1, by simp [det_stretch o z, B.det_ne_zero]⟩, ?_⟩
  convert mul (m := stretch o B.1.det⁻¹) f (by convert f.directs.smul z; simp [val_stretch o z, mul_comm]) fun b h => ?_
  · exact Units.ext rfl
  rwa [Commute.mul_inv_cancel (Units.ext (by rw [Units.val_mul, Units.val_mul, val_stretch o z, ← h.diagonal_diag]; exact commute_diagonal ..))]

theorem hasDirection_of_splits {x : CM.Special} (h : x.Splits c.𝔭) : c.HasDirection := let ⟨_, _, f⟩ := exists_fixes h; ⟨_, _, f.directs⟩

omit [SteinbergRankThree.Datum] in
theorem eventually_hasDirection : ∃ N, ∀ [SteinbergRankThree.Datum], N < ℓ → ∀ c : Choice, c.HasDirection := CM.exists_splits.imp fun N h _ l c =>
  let ⟨_, h⟩ := h {c.𝔭.place} (by simpa [CM.pnorm_place] using ⟨Fact.out, l⟩); hasDirection_of_splits (h _ _ (by simp))

end SteinbergForms.Local.Choice
