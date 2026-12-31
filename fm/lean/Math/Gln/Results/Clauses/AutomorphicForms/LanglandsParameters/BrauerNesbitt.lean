import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Statement
import Gln.Results.Clauses.AutomorphicForms.Transfer.GlobalParameter
import Gln.Results.Clauses.LFunctions.LanglandsLifts.ShapiroLemma

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Classical Kronecker ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open Transfer (Grp)

section
variable {G G' ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  {ρ : G → Matrix ι ι ℂ} {τ : G → Matrix κ κ ℂ} {σ : G → Matrix μ μ ℂ}

theorem Iso.eq (h : Iso ρ τ) : ∃ (X : Matrix ι κ ℂ) (Y : Matrix κ ι ℂ), Y * X = 1 ∧ ∀ g, ρ g = X * τ g * Y :=
  let ⟨X, Y, a, b, c⟩ := h
  ⟨X, Y, b, fun g => by rw [← c, Matrix.mul_assoc, a, Matrix.mul_one]⟩
theorem Iso.character (h : Iso ρ τ) (g) : (ρ g).trace = (τ g).trace := by
  obtain ⟨X, Y, b, c⟩ := h.eq
  rw [c, trace_mul_cycle, b, Matrix.one_mul]
theorem Iso.character₂ (h : Iso ρ τ) (g g') : (ρ g * ρ g').trace = (τ g * τ g').trace := by
  obtain ⟨X, Y, b, c⟩ := h.eq
  have : ρ g * ρ g' = X * (τ g * τ g') * Y := by
    rw [c g, c g']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Y, b, Matrix.one_mul]
  rw [this, trace_mul_cycle, b, Matrix.one_mul]
theorem Iso.trans (h : Iso ρ τ) (h' : Iso τ σ) : Iso ρ σ :=
  let ⟨X, Y, a, b, c⟩ := h
  let ⟨X', Y', a', b', c'⟩ := h'
  ⟨X * X', Y' * Y, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc X', a', Matrix.one_mul, a], by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, b, Matrix.one_mul, b'],
    fun g => by rw [← Matrix.mul_assoc, c, Matrix.mul_assoc, c', Matrix.mul_assoc]⟩
theorem Iso.comp (h : Iso ρ τ) (f : G' → G) : Iso (fun g => ρ (f g)) fun g => τ (f g) :=
  let ⟨X, Y, a, b, c⟩ := h
  ⟨X, Y, a, b, fun g => c (f g)⟩

variable [Group G] {S : Subgroup G}
structure IsUnitaryRepOnSubgroup (S : Subgroup G) (ρ : G → Matrix ι ι ℂ) : Prop where
  mul : ∀ g ∈ S, ∀ h ∈ S, ρ (g * h) = ρ g * ρ h
  unitary : ∀ g ∈ S, (ρ g)ᴴ * ρ g = 1
  off : ∀ g ∉ S, ρ g = 0

theorem IsUnitaryRepOnSubgroup.one (h : IsUnitaryRepOnSubgroup S ρ) : ρ 1 = 1 := by
  have e := h.mul 1 S.one_mem 1 S.one_mem
  have u := h.unitary 1 S.one_mem
  rw [mul_one] at e
  calc ρ 1 = (ρ 1)ᴴ * (ρ 1 * ρ 1) := by rw [← Matrix.mul_assoc, u, Matrix.one_mul]
    _ = 1 := by rw [← e, u]
theorem IsUnitaryRepOnSubgroup.inv (h : IsUnitaryRepOnSubgroup S ρ) (g) : ρ g⁻¹ = (ρ g)ᴴ := by
  by_cases m : g ∈ S
  · rw [← Matrix.one_mul (ρ g⁻¹), ← h.unitary g m, Matrix.mul_assoc, ← h.mul g m _ (S.inv_mem m), mul_inv_cancel, h.one, Matrix.mul_one]
  · rw [h.off g m, h.off _ (mt S.inv_mem_iff.1 m), conjTranspose_zero]

theorem IsUnitaryRepOnSubgroup.hom (h : IsUnitaryRepOnSubgroup S ρ) {n : ℕ} (e : ι ≃ Fin n) : ∃ r : S →* WeilDeligneTheory.Mat n ℂ, Lift.UnitaryBrauerNesbitt.IsUnitaryMatrixRep r ∧ (∀ g, WeilDeligneTheory.trc r g = (ρ g).trace) ∧ ∀ g : S, ρ g = (r g).submatrix e e :=
  ⟨⟨⟨fun g => (ρ g).submatrix e.symm e.symm, by simp [h.one]⟩, fun a b => by simp [h.mul a a.2 b b.2]⟩, fun g => by simp [h.inv],
    fun g => e.symm.sum_comp fun i => ρ g i i, fun g => by simp⟩

theorem iso_iff (h : IsUnitaryRepOnSubgroup S ρ) (h' : IsUnitaryRepOnSubgroup S τ) : Iso ρ τ ↔ ∀ g ∈ S, (ρ g).trace = (τ g).trace := by
  refine ⟨fun i g _ => i.character g, fun t => ?_⟩
  have c : Fintype.card κ = Fintype.card ι := by
    have := t 1 S.one_mem
    rw [h.one, h'.one, trace_one, trace_one] at this
    exact_mod_cast this.symm
  let e := Fintype.equivFin ι
  let e' := Fintype.equivFinOfCardEq c
  obtain ⟨r, u, a, b⟩ := h.hom e
  obtain ⟨r', u', a', b'⟩ := h'.hom e'
  obtain ⟨A, x, i⟩ := Lift.UnitaryBrauerNesbitt.main _ r r' u u' (funext fun g => by rw [a, a', t g g.2])
  refine ⟨A.submatrix e e', Aᴴ.submatrix e' e, by rw [submatrix_mul_equiv, x, submatrix_one_equiv],
    by rw [submatrix_mul_equiv, mul_eq_one_comm.1 x, submatrix_one_equiv], fun g => ?_⟩
  by_cases m : g ∈ S
  · rw [b ⟨g, m⟩, b' ⟨g, m⟩, submatrix_mul_equiv, submatrix_mul_equiv, i]
  · rw [h.off g m, h'.off g m, Matrix.zero_mul, Matrix.mul_zero]

theorem IsUnitaryRepOnSubgroup.comp [Group G'] (h : IsUnitaryRepOnSubgroup S ρ) (f : G' →* G) : IsUnitaryRepOnSubgroup (S.comap f) fun g => ρ (f g) :=
  ⟨fun g a g' b => by rw [map_mul, h.mul _ a _ b], fun g a => h.unitary _ a, fun g a => h.off _ a⟩
theorem IsUnitaryRepOnSubgroup.top [Group G'] (h : IsUnitaryRepOnSubgroup S ρ) {f : G' → G} (m : ∀ g, f g ∈ S) (e : ∀ g g', f (g * g') = f g * f g') : IsUnitaryRepOnSubgroup ⊤ fun g => ρ (f g) :=
  ⟨fun g _ g' _ => by rw [e, h.mul _ (m _) _ (m _)], fun g _ => h.unitary _ (m _), fun _ a => (a trivial).elim⟩
theorem IsUnitaryRepOnSubgroup.sum (h : IsUnitaryRepOnSubgroup S ρ) (h' : IsUnitaryRepOnSubgroup S τ) : IsUnitaryRepOnSubgroup S fun g => fromBlocks (ρ g) 0 0 (τ g) :=
  ⟨fun g a g' b => by simp [fromBlocks_multiply, h.mul g a g' b, h'.mul g a g' b],
    fun g a => by simp [fromBlocks_conjTranspose, fromBlocks_multiply, h.unitary g a, h'.unitary g a], fun g a => by simp [h.off g a, h'.off g a]⟩
theorem IsUnitaryRepOnSubgroup.tensor (h : IsUnitaryRepOnSubgroup S ρ) (h' : IsUnitaryRepOnSubgroup S τ) : IsUnitaryRepOnSubgroup S fun g => ρ g ⊗ₖ τ g :=
  ⟨fun g a g' b => by rw [h.mul g a g' b, h'.mul g a g' b, mul_kronecker_mul],
    fun g a => by rw [conjTranspose_kronecker, ← mul_kronecker_mul, h.unitary g a, h'.unitary g a, one_kronecker_one], fun g a => by simp [h.off g a]⟩
theorem IsUnitaryRepOnSubgroup.dual (h : IsUnitaryRepOnSubgroup S ρ) : IsUnitaryRepOnSubgroup S fun g => (ρ g⁻¹)ᵀ :=
  ⟨fun g a g' b => by rw [_root_.mul_inv_rev, h.mul _ (S.inv_mem b) _ (S.inv_mem a), transpose_mul], fun g a => by
    show (ρ g⁻¹)ᴴᵀ * _ = 1
    rw [← transpose_mul, mul_eq_one_comm.1 (h.unitary _ (S.inv_mem a)), transpose_one], fun g a => by rw [h.off _ (mt S.inv_mem_iff.1 a), transpose_zero]⟩
theorem IsUnitaryRepOnSubgroup.blocks {r : ℕ} {d : Fin r → Type} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {F : ∀ i, G → Matrix (d i) (d i) ℂ} (h : ∀ i, IsUnitaryRepOnSubgroup S (F i)) :
    IsUnitaryRepOnSubgroup S fun g => blockDiagonal' fun i => F i g :=
  ⟨fun g a g' b => by rw [← blockDiagonal'_mul]; exact congrArg _ (funext fun i => (h i).mul g a g' b),
    fun g a => by rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]; exact congrArg _ (funext fun i => (h i).unitary g a),
    fun g a => by rw [← blockDiagonal'_zero]; exact congrArg _ (funext fun i => (h i).off g a)⟩
end

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
structure OnReal (F : Option ℂˣ → Matrix ι ι ℂ) : Prop where
  unitary : ∀ g, (F g)ᴴ * F g = 1
  mul : ∀ u v, F (some (u * v)) = F (some u) * F (some v)
  sq : F none * F none = F (some (-1))
  swap : ∀ u u' : ℂˣ, (u' : ℂ) = conj (u : ℂ) → F none * F (some u) = F (some u') * F none

theorem iso_real {F : Option ℂˣ → Matrix ι ι ℂ} {F' : Option ℂˣ → Matrix κ κ ℂ} (h : OnReal F) (h' : OnReal F') (a : ∀ u, (F (some u)).trace = (F' (some u)).trace)
    (b : ∀ u, (F none * F (some u)).trace = (F' none * F' (some u)).trace) : Iso F F' := by
  let f : Option ℂˣ → unitaryGroup ι ℂ × unitaryGroup κ ℂ := fun g => (⟨F g, mem_unitaryGroup_iff'.2 (h.unitary g)⟩, ⟨F' g, mem_unitaryGroup_iff'.2 (h'.unitary g)⟩)
  let l : ℂˣ →* unitaryGroup ι ℂ × unitaryGroup κ ℂ := MonoidHom.mk' (fun u => f (some u)) fun u v => Prod.ext (Subtype.ext (h.mul u v)) (Subtype.ext (h'.mul u v))
  obtain ⟨S, hS⟩ := Lift.weilImage l (f none) (Prod.ext (Subtype.ext h.sq) (Subtype.ext h'.sq)) fun u u' e => Prod.ext (Subtype.ext (h.swap u u' e)) (Subtype.ext (h'.swap u u' e))
  have i : Iso (fun p : S => p.1.1.val) fun p : S => p.1.2.val :=
    (iso_iff (S := ⊤) ⟨fun _ _ _ _ => rfl, fun p _ => p.1.1.2.1, fun _ a => (a trivial).elim⟩ ⟨fun _ _ _ _ => rfl, fun p _ => p.1.2.2.1, fun _ a => (a trivial).elim⟩).2 (by
      rintro ⟨p, hp⟩ -
      obtain ⟨u, rfl | rfl⟩ := (hS p).1 hp
      · exact a u
      · exact b u)
  exact i.comp fun g => ⟨f g, (hS _).2 (g.rec ⟨1, .inr (by rw [map_one, mul_one])⟩ fun u => ⟨u, .inl rfl⟩)⟩
end

section
variable {D : Datum} {k : Fld} [NumberField k] {n : ℕ} (ρ : Rep D k n)
theorem mat_coe (z : Grp D k) : mat ρ z = (ρ z).val := dif_pos z.2
theorem on_mat : IsUnitaryRepOnSubgroup ((Gal k).comap D.gal) (mat ρ) :=
  ⟨fun g a h b => (mat_coe ρ (⟨g, a⟩ * ⟨h, b⟩)).trans (by rw [map_mul, mat_coe ρ ⟨g, a⟩, mat_coe ρ ⟨h, b⟩]; rfl),
    fun g a => by rw [mat_coe ρ ⟨g, a⟩]; exact (ρ _).2.1, fun g a => dif_neg a⟩
variable (B : Base D)
include B
theorem isRep_mat : D.IsRep (inc k) (mat ρ) := Transfer.Global.isRep B (r := ρ.toMonoidHom) ρ.continuous (mat_coe ρ)
omit ρ in
theorem exists_rep {R : D.Z → LocalLanglandsTheory.Mat n} (h : D.IsRep (inc k) R) : ∃ ρ : Rep D k n, ∀ z, D.H (inc k) z → mat ρ z = R z :=
  let ⟨r, c, e⟩ := Transfer.Global.exists_hom B h
  ⟨⟨r, c⟩, fun z m => (mat_coe _ ⟨z, (Transfer.Global.mem B z).1 m⟩).trans (e ⟨z, _⟩).symm⟩
theorem eq_iff {A Y : AutomorphicTensorProduct.Isob k} {m : ℕ} {R : D.Z → LocalLanglandsTheory.Mat m} {κ : Type} [Fintype κ] [DecidableEq κ] {F : D.Z → Matrix κ κ ℂ} (a : IsAttachedParameter A D (mat ρ)) (y : IsAttachedParameter Y D R)
    (o : IsUnitaryRepOnSubgroup ((Gal k).comap D.gal) F) (t : ∀ z, D.H (inc k) z → (R z).trace = (F z).trace) : A = Y ↔ Iso (mat ρ) F :=
  ((B.lawsA k).inj _ _ _ _ _ _ a y).trans (.trans (forall_congr' fun z => by
    rw [← Transfer.Global.mem B]
    exact imp_congr_right fun m => by rw [t z m]) (iso_iff (on_mat ρ) o).symm)
end

def Key (D : Datum) : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (A : AutomorphicTensorProduct.Isob k) (ρ : Rep D k n), IsParameter A ρ ↔ IsAttachedParameter A D (mat ρ)
def St_archimedean : Prop := ∀ D, Base D → ∀ (k : Fld) [NumberField k] (n : ℕ) (A : AutomorphicTensorProduct.Isob k) (ρ : Rep D k n), Compatible A D (mat ρ) → ∀ x,
  (∃ (r : ℕ) (a : Fin r → ℤ × ℂ), BaseChangeAndInduction.pE A (D.emb (inc k) x) = Finset.univ.val.map a ∧
    Iso (fun u => mat ρ (x⁻¹ * D.ι u * x)) fun u : ℂˣ => diagonal fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2 u) ∧
  ∀ w : AutomorphicRepresentationsGL.RP k, D.emb (inc k) x = w.1.embedding → ∃ (r s : ℕ) (a : Fin r → Bool × ℝ) (b : Fin s → ℕ+ × ℝ),
    realParameter A w = Finset.univ.val.map (fun i => (.inl (a i), (0 : ℝ))) + Finset.univ.val.map (fun i => (.inr (b i), (0 : ℝ))) ∧
    Iso (fun g : Option ℂˣ => mat ρ (x⁻¹ * g.elim D.j D.ι * x)) fun g => fromBlocks (diagonal fun i => realWeilUnitaryCharacter (a i) g) 0 0 (blockDiagonal fun i => realInducedRep (b i) g)
def St_twoGroups : Prop := ∀ D D', Base D → Base D' → Compatibility D → Compatibility D' → Key D → Key D' → ∀ (k : Fld) [NumberField k], LocalMaps D k ∧ TwoGroups D k D'
def St_characters : Prop := ∀ D, Base D → Compatibility D → Key D → ∀ (k : Fld) [NumberField k], Characters D k
def St_galois : Prop := ∀ D, Base D → Compatibility D → Key D → ∀ (k : Fld) [NumberField k], Galois D k ∧ Conjugates D k
def St_extensions : Prop := ∀ D, Base D → Compatibility D → Key D → Transfer.TransferOnLanglandsGroup D → ∀ (k : Fld) [NumberField k], Extensions D k

end MainClauses.ArithmeticGeometry.Param
