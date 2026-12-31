import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.ConjugatePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.ExistenceOfForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.UnitaryQuotient
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.NonScalarImage
section

open scoped Matrix
open PadicHodge Polynomial

namespace SemistableCompatibility.SemistableEigenlines
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eig_pow {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {α c : K} (m : ℕ)
    (hα : A.charpoly.IsRoot α) (h : A ^ m = c • (1 : Matrix (Fin n) (Fin n) K)) : α ^ m = c := by
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Matrix.scalar (Fin n) α - A)).2
    (by rw [← Matrix.eval_charpoly]; exact hα)
  have e : A *ᵥ v = α • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have e2 : ∀ k : ℕ, A ^ k *ᵥ v = α ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have e3 := e2 m
  rw [h, Matrix.smul_mulVec, Matrix.one_mulVec] at e3
  have : (α ^ m - c) • v = 0 := by rw [sub_smul, e3, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv0)

theorem bsum_self_eq_smul_one {K : Type} [CommRing K] (A : Matrix (Fin 1) (Fin 1) K) :
    (reindexedBlockSum A A : Matrix (Fin (1 + 1)) (Fin (1 + 1)) K) = A 0 0 • (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reindexedBlockSum] <;> rfl

theorem isSum_diagonalRep (H : Set (Γ p)) (χ : Fin 2 → Γ p → (Qp p)ˣ) :
    IsSum H (dgL fun _ : Fin 1 => χ 0) (dgL fun _ : Fin 1 => χ 1) (dgL χ : LRep p (1 + 1)) := fun g _ => by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reindexedBlockSum, dgL] <;> rfl

theorem r_same {n : ℕ} {G : Subgroup (Γ p)} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    (hm : ∀ g ∈ G, ∀ h ∈ G, InWeilGroup g → InWeilGroup h → r (g * h) = r g * r h) (hI : ∀ g ∈ G, Deg g 0 0 → r g = 1)
    {c g : Γ p} (hc : c ∈ G) (hg : g ∈ G) {F : ℕ} (dc : Deg c 0 F) (dg : Deg g 0 F) : r c = r g := by
  have d3 : Deg (c * g⁻¹) 0 0 :=
    PhiModuleTheory.G.DegreeDeterminantNorm.deg_cancel F (by simpa using SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul dc (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv dg))
  have hh : c * g⁻¹ ∈ G := G.mul_mem hc (G.inv_mem hg)
  calc r c = r (c * g⁻¹ * g) := by rw [inv_mul_cancel_right]
    _ = r (c * g⁻¹) * r g := hm _ hh _ hg ⟨_, _, d3⟩ ⟨_, _, dg⟩
    _ = r g := by rw [hI _ hh d3, Matrix.one_mul]

theorem one_cancel {K : Type} [Field K] {A B : Matrix (Fin 1) (Fin 1) K} (y : GL (Fin 1) K)
    (h : A * y.val = y.val * B) : A = B := by
  have hy : y.val 0 0 ≠ 0 := by
    have := Matrix.isUnits_det_units y
    rw [Matrix.det_fin_one] at this
    exact this.ne_zero
  have e := congrFun (congrFun h 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one] at e
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  exact mul_right_cancel₀ hy (e.trans (mul_comm _ _))

theorem norm_ne_pow {A : Matrix (Fin 2) (Fin 2) (Qp p)} {α β c : Qp p} {m : ℕ} (hm : 0 < m)
    (hA : A.charpoly = (X - C α) * (X - C β)) (hn : ‖α‖ ≠ ‖β‖) : A ^ m ≠ c • (1 : Matrix (Fin 2) (Fin 2) (Qp p)) := by
  intro h
  have ea := eig_pow A (α := α) m (by rw [hA]; simp) h
  have eb := eig_pow A (α := β) m (by rw [hA]; simp) h
  apply hn
  have := congrArg norm (ea.trans eb.symm)
  rw [norm_pow, norm_pow] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne').1 this

theorem offdiag (hN : T.SemistableRepLaws p) (hWD : T.WeilDeligneLaws p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hW : PadicHodge.T.WeilDeligneProperties p)
    {H H' : Subgroup (Γ p)} {ρ : LRep p 2} {r : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)}
    {N : Matrix (Fin 2) (Fin 2) (Qp p)} {Y : GL (Fin 2) (Qp p)} {χ : Fin 2 → Γ p → (Qp p)ˣ} {g₀ : Γ p} {f : ℕ}
    {α β : Qp p} (ho : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) (hS : SSt H ρ) (hR : IsWeilDeligneRepOf H ρ r N) (hg₀ : g₀ ∈ H)
    (hd₀ : Deg g₀ 0 f) (hA : (r g₀).charpoly = (X - C α) * (X - C β)) (hn : ‖α‖ ≠ ‖β‖)
    (hY : ∀ g ∈ H', Y * ρ g * Y⁻¹ = dgL χ g) {h : Γ p} (hh : h ∈ H) {a b : Fin 2} (hab : a ≠ b) :
    (Y * ρ h * Y⁻¹).val b a = 0 := by
  by_contra hM
  have hρ := hS.1
  let K : Subgroup (Γ p) := H' ⊓ H'.comap (MulAut.conj h).toMonoidHom
  have memK : ∀ g, g ∈ K ↔ g ∈ H' ∧ h * g * h⁻¹ ∈ H' := fun g => by
    simp [K, Subgroup.mem_comap, MulAut.conj_apply]
  have hK : IsOpen (K : Set (Γ p)) :=
    ho.inter (ho.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  have rel : ∀ g ∈ K, χ a g = χ b (h * g * h⁻¹) := fun g hg => by
    obtain ⟨g1, g2⟩ := (memK g).1 hg
    have e1 : ρ (h * g * h⁻¹) * ρ h = ρ h * ρ g := by
      rw [← hρ.2.1 _ (hle g2) _ hh, ← hρ.2.1 _ hh _ (hle g1)]; congr 1; group
    have e2 : dgL χ (h * g * h⁻¹) * (Y * ρ h * Y⁻¹) = (Y * ρ h * Y⁻¹) * dgL χ g := by
      rw [← hY _ g2, ← hY _ g1]
      calc Y * ρ (h * g * h⁻¹) * Y⁻¹ * (Y * ρ h * Y⁻¹) = Y * (ρ (h * g * h⁻¹) * ρ h) * Y⁻¹ := by group
        _ = Y * (ρ h * ρ g) * Y⁻¹ := by rw [e1]
        _ = (Y * ρ h * Y⁻¹) * (Y * ρ g * Y⁻¹) := by group
    have e3 := congrArg (fun u : GL (Fin 2) (Qp p) => u.val b a) e2
    simp only [Units.val_mul, dgL, Matrix.diagonal_mul, Matrix.mul_diagonal] at e3
    exact Units.ext (mul_left_cancel₀ hM (e3.symm.trans (mul_comm _ _)))
  have res2 := hL.res 2 H H' ρ (dgL χ) Y 1 ho (fun g hg => by simpa using hle hg)
    (fun g hg => by simpa using (hY g hg).symm)
  have hSχ : SSt H' (dgL χ) := res2.2.1 hS
  have hRχ : IsWeilDeligneRepOf H' (dgL χ) r N := by simpa using res2.2.2.2.2 r N hR
  have hsum := hN.sum 1 1 H' (dgL fun _ : Fin 1 => χ 0) (dgL fun _ : Fin 1 => χ 1) (dgL χ) (isSum_diagonalRep H' χ)
  have hSc : ∀ j, SSt H' (dgL fun _ : Fin 1 => χ j) := by
    obtain ⟨s0, s1⟩ := hsum.1.1 hSχ
    intro j; fin_cases j
    exacts [s0, s1]
  have ex : ∀ j, ∃ (rj : Γ p → Matrix (Fin 1) (Fin 1) (Qp p)) (Nj : Matrix (Fin 1) (Fin 1) (Qp p)),
      IsWeilDeligneRepOf H' (dgL fun _ : Fin 1 => χ j) rj Nj := fun j =>
    let ⟨rj, _, w⟩ := hWD.ex 1 H' H' _ (hSc j).1 le_rfl (hSc j); ⟨rj, _, w⟩
  choose R NN hRc using ex
  have hIc : ∀ j, ∀ g ∈ H', Deg g 0 0 → R j g = 1 := fun j => (hW.cris 1 H' _ (R j) (NN j) (hRc j)).2.1 (hSc j)
  have hmc : ∀ j, ∀ g ∈ H', ∀ g' ∈ H', InWeilGroup g → InWeilGroup g' → R j (g * g') = R j g * R j g' := fun j =>
    (hWD.str 1 H' _ (R j) (NN j) (hRc j)).2.2.1
  have w1 : IsWeilDeligneRepOf K (dgL fun _ : Fin 1 => χ a) (fun g => R b (h⁻¹⁻¹ * g * h⁻¹)) (NN b) :=
    (hL.res 1 H' K (dgL fun _ : Fin 1 => χ b) (dgL fun _ : Fin 1 => χ a) 1 h⁻¹ hK
      (fun g hg => by simpa using ((memK g).1 hg).2)
      (fun g hg => by ext i j; simp [dgL, rel g hg])).2.2.2.2 _ _ (hRc b)
  have w2 : IsWeilDeligneRepOf K (dgL fun _ : Fin 1 => χ a) (R a) (NN a) := by
    simpa using (hL.res 1 H' K _ (dgL fun _ : Fin 1 => χ a) 1 1 hK (fun g hg => by simpa using ((memK g).1 hg).1)
      (fun g hg => by simp)).2.2.2.2 _ _ (hRc a)
  obtain ⟨y, -, hy⟩ := hWD.uq 1 K _ _ _ _ _ w2 w1
  have : K.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen K hK
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨m, hm0, -, hmK⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := K)) g₀
  have d1 : Deg (g₀ ^ m) 0 (f * m) := by simpa using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd₀ m
  obtain ⟨k1, k2⟩ := (memK _).1 hmK
  have dc : Deg (h * g₀ ^ m * h⁻¹) 0 (f * m) := by simpa using PadicHodge.W.deg_conj h⁻¹ d1
  have e1 : R a (g₀ ^ m) = R b (h * g₀ ^ m * h⁻¹) := (one_cancel y (by simpa using hy _ hmK ⟨_, _, d1⟩)).symm
  have e2 : R b (h * g₀ ^ m * h⁻¹) = R b (g₀ ^ m) := r_same (hmc b) (hIc b) k2 k1 dc d1
  have e01 : R 0 (g₀ ^ m) = R 1 (g₀ ^ m) := by
    have := e1.trans e2
    fin_cases a <;> fin_cases b
    exacts [absurd rfl hab, this, this.symm, absurd rfl hab]
  have ws := hWD.sum 1 1 H' _ _ (dgL χ) (R 0) (NN 0) (R 1) (NN 1) (isSum_diagonalRep H' χ) (hRc 0) (hRc 1)
  obtain ⟨Z, -, hZ⟩ := hWD.uq 2 H' (dgL χ) r N _ _ hRχ ws
  have hZ1 := hZ _ k1 ⟨_, _, d1⟩
  rw [← e01, bsum_self_eq_smul_one] at hZ1
  have hr1 : r (g₀ ^ m) = R 0 (g₀ ^ m) 0 0 • (1 : Matrix (Fin 2) (Fin 2) (Qp p)) := by
    have e : Z.val * r (g₀ ^ m) = Z.val * (R 0 (g₀ ^ m) 0 0 • (1 : Matrix (Fin 2) (Fin 2) (Qp p))) := by
      rw [← hZ1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    have := congrArg (Z⁻¹.val * ·) e
    simpa [← mul_assoc] using this
  obtain ⟨-, -, hmul, -, -⟩ := hWD.str 2 H ρ r N hR
  have hI := (hW.cris 2 H ρ r N hR).2.1 hS
  have hp := PhiModuleTheory.G.DegreeDeterminantNorm.r_pow hmul hI hg₀ hd₀ m
  exact norm_ne_pow hm0 hA hn (hp ▸ hr1)

theorem locSub_of (hS : T.SemistableLocalLaws) (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p)
    (hW : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.WeilDeligneProperties p) : T.LocSub := by
  intro p _ H H' ρ r N Y χ g₀ f α β ho hle hSS hR hg₀ hf hd₀ hA hn hY i
  have off := fun {h : Γ p} (hh : h ∈ H) {a b : Fin 2} (hab : a ≠ b) =>
    offdiag (hS p).1 (hS p).2.1 (hL p) (hW p) ho hle hSS hR hg₀ hd₀ hA hn hY hh hab
  have hne : ∀ g ∈ H, (Y * ρ g * Y⁻¹).val i i ≠ 0 := fun g hg => by
    have hu := Matrix.isUnits_det_units (Y * ρ g * Y⁻¹)
    rw [Matrix.det_fin_two, off hg (a := 1) (b := 0) (by decide), off hg (a := 0) (b := 1) (by decide),
      mul_zero, sub_zero] at hu
    have := hu.ne_zero
    fin_cases i
    exacts [left_ne_zero_of_mul this, right_ne_zero_of_mul this]
  let χ' : Γ p → (Qp p)ˣ := by
    classical
    exact fun g => if hz : (Y * ρ g * Y⁻¹).val i i = 0 then 1 else Units.mk0 _ hz
  have hχ' : ∀ g ∈ H, (χ' g : Qp p) = (Y * ρ g * Y⁻¹).val i i := fun g hg => by
    simp only [χ', dif_neg (hne g hg), Units.val_mk0]
  have hmul : ∀ x ∈ H, ∀ y ∈ H,
      (Y * ρ (x * y) * Y⁻¹).val i i = (Y * ρ x * Y⁻¹).val i i * (Y * ρ y * Y⁻¹).val i i := by
    intro x hx y hy
    have e : Y * ρ (x * y) * Y⁻¹ = (Y * ρ x * Y⁻¹) * (Y * ρ y * Y⁻¹) := by
      rw [hSS.1.2.1 x hx y hy]; group
    rw [e, Units.val_mul, Matrix.mul_apply,
      Finset.sum_eq_single i (fun j _ hj => by rw [off hx hj, zero_mul]) (by simp)]
  refine ⟨χ', ⟨Subgroup.isOpen_mono hle ho, fun x hx y hy => ?_, ?_⟩, fun g hg => ?_⟩
  · apply Units.ext
    show Matrix.diagonal (fun _ : Fin 1 => (χ' (x * y) : Qp p)) =
      Matrix.diagonal (fun _ : Fin 1 => (χ' x : Qp p)) * Matrix.diagonal (fun _ : Fin 1 => (χ' y : Qp p))
    rw [Matrix.diagonal_mul_diagonal, hχ' _ (H.mul_mem hx hy), hχ' x hx, hχ' y hy, hmul x hx y hy]
  · have hc : ContinuousOn (fun g => Matrix.diagonal fun _ : Fin 1 => (Y.val * (ρ g).val * Y⁻¹.val) i i) H :=
      (Continuous.matrix_diagonal (continuous_pi fun _ =>
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i i)).comp_continuousOn
        hSS.1.2.2
    refine hc.congr fun g hg => ?_
    show Matrix.diagonal (fun _ : Fin 1 => (χ' g : Qp p)) = _
    rw [hχ' g hg, Units.val_mul, Units.val_mul]
  · apply Units.ext
    rw [hχ' g (hle hg), hY g hg]
    simp [dgL]

end
end SemistableCompatibility.SemistableEigenlines
end
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.T
def HeckeAbs : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (n : ℕ) (π : Cusp E (Fin n)) (i : AutomorphicRepresentationsGL.CP E), n = 1 →
  ∀ᶠ w in cofinite, ∃ z : ℂ, AutomorphicTensorProduct.sat (π.loc w) = {z} ∧
    ‖z‖ = SymplecticTransfer.qv w ^ (-((((π.inf (AutomorphicRepresentationsGL.coE i)).map Complex.re).sum +
      ((π.inf (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))).map Complex.re).sum) / 2))
end SemistableCompatibility.T
namespace SemistableCompatibility.RankTwoIsobaricPair
variable {k : Fld} [NumberField k] [IsCMField k]

theorem sum_re_le {x : ℂ} {A : Multiset ℂ} (h : A ≤ {x, -x}) :
    (A.map Complex.re).sum = 0 ∨ (A.map Complex.re).sum = x.re ∨ (A.map Complex.re).sum = -x.re := by
  have := Multiset.mem_powerset.2 h
  simp [Multiset.insert_eq_cons, Multiset.powerset_cons] at this
  rcases this with (rfl | rfl) | rfl | rfl <;> simp

theorem t_ne {m : ℕ} (hm : 0 < m) {a b : ℝ} (ha : a = 0 ∨ a = m + 1 / 2 ∨ a = -(m + 1 / 2))
    (hb : b = 0 ∨ b = m + 1 / 2 ∨ b = -(m + 1 / 2)) : -(a + b) ≠ 1 ∧ -(a + b) ≠ -1 := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem two_pts {B : AutomorphicTensorProduct.Isob k} (hc : 2 ≤ Multiset.card B) (hr : AutomorphicTensorProduct.rank B = 2) :
    ∃ π₁ π₂ : AutomorphicTensorProduct.CF k, B = {π₁, π₂} ∧ π₁.rk = 1 ∧ π₂.rk = 1 := by
  have le : Multiset.card B ≤ AutomorphicTensorProduct.rank B := by
    have := Multiset.sum_map_le_sum_map (s := B) (fun _ => 1) AutomorphicTensorProduct.CF.rk fun π _ => π.2
    simpa [AutomorphicTensorProduct.rank] using this
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 (by omega : Multiset.card B = 2)
  have ha : 0 < a.rk := a.2
  have hb : 0 < b.rk := b.2
  unfold AutomorphicTensorProduct.rank at hr
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton] at hr
  have hr' : a.rk + b.rk = 2 := hr
  exact ⟨a, b, rfl, by omega, by omega⟩

theorem ms_fin_two_eq_pair (f : Fin 2 → ℂ) : AutomorphicRepresentationsGL.ms f = {f 0, f 1} := by
  simp [AutomorphicRepresentationsGL.ms, Fin.univ_val_map]
  rfl

end SemistableCompatibility.RankTwoIsobaricPair
end
end
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.ExponentRealPartCases
variable {k : Fld} [NumberField k] [IsCMField k]

theorem caseA (I : SpectralInputs) (hC : T.RamanujanConjSelfDualAlmostEverywhere) {l : AlgebraicWeight₂ (A0 k 1)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y)
    {S : Set (Pl k)} (fS : S.Finite) {lam : Pl k → Multiset ℂ} (off : D.Off Y S lam) {Pi : Cusp k (Fin 2)}
    (coh : Coh l.a Pi) (loc : ∀ u, cP u ≠ u → IsSplitLocalComponent D.q D.M Y u (Pi.loc u)) :
    ∀ᶠ u in cofinite, cP u ≠ u → ∃ z₁ z₂ : ℂ, lam u = {z₁, z₂} ∧
      (‖z₁‖ = SymplecticTransfer.qv u ^ (0 : ℝ) * ‖z₂‖ ∨ ‖z₂‖ = SymplecticTransfer.qv u ^ (0 : ℝ) * ‖z₁‖) := by
  have ht := hC k 2 l.a Pi (by norm_num) coh
  refine (ht.and fS.eventually_cofinite_notMem).mono fun u ⟨h1, h2⟩ hs => ?_
  obtain ⟨ρ, a, b, e⟩ := off u h2 hs
  obtain ⟨s', e'⟩ := AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D irr hs a (loc u hs)) b
  have card := BaseChangeAndInduction.sat_card (AttachedGaloisRepresentation.i_gl I) Pi (by norm_num) s'
  have n1 := h1 hs s'
  rw [e', e] at card n1
  obtain ⟨z₁, z₂, hz⟩ := Multiset.card_eq_two.1 card
  rw [hz] at n1
  refine ⟨z₁, z₂, hz, .inl ?_⟩
  rw [Real.rpow_zero, one_mul, n1 z₁ (by simp), n1 z₂ (by simp)]

theorem eventually_satake_eq_isobaric (I : SpectralInputs) {l : AlgebraicWeight₂ (A0 k 1)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y)
    {S : Set (Pl k)} (fS : S.Finite) {lam : Pl k → Multiset ℂ} (off : D.Off Y S lam) (W : UnitaryTraceComparison.Half k)
    {lam' : Pl k → Multiset ℂ} (hsat : D.Sat W Y lam') {B : AutomorphicTensorProduct.Isob k} (hi : IsIsobaricOfWeightAndSatakeSystem W (wt l) lam' B) :
    ∀ᶠ u in cofinite, cP u ≠ u → lam u = AutomorphicTensorProduct.satI B u := by
  have hL : ConjugatePlaceComponent := conjugatePlaceReduction_holds I.1 (AttachedGaloisRepresentation.i_lr I) (AttachedGaloisRepresentation.i_gl I)
  have cc : ∀ w : Pl k, cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl
  have e1 := hsat.and hi.2.2
  have fin := eventually_cofinite.1 e1
  have fT := (fS.union (fin.union (fin.image (conjPlace k))))
  refine fT.eventually_cofinite_notMem.mono fun w hw hs => ?_
  have w1 : w ∉ S := fun q => hw (.inl q)
  have w2 : w ∉ {u | ¬ ((u ∈ W.W → ∃ ρ, IsSplitLocalComponent D.q D.M Y u ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam' u) ∧
      (u ∈ W.W → AutomorphicTensorProduct.satI B u = lam' u ∧ AutomorphicTensorProduct.satI B (cP u) = (lam' u).map (·⁻¹)))} := fun q => hw (.inr (.inl q))
  have w3 : cP w ∉ {u | ¬ ((u ∈ W.W → ∃ ρ, IsSplitLocalComponent D.q D.M Y u ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam' u) ∧
      (u ∈ W.W → AutomorphicTensorProduct.satI B u = lam' u ∧ AutomorphicTensorProduct.satI B (cP u) = (lam' u).map (·⁻¹)))} := fun q => hw (.inr (.inr ⟨_, q, cc w⟩))
  obtain ⟨ρ₁, a₁, b₁, c₁⟩ := off w w1 hs
  rcases (W.spec w).1 hs with h | h
  · obtain ⟨q1, q2⟩ := not_not.1 w2
    obtain ⟨ρ, a, b, e⟩ := q1 h
    rw [(q2 h).1, ← e, ← c₁]
    exact (AttachedGaloisRepresentation.sat_eq I a₁.1 (AttachedGaloisRepresentation.uniq I D irr hs a₁ a) b₁).2.symm
  · obtain ⟨q1, q2⟩ := not_not.1 w3
    obtain ⟨ρ, a, b, e⟩ := q1 h
    have hu : cP (cP w) ≠ cP w := by rw [cc]; exact hs.symm
    obtain ⟨ρ', a', -, f, e'⟩ := AttachedGaloisRepresentation.loc_conj hL D (cc w) hu a
    have t := (q2 h).2
    rw [cc] at t
    rw [t, ← e, ← e' b, ← c₁]
    exact (AttachedGaloisRepresentation.sat_eq I a₁.1 (AttachedGaloisRepresentation.uniq I D irr hs a₁ a') b₁).2.symm

theorem infP {l : AlgebraicWeight₂ (A0 k 1)} {m : ℕ} (hl : ∀ τ, l.a τ 0 = m ∧ l.a τ 1 = -m) {B : AutomorphicTensorProduct.Isob k} (h : HasInfinitesimalCharacterOfWeight B (wt l))
    {π₁ π₂ : AutomorphicTensorProduct.CF k} (hB : B = {π₁, π₂}) (i : AutomorphicRepresentationsGL.CP k) :
    π₁.f.inf (AutomorphicRepresentationsGL.coE i) + π₂.f.inf (AutomorphicRepresentationsGL.coE i) = {-((m : ℂ) + 1 / 2), -(-((m : ℂ) + 1 / 2))} ∧
    π₁.f.inf (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) + π₂.f.inf (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) =
      {(m : ℂ) + 1 / 2, -((m : ℂ) + 1 / 2)} := by
  subst hB
  obtain ⟨h1, h2⟩ := h i
  simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind] at h1 h2
  rw [h1, h2]
  simp [AutomorphicRepresentationsGL.ms, Fin.univ_val_map, wt, (hl _).1, (hl _).2, AutomorphicRepresentationsGL.rhoB]
  refine ⟨?_, ?_⟩
  · show (_ : ℂ) ::ₘ {(_ : ℂ)} = _
    rw [show -(((2 : ℂ) - 1) / 2) + -(m : ℂ) = -2⁻¹ + -(m : ℂ) by ring,
      show (1 : ℂ) - (2 - 1) / 2 + m = m + 2⁻¹ by ring]
  · show (_ : ℂ) ::ₘ {(_ : ℂ)} = _
    rw [show (m : ℂ) + ((2 : ℂ) - 1) / 2 = m + 2⁻¹ by ring,
      show -(m : ℂ) + ((2 - 1) / 2 - 1) = -2⁻¹ + -(m : ℂ) by ring]

theorem sum_re_m {m : ℕ} {A : Multiset ℂ}
    (h : A ≤ {-((m : ℂ) + 1 / 2), -(-((m : ℂ) + 1 / 2))} ∨ A ≤ {(m : ℂ) + 1 / 2, -((m : ℂ) + 1 / 2)}) :
    (A.map Complex.re).sum = 0 ∨ (A.map Complex.re).sum = m + 1 / 2 ∨ (A.map Complex.re).sum = -(m + 1 / 2) := by
  rcases h with h | h <;> rcases RankTwoIsobaricPair.sum_re_le h with e | e | e <;> rw [e] <;> simp

theorem re_neg {A₁ A₂ : Multiset ℂ} {x : ℂ} (h : A₁ + A₂ = {x, -x}) :
    (A₂.map Complex.re).sum = -(A₁.map Complex.re).sum := by
  have := congrArg (fun s => (s.map Complex.re).sum) h
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Complex.neg_re] at this
  linarith

theorem caseB (hH : T.HeckeAbs) {m : ℕ} (hm : 0 < m) {l : AlgebraicWeight₂ (A0 k 1)} (hl : ∀ τ, l.a τ 0 = m ∧ l.a τ 1 = -m)
    {lam : Pl k → Multiset ℂ} {W : UnitaryTraceComparison.Half k} {lam' : Pl k → Multiset ℂ} {B : AutomorphicTensorProduct.Isob k} (hc : 2 ≤ Multiset.card B)
    (hi : IsIsobaricOfWeightAndSatakeSystem W (wt l) lam' B) (hlam : ∀ᶠ u in cofinite, cP u ≠ u → lam u = AutomorphicTensorProduct.satI B u) :
    ∃ T : ℝ, T ≠ 1 ∧ T ≠ -1 ∧ ∀ᶠ u in cofinite, cP u ≠ u →
      ∃ z₁ z₂ : ℂ, lam u = {z₁, z₂} ∧ (‖z₁‖ = SymplecticTransfer.qv u ^ T * ‖z₂‖ ∨ ‖z₂‖ = SymplecticTransfer.qv u ^ T * ‖z₁‖) := by
  obtain ⟨π₁, π₂, hB, r₁, r₂⟩ := RankTwoIsobaricPair.two_pts hc hi.1
  obtain ⟨i⟩ : Nonempty (AutomorphicRepresentationsGL.CP k) := ⟨⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩⟩
  obtain ⟨hP, hQ⟩ := infP hl hi.2.1 hB i
  have a₁ := sum_re_m (.inl (hP ▸ Multiset.le_add_right _ _))
  have c₁ := sum_re_m (.inr (hQ ▸ Multiset.le_add_right _ _))
  have sa := re_neg hP
  have sc := re_neg hQ
  have t := RankTwoIsobaricPair.t_ne hm a₁ c₁
  refine ⟨_, t.1, t.2, ?_⟩
  have e₁ := hH k π₁.rk π₁.f i r₁
  have e₂ := hH k π₂.rk π₂.f i r₂
  refine ((hlam.and e₁).and e₂).mono fun u ⟨⟨h0, ⟨z₁, s₁, n₁⟩⟩, ⟨z₂, s₂, n₂⟩⟩ hs => ⟨z₁, z₂, ?_, .inl ?_⟩
  · rw [h0 hs, hB]
    simp [AutomorphicTensorProduct.satI, Multiset.insert_eq_cons, s₁, s₂]
  · rw [n₁, n₂, sa, sc, ← Real.rpow_add (SymplecticTransfer.residueCard_pos₃ u)]
    congr 1
    ring

end SemistableCompatibility.ExponentRealPartCases
namespace SemistableCompatibility
open ExponentRealPartCases in
theorem stSat_of (I : SpectralInputs) (hU : Up) (hC : T.RamanujanConjSelfDualAlmostEverywhere) (hH : T.HeckeAbs) : T.StSat := by
  intro k _ _ p _ ι w m l D Y lam hB hMu hw hm hl irr sph off
  obtain ⟨hBs, -, -⟩ := AutomorphyLifting.U.baseField_conditions_and_split_over_ell (n := 1) hB
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  have fS : ({w, cP w} : Set (Pl k)).Finite := (Set.finite_singleton _).insert _
  rcases (hU k 1 hBs l D Y irr sph).1 W with ⟨Pi, coh, -, loc⟩ | ⟨lam', hsat, B, hc, hi⟩
  · exact ⟨0, by norm_num, by norm_num, caseA I hC D irr fS off coh loc⟩
  · exact caseB hH hm hl hc hi (eventually_satake_eq_isobaric I D irr fS off W hsat hi)
end SemistableCompatibility
end
end
section

open NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
noncomputable section
namespace SemistableCompatibility.HeckeCharacterExponentRealPart
variable {K : Type} [Field K] [NumberField K]

theorem exists_r (χ : Hecke K) : ∃ r : ℝ, ∀ x, ‖(χ.χ x : ℂ)‖ = AutomorphicRepresentationsGL.abI x ^ r :=
  ((AutomorphicRepresentationsGL.heckeAbs K).2 χ).1

theorem sph_ae (χ : Hecke K) : ∀ᶠ v in cofinite, (χ.cusp.loc v).Sph := by
  filter_upwards [(LocalHarmonicAnalysis.flathAll K 1 χ.cusp).unr] with v hv
  exact hv _ (Classical.epsilon_spec ⟨_, χ.isLoc v⟩)

theorem heckeChar_eventually_unramified (χ : Hecke K) : ∀ᶠ v in cofinite, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc v) :=
  (sph_ae χ).mono fun v hv => ((LocalCoefficients.BaseChangeRankOne.one_loc χ v).sph).1 hv

theorem norm_fin (χ : Hecke K) {r : ℝ} (hr : ∀ x, ‖(χ.χ x : ℂ)‖ = AutomorphicRepresentationsGL.abI x ^ r) (v : AdelicSymplecticBasics.Pl K) :
    ‖((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)‖ = SymplecticTransfer.qv v ^ (-r) := by
  rw [χ.loc_apply, hr, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, Real.inv_rpow (SymplecticTransfer.residueCard_pos₃ v).le, Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ v).le]

theorem norm_co {k : CharactersWithLocalConditions.Fld} [NumberField k] (χ : Hecke k) {r : ℝ} (hr : ∀ x, ‖(χ.χ x : ℂ)‖ = AutomorphicRepresentationsGL.abI x ^ r)
    (w : AutomorphicRepresentationsGL.CP k) (y : ℂˣ) :
    ‖(χ.co w y : ℂ)‖ = ‖AutomorphicRepresentationsGL.chC 0 r (y : ℂ)‖ := by
  have e := AutomorphicTensorProduct.Sl.abs_det_complexPlace_cpow w (r : ℂ) (Matrix.GeneralLinearGroup.scalar (Fin 1) y)
  have d : (Matrix.GeneralLinearGroup.scalar (Fin 1) y).val.det = y := by simp
  rw [d] at e
  rw [← e, ← AutomorphicRepresentationsGL.hecke_det_complexInclusion, hr, Complex.norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _)]
  simp

theorem norm_complexCharacter_two (k : ℤ) (u : ℂ) : ‖AutomorphicRepresentationsGL.chC k u 2‖ = (2 : ℝ) ^ (2 * u.re) := by
  have h : ‖(2 : ℂ)‖ = 2 := by simp
  rw [AutomorphicRepresentationsGL.chC, h, norm_mul, norm_zpow, show ((2 : ℂ) / ((2 : ℝ) : ℂ)) = 1 by norm_num, norm_one, one_zpow, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos two_pos]
  simp

theorem re_eq {k : CharactersWithLocalConditions.Fld} [NumberField k] (χ : Hecke k) {r : ℝ} (hr : ∀ x, ‖(χ.χ x : ℂ)‖ = AutomorphicRepresentationsGL.abI x ^ r)
    (w : AutomorphicRepresentationsGL.CP k) {l : ℤ} {u : ℂ} (h : ∀ z : ℂˣ, (χ.co w z : ℂ) = AutomorphicRepresentationsGL.chC l u z) : u.re = r := by
  have e := norm_co χ hr w (Units.mk0 2 two_ne_zero)
  rw [h, Units.val_mk0, norm_complexCharacter_two] at e
  have e' : ‖AutomorphicRepresentationsGL.chC 0 (r : ℂ) 2‖ = (2 : ℝ) ^ (2 * r) := by rw [norm_complexCharacter_two]; simp
  rw [e'] at e
  have := congrArg Real.log e
  rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at this
  have l := Real.log_pos one_lt_two
  have := mul_right_cancel₀ l.ne' this
  linarith

end SemistableCompatibility.HeckeCharacterExponentRealPart
namespace SemistableCompatibility

theorem heckeAbs_of : SemistableCompatibility.T.HeckeAbs := by
  intro E _ _ n π i hn
  subst hn
  obtain ⟨χ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π
  obtain ⟨r, hr⟩ := HeckeCharacterExponentRealPart.exists_r χ
  obtain ⟨l, u, hp, hc⟩ := χ.exists_complexParam_cusp LocalCoefficients.locInf i
  have hu := HeckeCharacterExponentRealPart.re_eq χ hr i hc
  have e1 : χ.cusp.inf (AutomorphicRepresentationsGL.coE i) = {u + (l : ℂ) / 2} := by
    rw [show AutomorphicRepresentationsGL.coE i = i.1.embedding from rfl, RankinSelbergTheory.UnitaryExponents.inf_emb, hp]; simp [AutomorphicRepresentationsGL.pz]
  have e2 : χ.cusp.inf (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) = {u - (l : ℂ) / 2} := by
    rw [show AutomorphicRepresentationsGL.coE i = i.1.embedding from rfl, RankinSelbergTheory.UnitaryExponents.inf_conj, hp]; simp [AutomorphicRepresentationsGL.antiholomorphicExponents]
  filter_upwards [HeckeCharacterExponentRealPart.heckeChar_eventually_unramified χ] with v hv
  refine ⟨_, PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ hv, ?_⟩
  rw [HeckeCharacterExponentRealPart.norm_fin χ hr, e1, e2]
  congr 1
  simp only [Multiset.map_singleton, Multiset.sum_singleton, Complex.add_re, Complex.sub_re]
  rw [hu]
  ring

end SemistableCompatibility
end
end
section

open scoped Matrix
open PadicHodge Polynomial

namespace SemistableCompatibility
noncomputable section

theorem locSub2_of (hS : T.SemistableLocalLaws) (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p)
    (hW : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.WeilDeligneProperties p) : T.LocSub2 := by
  intro p _ H H' ρ r N Y χ g₀ f α β ho hle hSS hR hg₀ hf hd₀ hA hn hY
  have off := fun {h : Γ p} (hh : h ∈ H) {a b : Fin 2} (hab : a ≠ b) =>
    SemistableCompatibility.SemistableEigenlines.offdiag (hS p).1 (hS p).2.1 (hL p) (hW p) ho hle hSS hR hg₀ hd₀ hA hn hY hh hab
  have hne : ∀ i, ∀ g ∈ H, (Y * ρ g * Y⁻¹).val i i ≠ 0 := fun i g hg => by
    have hu := Matrix.isUnits_det_units (Y * ρ g * Y⁻¹)
    rw [Matrix.det_fin_two, off hg (a := 1) (b := 0) (by decide), off hg (a := 0) (b := 1) (by decide),
      mul_zero, sub_zero] at hu
    have := hu.ne_zero
    fin_cases i
    exacts [left_ne_zero_of_mul this, right_ne_zero_of_mul this]
  let χ' : Fin 2 → Γ p → (Qp p)ˣ := by
    classical
    exact fun i g => if hz : (Y * ρ g * Y⁻¹).val i i = 0 then 1 else Units.mk0 _ hz
  refine ⟨χ', fun g hg => ?_⟩
  apply Units.ext
  ext a b
  show (Y * ρ g * Y⁻¹).val a b = Matrix.diagonal (fun l => (χ' l g : Qp p)) a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, χ', dif_neg (hne a g hg), Units.val_mk0]
  · rw [Matrix.diagonal_apply_ne _ hab, off hg (a := b) (b := a) (Ne.symm hab)]

end
end SemistableCompatibility
end
section

open scoped NumberField Classical
open NumberField Filter
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility.CohomologicalSatakeNorm

theorem alg_of_coh {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ} {a : (E →+* ℂ) → Fin N → ℤ}
    {Pi : Cusp E (Fin N)} (hN : 0 < N) (h : UnitaryTraceFormula.Coh a Pi) :
    RegularReciprocity.World.Alg (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm Pi hN h.1} ((1 : ℤ) - N) := by
  intro j z hz
  simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind] at hz
  change z ∈ Pi.inf (j.comp (algebraMap E DworkFamily.St.Qb)) at hz
  rw [(h.2.2 _).2] at hz
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
  refine ⟨a (j.comp (algebraMap E DworkFamily.St.Qb)) i - i, ?_⟩
  simp only [AutomorphicRepresentationsGL.rhoB, Int.cast_sub, Int.cast_one, Int.cast_natCast]
  ring

theorem sat_norm {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] (hW : RegularReciprocity.World.Laws RegularReciprocity.W0) {N : ℕ}
    {a : (E →+* ℂ) → Fin N → ℤ} {Pi : Cusp E (Fin N)} (hN : 0 < N) (h : UnitaryTraceFormula.Coh a Pi) (w : AdelicSymplecticBasics.Pl E)
    (hs : (Pi.loc w).Sph) : ∀ z ∈ AutomorphicTensorProduct.sat (Pi.loc w), ‖z‖ = 1 := by
  obtain ⟨P, hP, hu⟩ := WeilDeligneTheory.exists_over E w
  have hv : (WeilDeligneTheory.ptP E inferInstance P hP).v = w := IsDedekindDomain.HeightOneSpectrum.ext hu
  subst hv
  have hnice : RegularReciprocity.Nice E := ⟨inferInstance, Or.inr inferInstance⟩
  have hram := (hW.ram E hnice (RegularReciprocity.ofUnitaryCuspForm Pi hN h.1) _ (alg_of_coh hN h)).1 P hP ⟨hP, hs⟩
  intro z hz
  refine hram z ?_
  change z ∈ (if hP : P.IsMaximal then AutomorphicTensorProduct.sat (Pi.loc (WeilDeligneTheory.ptP E inferInstance P hP).v) else 0)
  rw [dif_pos hP]
  exact hz

end SemistableCompatibility.CohomologicalSatakeNorm

namespace SemistableCompatibility
open UnitaryLift (cP)

theorem norm_satake_eq_one_of_cohomological (hW : RegularReciprocity.World.Laws RegularReciprocity.W0) : UnitaryTraceFormula.AllK fun E _ _ => ∀ (N : ℕ) (a : (E →+* ℂ) → Fin N → ℤ)
    (Pi : Cusp E (Fin N)), 0 < N → UnitaryTraceFormula.Coh a Pi →
    ∀ᶠ w in cofinite, cP w ≠ w → (Pi.loc w).Sph → ∀ z ∈ AutomorphicTensorProduct.sat (Pi.loc w), ‖z‖ = 1 :=
  fun _ _ _ _ _ _ hN h => Filter.Eventually.of_forall fun w _ hs => CohomologicalSatakeNorm.sat_norm hW hN h w hs

theorem ramanujan_posRank_satake_norm (T : DeRhamReciprocity.SharedTransferHypotheses) : UnitaryTraceFormula.AllK fun E _ _ => ∀ (N : ℕ) (a : (E →+* ℂ) → Fin N → ℤ)
    (Pi : Cusp E (Fin N)), 0 < N → UnitaryTraceFormula.Coh a Pi →
    ∀ᶠ w in cofinite, cP w ≠ w → (Pi.loc w).Sph → ∀ z ∈ AutomorphicTensorProduct.sat (Pi.loc w), ‖z‖ = 1 :=
  norm_satake_eq_one_of_cohomological T.win.laws

end SemistableCompatibility
end
end
section

namespace SemistableCompatibility
theorem ramanujanConjSelfDualAlmostEverywhere_of (T : DeRhamReciprocity.SharedTransferHypotheses) : SemistableCompatibility.T.RamanujanConjSelfDualAlmostEverywhere := ramanujan_posRank_satake_norm T
end SemistableCompatibility
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility.PolarisationConjugate
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.AutomorphyTransferEquivalence

theorem isComplexConjugation_conj₄ {c : G} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (s : G) : RegularReciprocity.St.IsComplexConjugationElement (s⁻¹ * c * s) := by
  obtain ⟨φ, hφ⟩ := hc
  refine ⟨φ.comp (s : Qb →+* Qb), fun z => ?_⟩
  simp only [RingHom.coe_comp, Function.comp_apply, AlgEquiv.mul_apply]
  have : (s : Qb →+* Qb) (s⁻¹ (c (s z))) = c (s z) := by
    show s (s⁻¹ (c (s z))) = c (s z)
    exact AlgEquiv.apply_symm_apply s _
  rw [this]
  exact hφ _

theorem polTr_conj {p n : ℕ} [Fact p.Prime] {K : Fld} {ι : Ql p ≃+* ℂ} {e : ℤ} {ρ : DworkFamily.St.Rep p n} (s : G)
    (hs : ∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K) (h : RegularReciprocity.PolTr K ι e 1 ρ) :
    RegularReciprocity.PolTr K ι e 1 (RegularReciprocity.conjugateRep s ρ) := by
  intro c hc g hg
  have hg' : s⁻¹ * g * s ∈ Gal K := (hs g).1 hg
  have := h (s⁻¹ * c * s) (isComplexConjugation_conj₄ hc s) (s⁻¹ * g * s) hg'
  have e1 : s⁻¹ * c * s * (s⁻¹ * g * s) * (s⁻¹ * c * s) = s⁻¹ * (c * g * c) * s := by group
  have e2 : (s⁻¹ * g * s)⁻¹ = s⁻¹ * g⁻¹ * s := by group
  rw [e1, e2] at this
  have e3 : DworkFamily.St.eps p (s⁻¹ * g * s) = DworkFamily.St.eps p g := GaloisComparison.eps_conj p s g
  rw [e3] at this
  simpa [RegularReciprocity.trc, RegularReciprocity.conjugateRep] using this

theorem cjX (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) : SemistableCompatibility.T.CjX := by
  intro p n _ ι K _ e μ r π s hn hK hs h
  obtain ⟨hrep, hun, hmt, hwt, -⟩ := fwd hW.laws hG hA ι K e μ r π hn hK h
  have hN := nice_of hG p K hK
  have hfd : FiniteDimensional ℚ K := inferInstance
  have hb := (hA hW.laws p n ι K hN).2 π hn h.conjSelfDual₂.1
  obtain ⟨B, hrk, hsp, hinf⟩ := hW.laws.cj K K s hN hN hs (RegularReciprocity.ofUnitaryCuspForm π hn h.conjSelfDual₂.1)
  have hbas := hW.laws.bas K hN (RegularReciprocity.ofUnitaryCuspForm π hn h.conjSelfDual₂.1)
  have hcj : RegularReciprocity.World.IsGaloisConjugate₂ (W := RegularReciprocity.W0) s {RegularReciprocity.ofUnitaryCuspForm π hn h.conjSelfDual₂.1} {B} := by
    obtain ⟨S, hS⟩ := hbas.2.1
    refine ⟨S, fun P hP hoff => ?_⟩
    simp only [RegularReciprocity.World.satI, Multiset.singleton_bind]
    exact (hsp P hP).2 (hS P hP hoff)
  have hg := (hG p n K hfd).1 r
  have hrep' := hg.1.1 hrep
  have hun' := hg.2.1.1 hun
  have hm := (hW.calc'.m K hN p ι n _ e (gen r) hrep' hun').2 hmt
  have hmtB : RegularReciprocity.World.FrobeniusSatakeMatch ι {B} e (RegularReciprocity.conjugateRep s (gen r)) := (hm.2.2.2.2.2.2.2.1 K s {B} hN hs).1 hcj
  have hops := (hW.basic.ops p n K (gen r) hfd hrep').2.2.2.1 s K hs
  have hgc := (hG p n K hfd).1 (cjR s r)
  have hrepc : IsRep (Gal K) (cjR s r) := hgc.1.2 hops.1
  have hunc : AutomorphyLifting.UnrAe K (cjR s r) := hgc.2.1.2 (hops.2.2.2.2 hun')
  have hrkB : RegularReciprocity.W0.rk B = n := hrk.trans hb.1
  have hwtB : RegularReciprocity.World.WtI ι {B} e (fun j => μ (j.comp (s : Qb →+* Qb))) := fun j => by
    rw [infinityType_singleton, hinf, RingHom.comp_assoc, ← infinityType_singleton]
    exact hwt (j.comp (s : Qb →+* Qb))
  have hpolc := polTr_conj s hs (AttachedFormPolarisationWeights.polAut_holds hW hG hA p n ι K e μ r π hn hK h)
  have htempered := (((hW.calc'.a K hN).1 {B}).2.2.2.2.2.1 e (alg_of_wt hwtB)).1
  have hmB := (hW.calc'.m K hN p ι n {B} e (RegularReciprocity.conjugateRep s (gen r)) hops.1 (hops.2.2.2.2 hun')).2 hmtB
  have hpf := (hmB.2.2.2.2.2.2.2.2.2 e 1 (sgn_of hG p K hK) hn htempered hpolc).2
  obtain ⟨π', hn', u, hB⟩ := (hA hW.laws p n ι K hN).1 B hrkB
  subst hB
  have hb' := (hA hW.laws p n ι K hN).2 π' hn' u
  refine ⟨π', ⟨(hb'.2.2.2.1 hK).2 hpf, (hb'.2.2.2.2 e (cjR s r)).2 ⟨hrepc, hunc, hmtB⟩, fun j => h.reg _, ?_⟩, ?_⟩
  · intro j
    rw [hb'.2.2.1, hinf, RingHom.comp_assoc, ← hb.2.2.1]
    exact h.inf _
  · intro P hP
    rw [hb'.2.1 (s • P), hb.2.1 P]
    exact (hsp P hP).1

end SemistableCompatibility.PolarisationConjugate
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.RestrictionConjugate
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

theorem res_conj {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) (s : G) (γ : PadicHodge.Γ l) :
    PadicHodge.res (j.comp (s : Qb →+* Qb)) γ = s⁻¹ * PadicHodge.res j γ * s := by
  ext x
  apply (j.comp (s : Qb →+* Qb)).injective
  rw [PadicHodge.res_spec]
  show γ (j (s x)) = j (s (s⁻¹ (PadicHodge.res j γ (s x))))
  rw [show s (s⁻¹ (PadicHodge.res j γ (s x))) = PadicHodge.res j γ (s x) from AlgEquiv.apply_symm_apply s _, PadicHodge.res_spec]

theorem genericFibre_conjRep {l n : ℕ} [Fact l.Prime] (s g : G) (Y : Rep n (Ol l)) : gen (cjR s Y) g = gen Y (s⁻¹ * g * s) := rfl

theorem localPullback_comp_eq_conjRep {l n : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) (s : G) (Y : Rep n (Ol l)) :
    PadicHodge.localPullbackRep (j.comp (s : Qb →+* Qb)) Y = PadicHodge.localPullbackRep j (cjR s Y) := by
  funext γ
  simp only [PadicHodge.localPullbackRep, res_conj]
  rfl

theorem mem_dec_inv (s g : G) (P : Ideal Zb) : g ∈ Dec (s⁻¹ • P) ↔ s * g * s⁻¹ ∈ Dec P := by
  simp only [Dec, MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    rw [mul_smul, mul_smul, h, smul_inv_smul]
  · intro h
    calc g • s⁻¹ • P = s⁻¹ • (s * g * s⁻¹) • P := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = s⁻¹ • P := by rw [h]

theorem mem_loc_conj {M : Fld} {s : G} (hs : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M) (P : Ideal Zb) (x : G) :
    s⁻¹ * x * s ∈ loc M (s⁻¹ • P) ↔ x ∈ loc M P := by
  show s⁻¹ * x * s ∈ Dec (s⁻¹ • P) ⊓ Gal M ↔ x ∈ Dec P ⊓ Gal M
  simp only [Subgroup.mem_inf, mem_dec_inv]
  rw [show s * (s⁻¹ * x * s) * s⁻¹ = x by group, ← hs]

theorem localSubgroup_comp_inv_smul {l : ℕ} [Fact l.Prime] {M : Fld} {s : G} (hs : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M)
    (j : Qb →+* Ql l) (P : Ideal Zb) : PadicHodge.localGaloisComap (j.comp (s : Qb →+* Qb)) M (s⁻¹ • P) = PadicHodge.localGaloisComap j M P := by
  ext γ
  simp only [PadicHodge.localGaloisComap, Subgroup.mem_comap, res_conj]
  exact mem_loc_conj hs P _

theorem ind_conj {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) (s : G) (P : Ideal Zb) (h : PadicHodge.Ind j P) :
    PadicHodge.Ind (j.comp (s : Qb →+* Qb)) (s⁻¹ • P) := by
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, h]
  exact Iff.rfl

theorem max_inv (s : G) {P : Ideal Zb} (hP : P.IsMaximal) : (s⁻¹ • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s⁻¹)

theorem nat_mem_inv (s : G) {P : Ideal Zb} (p : ℕ) (hp : (p : Zb) ∈ P) : (p : Zb) ∈ s⁻¹ • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  convert hp using 1
  exact map_natCast (MulSemiringAction.toRingHom G Zb s) p

theorem same_conj {k : Fld} {s : G} (hk : ∀ g, g ∈ Gal k ↔ s⁻¹ * g * s ∈ Gal k) (P₀ P : Ideal Zb) :
    Same k P₀ (s⁻¹ • P) ↔ Same k (s • P₀) P := by
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨s * g * s⁻¹, (hk _).2 (by rwa [show s⁻¹ * (s * g * s⁻¹) * s = g by group]), ?_⟩
    rw [smul_smul, show s * g * s⁻¹ * s = s * g by group, ← smul_smul, ← h, smul_inv_smul]
  · rintro ⟨g, hg, h⟩
    exact ⟨s⁻¹ * g * s, (hk g).1 hg, by rw [h, smul_smul, smul_smul]⟩

end SemistableCompatibility.RestrictionConjugate
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.DeRhamWeightConjugate
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F SemistableCompatibility.RestrictionConjugate

theorem isRep_conj {l n : ℕ} [Fact l.Prime] {H H' : Subgroup G} {s : G} (hH : ∀ x, x ∈ H → s⁻¹ * x * s ∈ H')
    (Y : Rep n (Ol l)) (h : IsRep H' Y) : IsRep H (cjR s Y) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · show Y (s⁻¹ * (a * b) * s) = Y (s⁻¹ * a * s) * Y (s⁻¹ * b * s)
    rw [show s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) by group]
    exact h.1 _ (hH a ha) _ (hH b hb)
  · have hc : Continuous fun g : G => s⁻¹ * g * s := (continuous_const.mul continuous_id).mul continuous_const
    exact h.2.comp hc.continuousOn (fun x hx => hH x hx)

theorem deRhamWeights_conjRep {p n : ℕ} [Fact p.Prime] {M : Fld} {s : G} (hs : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M)
    {μ : HodgeTateWeightFamily p} {Y : Rep n (Ol p)} (h : DrW M μ Y) : DrW M (fun j => μ (j.comp (s : Qb →+* Qb))) (cjR s Y) := by
  intro P hP hp
  obtain ⟨⟨hfd, -, -, hrep⟩, hj⟩ := h _ (max_inv s hP) (nat_mem_inv s p hp)
  refine ⟨⟨hfd, hP, hp, isRep_conj (fun x hx => (mem_loc_conj hs P x).2 hx) Y hrep⟩, fun j hj' => ?_⟩
  have := hj (j.comp (s : Qb →+* Qb)) (ind_conj j s P hj')
  rwa [localSubgroup_comp_inv_smul hs, localPullback_comp_eq_conjRep] at this

theorem isCx_conjugate {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (s : G) : AutomorphicRepresentationsGL.IsCx (s⁻¹ * c * s) := by
  obtain ⟨φ, hφ⟩ := hc
  refine ⟨φ.comp (s : Qb →+* Qb), fun z => ?_⟩
  simp only [RingHom.coe_comp, Function.comp_apply, AlgEquiv.mul_apply]
  have : (s : Qb →+* Qb) (s⁻¹ (c (s z))) = c (s z) := by
    show s (s⁻¹ (c (s z))) = c (s z)
    exact AlgEquiv.apply_symm_apply s _
  rw [this]
  exact hφ _

theorem polarized_conjRep {p n : ℕ} [Fact p.Prime] {M : Fld} {s : G} (hs : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M)
    {e : ℤ} {ε : ℤˣ} {Y : Rep n (Ol p)} (h : HasPairingOfSign M e ε Y) : HasPairingOfSign M e ε (cjR s Y) := by
  intro c hc
  obtain ⟨X, h1, h2, h3⟩ := h _ (isCx_conjugate hc s)
  refine ⟨X, h1, h2, fun g hg => ?_⟩
  have := h3 (s⁻¹ * g * s) ((hs g).1 hg)
  rw [show s⁻¹ * c * s * (s⁻¹ * g * s) * (s⁻¹ * c * s) = s⁻¹ * (c * g * c) * s by group, GaloisComparison.eps_conj] at this
  exact this

end SemistableCompatibility.DeRhamWeightConjugate
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.BigImageConjugate
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F SemistableCompatibility.RestrictionConjugate

theorem gal_map_sup {M N : Fld} {s : G} (hs : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M) (hMN : M ≤ N) (g : G) :
    g ∈ Gal (N.map (s : Qb →ₐ[ℚ] Qb) ⊔ M) ↔ s⁻¹ * g * s ∈ Gal N := by
  show g ∈ (N.map (s : Qb →ₐ[ℚ] Qb) ⊔ M).fixingSubgroup ↔ _
  rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]
  constructor
  · rintro ⟨h1, -⟩
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h1 (s y) ((IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩)
    show s⁻¹ (g (s y)) = y
    rw [this]
    exact s.symm_apply_apply y
  · intro h
    have hN : ∀ y ∈ N, s⁻¹ (g (s y)) = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h
    refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hx
      show g (s y) = s y
      calc g (s y) = s (s⁻¹ (g (s y))) := (AlgEquiv.apply_symm_apply s _).symm
        _ = s y := by rw [hN y hy]
    · exact (hs g).2 (IntermediateField.fixingSubgroup_antitone hMN h)

theorem bigA_conjRep {p n : ℕ} [Fact p.Prime] {M : Fld} [NumberField M] {s : G}
    (hs : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M) {Y : Rep n (Ol p)} (h : HasBigAdjointImage M Y) : HasBigAdjointImage M (cjR s Y) := by
  obtain ⟨h2, N, hMN, hN, had, hsc⟩ := h
  have key := gal_map_sup hs hMN
  refine ⟨h2, N.map (s : Qb →ₐ[ℚ] Qb) ⊔ M, le_sup_right, ?_, fun W htr hst => had W htr fun h hh X hX => ?_,
    fun g hg => hsc _ ((key g).1 hg)⟩
  · have := hN
    infer_instance
  · have hg : s * h * s⁻¹ ∈ Gal (N.map (s : Qb →ₐ[ℚ] Qb) ⊔ M) :=
      (key _).2 (by rwa [show s⁻¹ * (s * h * s⁻¹) * s = h by group])
    have := hst _ hg X hX
    rwa [genericFibre_conjRep, show s⁻¹ * (s * h * s⁻¹) * s = h by group] at this

theorem sup_conj {A : Subgroup G} {C : Set G} (t : G) (hA : ∀ g ∈ A, t⁻¹ * g * t ∈ A)
    (hC : ∀ c ∈ C, t⁻¹ * c * t ∈ C) : ∀ g ∈ A ⊔ Subgroup.closure C, t⁻¹ * g * t ∈ A ⊔ Subgroup.closure C := by
  let f : G →* G := { toFun := fun g => t⁻¹ * g * t, map_one' := by group, map_mul' := fun a b => by group }
  have hle : A ⊔ Subgroup.closure C ≤ (A ⊔ Subgroup.closure C).comap f := by
    refine sup_le (fun g hg => ?_) ((Subgroup.closure_le _).2 fun c hc => ?_)
    · exact Subgroup.mem_sup_left (hA g hg)
    · exact Subgroup.mem_sup_right (Subgroup.subset_closure (hC c hc))
  exact fun g hg => hle hg

theorem mem_gal_maximalReal_iff_conj (hG : BrG) (p : ℕ) [Fact p.Prime] {M : Fld} [NumberField M] (hM : Fd M) {s : G}
    (hs : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M) : ∀ g, g ∈ Gal (kp M) ↔ s⁻¹ * g * s ∈ Gal (kp M) := by
  have hP := ((hG p 0 M inferInstance).2.2.1 hM).2.2
  have h1 : ∀ g ∈ RegularReciprocity.GalP M, s⁻¹ * g * s ∈ RegularReciprocity.GalP M :=
    sup_conj s (fun g hg => (hs g).1 hg) (fun c hc => PolarisationConjugate.isComplexConjugation_conj₄ hc s)
  have h2 : ∀ g ∈ RegularReciprocity.GalP M, s⁻¹⁻¹ * g * s⁻¹ ∈ RegularReciprocity.GalP M :=
    sup_conj s⁻¹ (fun g hg => (hs _).2 (by rwa [show s⁻¹ * (s⁻¹⁻¹ * g * s⁻¹) * s = g by group]))
      (fun c hc => PolarisationConjugate.isComplexConjugation_conj₄ hc s⁻¹)
  rw [← hP]
  intro g
  refine ⟨h1 g, fun hg => ?_⟩
  have := h2 _ hg
  rwa [show s⁻¹⁻¹ * (s⁻¹ * g * s) * s⁻¹ = g by group] at this

end SemistableCompatibility.BigImageConjugate
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

theorem cjX_of (hT : DeRhamReciprocity.SharedTransferHypotheses) : T.CjX := PolarisationConjugate.cjX hT.win hT.brG hT.brA

theorem steinbergConjugateBaseChange_of (hG : DeRhamReciprocity.F.BrG) (hC : T.CjX) : T.SteinbergConjugateBaseChange := by
  intro p _ ι M _ P₀ m ε Y π s hM hs hB
  have hk := BigImageConjugate.mem_gal_maximalReal_iff_conj hG p hM hs
  obtain ⟨π', haut, hsph⟩ := hC p 2 ι M 1 (stW p m) Y π s two_pos hM hs hB.aut
  refine ⟨π', ⟨haut, BigImageConjugate.bigA_conjRep hs hB.big, DeRhamWeightConjugate.polarized_conjRep hs hB.pol, fun P hP hns => ?_,
    DeRhamWeightConjugate.deRhamWeights_conjRep hs hB.dr, fun P hP hsm j hj => ?_⟩⟩
  · have hQ := RestrictionConjugate.max_inv s hP
    have := (hsph _ hQ).2 (hB.sph _ hQ fun h => hns ((RestrictionConjugate.same_conj hk P₀ P).1 h))
    rwa [smul_inv_smul] at this
  · have := hB.st _ (RestrictionConjugate.max_inv s hP) ((RestrictionConjugate.same_conj hk P₀ P).2 hsm) (j.comp (s : Qb →+* Qb))
      (RestrictionConjugate.ind_conj j s P hj)
    rwa [RestrictionConjugate.localSubgroup_comp_inv_smul hs, RestrictionConjugate.localPullback_comp_eq_conjRep] at this

theorem steinbergConjugateBaseChange_of_hypotheses (hT : DeRhamReciprocity.SharedTransferHypotheses) : T.SteinbergConjugateBaseChange := steinbergConjugateBaseChange_of hT.brG (cjX_of hT)

end SemistableCompatibility
end
end
