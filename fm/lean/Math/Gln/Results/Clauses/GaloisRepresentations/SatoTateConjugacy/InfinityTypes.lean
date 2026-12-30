import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ParameterExistence
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ArchimedeanPlaces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Filter Matrix Complex

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI)
open AutomorphicRepresentationsGL (chC)

namespace Motivic

theorem iso {G ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {F : G → Matrix ι ι ℂ} {F' : G → Matrix κ κ ℂ} (h : Iso F F') (g) :
    (∀ g', F g = F g' ↔ F' g = F' g') ∧ ∀ c : ℂ, F g = c • 1 ↔ F' g = c • 1 := by
  obtain ⟨X, Y, a, b, c⟩ := h
  have f (g) : F g = X * F' g * Y := by rw [← c, Matrix.mul_assoc, a, Matrix.mul_one]
  have f' (g) : F' g = Y * F g * X := by rw [Matrix.mul_assoc, c, ← Matrix.mul_assoc, b, Matrix.one_mul]
  exact ⟨fun g' => ⟨fun e => by rw [f' g, e, ← f' g'], fun e => by rw [f g, e, ← f g']⟩,
    fun c => ⟨fun e => by rw [f' g, e, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, b], fun e => by rw [f g, e, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, a]⟩⟩

theorem positive (l : ℤ) (z : ℂ) : (∀ t : ℂˣ, (t : ℂ) = ‖(t : ℂ)‖ → chC l z t = 1) ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h t e => by rw [chC, h, ← e, div_self t.ne_zero, _root_.one_zpow, mul_zero, cpow_zero, mul_one]⟩
  have e (s : ℝ) : exp (s * (2 * z)) = 1 := by
    have p := Real.exp_pos s
    have o := ofReal_ne_zero.2 p.ne'
    have n : ‖(Real.exp s : ℂ)‖ = Real.exp s := by rw [norm_real, Real.norm_of_nonneg p.le]
    have := h (Units.mk0 _ o) (by rw [Units.val_mk0, n])
    rwa [Units.val_mk0, chC, n, div_self o, _root_.one_zpow, one_mul, cpow_def_of_ne_zero o, ← ofReal_log p.le, Real.log_exp] at this
  simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (2 * z)).cexp.unique ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq (.of_forall e))

theorem parity (c : ℂ) : ∃ w : ℤ, ∀ l : ℤ, (-1) ^ l = c → Even (l - w) := by
  by_cases h : c = 1
  · exact ⟨0, fun l e => (Int.even_or_odd l).elim (fun x => x.sub Even.zero) fun x => by rw [x.neg_one_zpow, h] at e; norm_num at e⟩
  · exact ⟨1, fun l e => (Int.even_or_odd l).elim (fun x => (h (e.symm.trans x.neg_one_zpow)).elim) fun x => x.sub_odd odd_one⟩

variable {D : Datum} {k : Fld} [NumberField k] {n : ℕ} {B : Isob k} {ρ : Rep D k n}

theorem scalar (par : IsParameter B ρ) (x u) (c : ℂ) : mat ρ (x⁻¹ * D.ι u * x) = c • 1 ↔ ∀ a ∈ BaseChangeAndInduction.pE B (D.emb (inc k) x), chC a.1 a.2 u = c := by
  obtain ⟨r, a, e, i⟩ := par.complex x
  rw [e, Multiset.forall_mem_map_iff]
  refine ((iso i u).2 c).trans ?_
  rw [smul_one_eq_diagonal, diagonal_eq_diagonal_iff]
  exact ⟨fun h i _ => h i, fun h i => h i (Finset.mem_univ_val i)⟩

variable (D) in
def Typed (π : CF k) : Prop := ∃ w : ℤ, ∀ x, ∀ a ∈ π.f.parameterAtEmbedding (D.emb (inc k) x), a.2 = 0 ∧ Even (a.1 - w)

variable (I : In D k)
include I

theorem exists_parameter (u : AutomorphicTensorProduct.Unit B) : ∃ ρ : Rep D k (AutomorphicTensorProduct.rank B), IsParameter B ρ := by
  obtain ⟨b, hb⟩ := (I.par.bijection (AutomorphicTensorProduct.rank B)).sums
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (b ⟨B, u, rfl⟩)
  exact ⟨ρ, (hb _ ρ).1 hρ.symm⟩

theorem exists_sum (ρ : Rep D k n) : ∃ B, IsParameter B ρ := by
  obtain ⟨e, he⟩ := (I.par.bijection n).sums
  exact ⟨_, (he _ ρ).1 (e.apply_symm_apply _)⟩

theorem single {π : CF k} (u : π.f.Unitary) : ∃ τ : Rep D k π.rk, IsParameter {π} τ ∧ (Motivic τ ↔ Typed D π) := by
  obtain ⟨b, hb⟩ := (I.par.bijection π.rk).cuspidal π.2
  obtain ⟨τ, hτ⟩ := Quot.exists_rep (b ⟨π.f, u⟩).1
  have par : IsParameter {π} τ := (hb _ τ).1 hτ.symm
  have s (x u) (c : ℂ) : mat τ (x⁻¹ * D.ι u * x) = c • 1 ↔ ∀ a ∈ π.f.parameterAtEmbedding (D.emb (inc k) x), chC a.1 a.2 u = c :=
    (scalar par x u c).trans (by rw [show BaseChangeAndInduction.pE {π} _ = π.f.parameterAtEmbedding _ from Multiset.singleton_bind _ _])
  refine ⟨τ, par, fun h => ?_, fun ⟨w, h⟩ x => ⟨fun t e => ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := Exists.schur ((b ⟨π.f, u⟩).2 τ hτ.symm) (mat τ (D.ι (-1))) fun z => by
      show mat τ _ * (τ z).val = (τ z).val * mat τ _
      rw [← mat_coe]
      refine .trans ?_ (congrArg _ (h z).2)
      rw [← (h 1).2, ← (on_mat τ).mul _ (mem_ι _ _) _ z.2, ← (on_mat τ).mul _ z.2 _ (mem_ι _ _)]
      exact congrArg _ (by group)
    obtain ⟨w, hw⟩ := parity c
    exact ⟨w, fun x a m => ⟨(positive a.1 _).1 fun t e => (s x t 1).1 (((h x).1 t e).trans (one_smul _ _).symm) a m,
      hw _ ((chC_neg_one _ _).symm.trans ((s x (-1) c).1 ((h x).2.trans hc) a m))⟩⟩
  · exact ((s x t 1).2 fun a m => (positive _ _).2 (h x a m).1 t e).trans (one_smul _ _)
  · have e (x) := (s x (-1) ((-1) ^ w)).2 fun a m => (chC_neg_one _ _).trans (by
      rw [← sub_add_cancel a.1 w, zpow_add₀ (neg_ne_zero.2 one_ne_zero), (h x a m).2.neg_one_zpow, one_mul])
    rw [e, ← e 1, _root_.inv_one, one_mul, mul_one]

theorem iff_typed (par : IsParameter B ρ) : Motivic ρ ↔ ∀ π ∈ B, Typed D π := by
  induction B using Multiset.induction_on generalizing n with
  | empty =>
    obtain rfl : 0 = n := (I.par.bijection n).rank 0 ρ par
    exact iff_of_true (fun x => ⟨fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩) fun _ m => (Multiset.notMem_zero _ m).elim
  | cons π B ih =>
    obtain ⟨τ, p, e⟩ := single I (par.unitary π (Multiset.mem_cons_self _ _))
    obtain ⟨ρ', p'⟩ := exists_parameter I (B := B) fun π m => par.unitary π (Multiset.mem_cons_of_mem m)
    have i := iso ((I.par.operations _ _ _ _ _ _ τ ρ' ρ p p' par).1.1 (Multiset.singleton_add π B).symm)
    have a (g) : mat ρ g = 1 ↔ mat τ g = 1 ∧ mat ρ' g = 1 := by
      have := (i g).2 1
      rwa [one_smul, one_smul, ← fromBlocks_one, fromBlocks_inj, and_iff_right rfl, and_iff_right rfl] at this
    have b (g g') : mat ρ g = mat ρ g' ↔ mat τ g = mat τ g' ∧ mat ρ' g = mat ρ' g' := by
      have := (i g).1 g'
      rwa [fromBlocks_inj, and_iff_right rfl, and_iff_right rfl] at this
    rw [Multiset.forall_mem_cons, ← e, ← ih p']
    exact ⟨fun h => ⟨fun x => ⟨fun t e => ((a _).1 ((h x).1 t e)).1, ((b _ _).1 (h x).2).1⟩, fun x => ⟨fun t e => ((a _).1 ((h x).1 t e)).2, ((b _ _).1 (h x).2).2⟩⟩,
      fun h x => ⟨fun t e => (a _).2 ⟨(h.1 x).1 t e, (h.2 x).1 t e⟩, (b _ _).2 ⟨(h.1 x).2, (h.2 x).2⟩⟩⟩

theorem part_twist {π : CF k} (u : π.f.Unitary) (x : ℝ) : IsUnitaryPart (satI {normTwist x π}) {π} := by
  obtain ⟨τ, par, -⟩ := single I u
  refine ⟨par.unitary, ?_⟩
  filter_upwards [(I.sums.satake _ _ τ par).1, LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {normTwist x π}] with v s s'
  obtain ⟨z, hz⟩ := I.sums.frobenius v
  have e := (I.sums.satake _ _ τ par).2 v z s hz
  have t := AutomorphicTensorProduct.sat_twAbs compatibilityPrerequisites_holds.inn π.2 (x : ℂ) (s _ (Multiset.mem_singleton_self _)) (s' _ (Multiset.mem_singleton_self _))
  rw [satI, Multiset.singleton_bind] at e
  rw [satI, satI, Multiset.singleton_bind, Multiset.singleton_bind]
  refine .trans ?_ (congrArg (Multiset.map _) t).symm
  rw [Multiset.map_map, Dict.cpow_neg_eq]
  refine (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun a ha => ?_)
  have q : 0 < RamanujanSelberg.q v ^ (-x) := Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _
  have n1 := Exists.norm_eig (τ z) (e.symm ▸ ha)
  show a = _ * a / (‖_ * a‖ : ℝ)
  rw [norm_mul, n1, mul_one, norm_real, Real.norm_of_nonneg q.le, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 q.ne')]

omit I in
theorem part_map {f g : CF k → CF k} (h : ∀ π ∈ B, IsUnitaryPart (satI {f π}) {g π}) : IsUnitaryPart (satI (B.map f)) (B.map g) := by
  refine ⟨Multiset.forall_mem_map_iff.2 fun π m => (h π m).1 _ (Multiset.mem_singleton_self _), ?_⟩
  filter_upwards [(eventually_all_finite B.finite_toSet).2 fun π m => (h π m).2] with v e
  rw [satI, satI, Multiset.bind_map, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π m => by simpa only [satI, Multiset.singleton_bind] using e π m

end Motivic

end MainClauses.ArithmeticGeometry.Name
