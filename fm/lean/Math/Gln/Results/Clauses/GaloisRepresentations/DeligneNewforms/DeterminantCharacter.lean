import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.Steps
import Gln.Results.Clauses.GaloisRepresentations.Artin.RootsOfUnity
import Gln.Reciprocity.LocalLanglands.Compatibility.LocalGlobal
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Deligne
open LocalLanglandsTheory AutomorphicRepresentationsGL
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob)

variable {D : Datum} {k : Fld} [NumberField k] {n : ℕ} {ρ : D.Z → LocalLanglandsTheory.Mat n}

theorem exists_base : ∃ D, Base D := by
  obtain ⟨D, h, -⟩ := Collection.Top.langlandsGroup.2.1
  exact ⟨D, compatibilityPrerequisites_holds, h, s_weil D, fun k => s_reps D k _, s_reps, fun k _ => lawsTranslation_holds compatibilityPrerequisites_holds D (s_weil D) k (h k _), s_circle, s_seg, s_bridge, s_chars, s_wt, s_factor⟩

theorem frobenius_roots (B : Base D) (R : D.IsRep (inc k) ρ) {v a p x σ} (u : D.Unr (inc k) ρ v a) (w : D.Weil (inc k) v p x σ (-1)) :
    a = (ρ (D.loc p x σ 1)).charpoly.roots := by
  have pw (m : ℕ) : D.Weil (inc k) v p x (σ ^ m) (-m) := by
    induction m with
    | zero => exact ⟨w.1, fun a => rfl, by simpa using WeilAux.deg_one⟩
    | succ m ih =>
      refine ⟨w.1, fun a => by rw [pow_succ, AlgEquiv.mul_apply, w.2.1, ih.2.1], ?_⟩
      have := WeilAux.deg_mul ih.2.2 w.2.2
      rwa [← pow_succ, ← neg_add, ← Nat.cast_succ] at this
  refine Artin.roots_unique _ _ _ fun m => ?_
  rw [← u p x _ m 1 (pw m)]
  congr 1
  induction m with
  | zero => rw [pow_zero, pow_zero, B.weil.one, R.one]
  | succ m ih =>
    have a := B.weil.inW k _ v p x _ _ (pw m)
    have b := B.weil.inW k _ v p x _ _ w
    rw [pow_succ, ih, ← R.mul _ _ (a.2 1) (b.2 1), ← B.weil.mul p x _ _ 1 1 a.1 b.1, mul_one, pow_succ]

theorem descend (B : Base D) {π : CF k} (hρ : IsAttachedParameter {π} D ρ) (t : ∀ τ, π.f.inf τ = Multiset.replicate π.rk 0) :
    ∃ r : Gal k →* LocalLanglandsTheory.Mat n, IsArtin r ∧ Tr.Over D r ρ := by
  have bk := ((B.bridge k).2 D).1
  obtain ⟨N, fd, hN⟩ := (B.lawsA k).artin _ ρ π hρ t
  have R := hρ.2.1
  have same : ∀ a b, D.H (inc k) a → D.gal b = D.gal a → ρ b = ρ a := fun a b ha e => by
    have e1 : D.gal (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
    have h1 : D.H (inc k) (a⁻¹ * b) := (bk _).2 (by rw [e1]; exact one_mem _)
    have := R.mul a _ ha h1
    rwa [mul_inv_cancel_left, hN _ h1 (by rw [e1]; exact one_mem _), mul_one] at this
  choose y hy using fun g : Gal k => D.onto (g : GQ)
  have hH : ∀ g, D.H (inc k) (y g) := fun g => (bk _).2 (by rw [hy]; exact g.2)
  exact ⟨⟨⟨fun g => ρ (y g), (same _ 1 (hH 1) (by rw [hy, map_one]; rfl)).symm.trans R.one⟩,
      fun a b => (same _ (y a * y b) (hH (a * b)) (by rw [map_mul, hy, hy, hy]; rfl)).symm.trans (R.mul _ _ (hH a) (hH b))⟩,
    ⟨fun g => R.unitary _ (hH g), N, fd, fun g hg => hN _ (hH g) (by rw [hy]; exact hg)⟩, fun z g e => same _ z (hH g) (e.trans (hy g).symm)⟩

theorem continuous_det (E : Type) [NormedField E] (n : ℕ) : Continuous fun M : Matrix (Fin n) (Fin n) E => M.det • (1 : Matrix (Fin 1) (Fin 1) E) := by
  have : IsTopologicalRing E := NonUnitalSeminormedRing.toIsTopologicalRing
  have : ContinuousMul E := NonUnitalSeminormedRing.toContinuousMul
  have d : Continuous fun M : Matrix (Fin n) (Fin n) E => M.det := Continuous.matrix_det (A := fun M : Matrix (Fin n) (Fin n) E => M) continuous_id
  exact continuous_matrix fun i j => d.mul continuous_const

omit [NumberField k] in
theorem isRep_det (R : D.IsRep (inc k) ρ) : D.IsRep (inc k) fun g => (ρ g).det • (1 : LocalLanglandsTheory.Mat 1) := by
  refine ⟨by simp [R.one], fun g h a b => by simp [R.mul g h a b, smul_smul, mul_comm], fun g a => ?_, (continuous_det ℂ n).comp_continuousOn R.cont⟩
  have := congrArg det (R.unitary g a)
  rw [det_mul, det_conjTranspose, det_one] at this
  rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, this, one_mul, one_smul]

theorem prod_exp (l : Multiset ℂ) (ζ : ℂ) : (l.map fun z => exp (z * ζ - conj z * conj ζ)).prod = exp (l.sum * ζ - conj l.sum * conj ζ) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, ← Complex.exp_add, map_add]
    congr 1
    ring

theorem det_infinity (B : Base D) {π : CF k} (a : IsAttachedParameter {π} D ρ) (t : ∀ τ, (π.f.inf τ).sum = 0) (x u) : (ρ (x⁻¹ * D.ι u * x)).det = 1 := by
  have H (u) : D.H (inc k) (x⁻¹ * D.ι u * x) := fun y => by simp [D.ι_gal]
  have pw (m : ℕ) : ρ (x⁻¹ * D.ι u * x) ^ m = ρ (x⁻¹ * D.ι (u ^ m) * x) := by
    induction m with
    | zero => simp [a.2.1.one]
    | succ m ih =>
      rw [pow_succ, ih, ← a.2.1.mul _ _ (H _) (H _), pow_succ, map_mul]
      congr 1
      group
  have e := (exp_log u.ne_zero).symm
  rw [det_eq_prod_roots_charpoly, ← Artin.roots_unique _ _ ((isobaricInfinityType₂ {π} (D.emb (inc k) x)).map fun z => exp (z * log u - conj z * conj (log u))) fun m => ?_,
    prod_exp, isobaricInfinityType₂, Multiset.singleton_bind, t]
  · simp
  rw [pw, (B.lawsA k).inf _ ρ _ a x (u ^ m) (m * log u) (by rw [Complex.exp_nat_mul, ← e, Units.val_pow_eq_pow_val]), Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
  rw [Function.comp_apply, ← Complex.exp_nat_mul, map_mul, map_natCast]
  congr 1
  ring

theorem s_order : St_order := fun k _ π u t => by
  obtain ⟨D, B⟩ := exists_base
  obtain ⟨ρ, a⟩ := (B.lawsA k).par {π} fun a m => Multiset.mem_singleton.1 m ▸ u
  obtain ⟨A, b⟩ := (B.lawsA k).aut 1 _ (isRep_det a.2.1)
  obtain ⟨χ, rfl⟩ : ∃ χ, A = {χ} := by
    have rk := (B.lawsA k).dim _ _ A b
    obtain ⟨χ, mem⟩ := Multiset.exists_mem_of_ne_zero (GlobalCorrespondence₂.rank_pos.1 (rk ▸ one_pos : 0 < AutomorphicTensorProduct.rank A))
    obtain ⟨A, rfl⟩ := Multiset.exists_cons_of_mem mem
    obtain rfl : A = 0 := by_contra fun c => by
      have h1 := GlobalCorrespondence₂.rank_pos.2 c
      have h2 : 0 < χ.rk := χ.2
      rw [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons] at rk
      rw [AutomorphicTensorProduct.rank] at h1
      omega
    exact ⟨χ, rfl⟩
  obtain ⟨r, h, o⟩ := descend B b fun τ => by
    have pE : BaseChangeAndInduction.pE {χ} τ = Multiset.replicate 1 (0, 0) := by
      obtain ⟨x, rfl⟩ := B.weil.embAll k (inc k) τ
      exact Arch.complex_parameter_eq_of_character_eq _ _ fun y => ((s_inner D B k _).2 _ _ b x y).symm.trans (by simp [chC, det_infinity B a t])
    have : χ.f.parameterAtEmbedding τ = Multiset.replicate χ.rk (0, 0) := Multiset.eq_replicate.2 ⟨ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter χ.f τ, fun b hb =>
      Multiset.eq_of_mem_replicate (n := 1) (by rw [← pE]; exact Multiset.mem_bind.2 ⟨χ, Multiset.mem_singleton_self _, hb⟩)⟩
    rw [Inf.inf_eq, this]
    simp [pz]
  obtain ⟨M, pos, hM⟩ := Artin.exponent k _ r h
  refine ⟨M, pos, a.2.2.mono fun v un => ?_⟩
  obtain ⟨p, x, σ, w⟩ := B.weil.ex k (inc k) v (-1)
  have := hM ⟨_, (((B.bridge k).2 D).1 _).1 ((B.weil.inW k _ v p x _ _ w).2 1)⟩
  rw [← o _ _ rfl] at this
  rw [frobenius_roots B a.2.1 un w, ← det_eq_prod_roots_charpoly]
  simpa [smul_pow] using congrFun (congrFun this 0) 0

end MainClauses.ArithmeticGeometry.Deligne
