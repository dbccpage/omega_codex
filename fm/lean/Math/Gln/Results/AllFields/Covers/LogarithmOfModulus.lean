import Gln.Results.AllFields.Covers.Steps
import Gln.Results.AllFields.Covers.DirectSums
import Gln.Results.AllFields.Covers.UnitaryUpToTwist
import Gln.Reciprocity.LocalLanglands.WeilGroups.FrobeniusElements

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open Transfer (Grp)
open MainClauses.ArithmeticGeometry.Param (Iso)

theorem iso_blocks {D : Datum} {k : Fld} [NumberField k] {n s : ℕ} {d : Fin s → ℕ} (S : IsobaricReciprocityDirectSums.Split ℂ n d) {pos : D.Z → ℝ} {x : Fin s → ℝ} {r : ∀ i, Param.Rep D k (d i)} {ρ : Rep D k n}
    (h : ∀ (z : Grp D k) i, (ρ z).val * S.s i = S.s i * (exp (x i * pos z : ℝ) • (r i z).val)) : Iso (mat ρ) (blocks pos x r) :=
  iso_split S (M := fun i z => exp (x i * pos z : ℝ) • Param.mat (r i) z) fun z i => by
    by_cases m : z ∈ (Gal k).comap D.gal
    · rw [mat, Param.mat, dite_eq_left m, dite_eq_left m]
      exact h ⟨z, m⟩ i
    · rw [mat, Param.mat, dite_eq_right m, dite_eq_right m, smul_zero, Matrix.zero_mul, Matrix.mul_zero]

theorem s_pos : St_pos := by
  rintro D B ⟨G, _, _, _, _, _, _, f, hw, hι, hj⟩
  let pos (z : D.Z) : ℝ := (f z).1.toAdd
  have add (g h) : pos (g * h) = pos g + pos h := congrArg (fun a : Multiplicative ℝ × G => a.1.toAdd) (map_mul f g h)
  have cont : Continuous pos := continuous_toAdd.comp f.continuous.fst
  have conjugation₂ (x z) : pos (x⁻¹ * z * x) = pos z := by
    have : pos x⁻¹ = -pos x := congrArg (fun a : Multiplicative ℝ × G => a.1.toAdd) (map_inv f x)
    rw [add, add, this]
    ring
  have frob (k : Fld) [NumberField k] (v p x σ c) (m : ℤ) (w : D.Weil (inc k) v p x σ m) : pos (D.loc p x σ c) = m * Real.log (RamanujanSelberg.q v) := by
    obtain ⟨e, he⟩ := WeilAux.absNorm_eq v p.2 ((w.1 _).2 (by rw [map_natCast]; exact (B.weil.max p x).2))
    have a : Deg (D.prime p x) ((p : ℕ) ^ e) σ m := he ▸ w.2.2
    refine (conjugation₂ ..).trans ((hw p _ _ c (WeilAux.deg_conj _ (WeilAux.deg_of_pow a))).trans ?_)
    rw [show RamanujanSelberg.q v = (Ideal.absNorm v.asIdeal : ℝ) from rfl, he, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  refine ⟨pos, add, cont, fun k _ p x c y σ h => ?_, frob, fun x y g => ?_, fun k _ n ρ ss => ?_, fun k _ n s d x r e => ?_⟩
  · have W := weil.phi (PolarisedDeformation.pt k _ (B.weil.max p x).1)
    have q : GaloisComparison.qq k (D.prime p x) = Ideal.absNorm (PolarisedDeformation.pt k _ (B.weil.max p x).1).v.asIdeal := W.2.2.2
    have q1 : 1 < GaloisComparison.qq k (D.prime p x) := W.2.2.1
    have q' : RamanujanSelberg.q (F := k) (PolarisedDeformation.pt k _ (B.weil.max p x).1).v = GaloisComparison.qq k (D.prime p x) := congrArg Nat.cast q.symm
    rw [frob k _ p x σ c _ (Transfer.Global.weilAt B h), q', nrm, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (by omega)), ofReal_mul, natCast_log, ofReal_intCast]
    congr 1
    ring
  · rw [conjugation₂]
    cases g with
    | none =>
      have : pos D.j = 0 := hj
      simp [realWeilModulus, this]
    | some u =>
      have : pos (D.ι u) = Real.log (‖(u : ℂ)‖ ^ 2) := hι u
      show exp (y * pos (D.ι u) : ℝ) = chC 0 y u
      rw [this, chC, zpow_zero, one_mul, cpow_def_of_ne_zero (ofReal_ne_zero.2 (norm_ne_zero_iff.2 u.ne_zero)), ← ofReal_log (norm_nonneg _), Real.log_pow]
      congr 1
      push_cast
      ring
  · let c (t : ℝ) : D.Z := f.symm (.ofAdd t, 1)
    have cc : Continuous c := f.symm.continuous.comp (continuous_ofAdd.prodMk continuous_const)
    have op : IsOpen ((Gal k).comap D.gal : Set D.Z) := (Set.ext (Transfer.Global.mem B) : {g | D.H (inc k) g} = _) ▸ B.weil.isOpen k (inc k)
    have cl := Subgroup.isClosed_of_isOpen _ op
    have mem (t) : c t ∈ (Gal k).comap D.gal := Set.eq_univ_iff_forall.1 ((IsClopen.preimage ⟨cl, op⟩ cc).eq_univ
      ⟨0, Set.mem_preimage.2 (Set.mem_of_eq_of_mem (x := c 0) (y := 1) (map_one f.symm) (one_mem ((Gal k).comap D.gal)))⟩) t
    have cpt : IsCompact {z : Grp D k | pos z = 0} := by
      have a : IsCompact (f.toHomeomorph ⁻¹' ({1} ×ˢ Set.univ)) := f.toHomeomorph.isCompact_preimage.2 (isCompact_singleton.prod isCompact_univ)
      convert cl.isClosedEmbedding_subtypeVal.isCompact_preimage a using 1
      exact Set.ext fun z => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
    obtain ⟨s, d, S, τ, rep, irr⟩ := IsobaricReciprocityDirectSums.st_decompose _ ℂ n _ ss
    have ct (i) : Continuous fun z => (τ i z).val := (continuous_sandwich (S.p i) (S.s i) (Units.continuous_val.comp ρ.continuous)).congr
      fun z => (congrArg (· * S.s i) (rep z i).1).trans (by rw [Matrix.mul_assoc, S.one, Matrix.mul_one])
    choose x g r i e using fun i => unitary_twist (pos := fun z : Grp D k => pos z) (fun a b => add a b) (cont.comp continuous_subtype_val) cpt (c := fun t => ⟨c t, mem t⟩)
      (fun a b => Subtype.ext (by
        show f.symm (.ofAdd (a + b), 1) = f.symm (.ofAdd a, 1) * f.symm (.ofAdd b, 1)
        rw [← map_mul, Prod.mk_mul_mk, mul_one, ofAdd_add])) (cc.subtype_mk _)
      (fun t z => Subtype.ext (f.injective (by
        show f (c t * z) = f (z * c t)
        rw [map_mul, map_mul, f.apply_symm_apply]
        exact Prod.ext (mul_comm _ _) ((one_mul _).trans (mul_one _).symm))))
      (fun t => congrArg (fun a : Multiplicative ℝ × G => a.1.toAdd) (f.apply_symm_apply _)) (irr i) (ct i)
    refine ⟨s, d, x, r, i, (IsobaricReciprocityDirectSums.st_semisimple _ ℂ n s d S _ τ rep irr).2, iso_blocks (rebase S g) fun z i => ?_⟩
    show (ρ z).val * (S.s i * (g i)⁻¹.val) = S.s i * (g i)⁻¹.val * _
    rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact congrArg (· * _) (rep z i).2
  · let T (i) : Grp D k →* LocalLanglandsTheory.Mat (d i) := ⟨⟨fun z => exp (x i * pos z : ℝ) • (r i z).val, by
        have : pos (1 : Grp D k) = 0 := congrArg (fun a : Multiplicative ℝ × G => a.1.toAdd) (map_one f)
        rw [this, map_one]
        simp⟩, fun a b => by
      show exp (x i * pos (a * b) : ℝ) • (r i (a * b)).val = (exp (x i * pos a : ℝ) • (r i a).val) * (exp (x i * pos b : ℝ) • (r i b).val)
      rw [smul_mul_smul_comm, add, mul_add, ofReal_add, exp_add, map_mul]
      rfl⟩
    have ct (i) : Continuous (T i) := continuous_twist (cont.comp continuous_subtype_val) (x i) (continuous_subtype_val.comp (r i).continuous)
    obtain ⟨S, τ, rep⟩ := IsobaricReciprocityDirectSums.st_assemble _ ℂ n s d (fun i => (T i).toHomUnits) e
    exact ⟨⟨τ, continuous_of_val ((continuous_sum fun i => continuous_sandwich (S.s i) (S.p i) (ct i)).congr
      fun z => (IsobaricReciprocityDirectSums.SemiBrauer.eq_sum S.p S.s S.sum fun i => (rep z i).2).symm)⟩, iso_blocks S fun z i => (rep z i).2⟩

end MainClauses.ArithmeticGeometry.AllSums
