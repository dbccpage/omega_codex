import Gln.Results.AllFields.Purity.Basic
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.ArithmeticRepresentations
import Gln.Results.Clauses.IntegralRepresentations.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Matrix Filter Polynomial

namespace MainClauses.ArithmeticGeometry.Purity
open Model (Geometric)
open IntegralRep (Rep IsWeilInteger Iso iso_charpoly)
open IntegralRep.AdicJordanHolder Basic WeightMonodromyEveryPrime.Arith

namespace Piece
variable {F : Type} [Field F] [NumberField F] {ℓ r d e w : ℕ} [Fact ℓ.Prime] {ρ : Rep F ℓ r} {U : Rep F ℓ d} {T : Rep F ℓ e}

theorem norm_eq {q : ℕ} {z : PadicAlgCl ℓ} (h : IsWeilInteger q w z) (ι : PadicAlgCl ℓ →+* ℂ) : ‖ι z‖ = (q : ℝ) ^ ((w : ℝ) / 2) :=
  h.2 _ ((mem_aroots_iff ι h.1.tower_top).2 ⟨ι, rfl⟩)

omit [NumberField F] in
theorem charpoly_eq (h : T.IsIso U) (g) : (T.mat g).charpoly = (U.mat g).charpoly := ((iso_charpoly _ _ _ _ T.mat U.mat h).2.1 g).1

theorem isIso (h : T.IsConstituent U) (irr : U.IsIrreducible) : T.IsIso U := by
  obtain ⟨c⟩ := (seriesFacts F ℓ).series U
  obtain ⟨i, a⟩ := ((seriesFacts F ℓ).constituent U c T).1 h
  obtain ⟨_, b⟩ := series_unique IntegralRep.flag_charpoly IntegralRep.split_unique c (fun _ : Unit => U) (fun _ => irr) fun _ => by simp
  exact iso_trans a (b i)

theorem hasWeight (h : U.IsPiece ρ w) : ρ.HasWeight U w := fun v g good frob z root => by
  obtain ⟨c⟩ := (seriesFacts F ℓ).series U
  rw [mem_roots (charpoly_monic _).ne_zero, ((seriesFacts F ℓ).charpoly U c g).1, isRoot_prod] at root
  obtain ⟨i, -, root⟩ := root
  exact (h _ _ (constituent_of_iso iso_charpoly c (i := i) ⟨.refl .., fun _ _ => rfl⟩)).2 v g good frob z ((mem_roots (charpoly_monic _).ne_zero).2 root)

end Piece

open Piece

theorem st_arithmetic : St_arithmetic := by
  intro F _ _ ℓ r d _ ρ U w int con wt
  have M := IntegralRep.main F ℓ
  obtain ⟨c⟩ := M.basics.series ρ
  obtain ⟨_, pure⟩ := M.purity r ρ int c
  obtain ⟨E, _, P, eq⟩ := pure.field
  obtain ⟨i, iso⟩ := (M.basics.constituent ρ c U).1 con
  have fin := eventually_cofinite.1 ((eventually_cofinite.2 (M.basics.good ρ)).and U.unramified)
  have good (v) (out : v ∉ fin.toFinset) := not_not.1 (mt fin.mem_toFinset.2 out)
  have poly (v) (out : v ∉ fin.toFinset) (g) (frob : IntegralRep.IsFrobenius v g) : (U.mat g).charpoly = ((P i v).map (algebraMap (𝓞 E) E)).map E.subtype := by
    rw [charpoly_eq iso, (eq i).1 v g (good v out).1 frob, Polynomial.map_map]
  refine ⟨E, _, ‹_›, E.subtype, fin.toFinset, fun v => (P i v).map (algebraMap (𝓞 E) E), fun v out 𝔓 max lies =>
    ⟨fun g m => dual_eq_one ((good v out).2 𝔓 ⟨max.isPrime, lies⟩ g m), fun g acts => (charpoly_dual_inv _ g).trans (poly v out g ⟨𝔓, ⟨max.isPrime, lies⟩, acts⟩)⟩,
    fun v _ n => by rw [coeff_map]; exact RingOfIntegers.isIntegral_coe _, fun v out e α root => ?_⟩
  obtain ⟨ι⟩ := Etale.nonempty_ringEquiv ℓ
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨γ, ext⟩ := ReciprocityAllWeights.GaloisConjugates.extension E (ι.toRingHom.comp E.subtype) e
  obtain ⟨g, frob⟩ := M.basics.frobenius v
  obtain ⟨z, rfl⟩ := (ι.trans γ).surjective α
  rw [show e = (ι.trans γ).toRingHom.comp E.subtype from RingHom.ext fun x => (ext x).symm, ← Polynomial.map_map, ← poly v out g frob] at root
  exact norm_eq (wt v g (good v out).1 frob z ((mem_roots (charpoly_monic _).ne_zero).2 ((WeightMonodromyEveryPrime.Arith.mem_roots_map (ι.trans γ).toRingHom).1 root))) (ι.trans γ).toRingHom

theorem st_semisimplify : SemisimplificationExists := by
  intro F _ _ ℓ r _ ρ c
  have poly (g) := (series_charpoly IntegralRep.flag_charpoly c g).1
  have size : ∑ i, c.dim i = r := by
    simpa [natDegree_prod_of_monic _ _ fun i _ => charpoly_monic ((c.factor i).mat 1)] using (congrArg natDegree (poly 1)).symm
  obtain ⟨D, τ, e⟩ := IsobaricReciprocityDirectSums.st_assemble _ _ r c.r c.dim (fun i => (c.factor i).toHom.toMonoidHom) size
  have val (g) : (τ g).val = ∑ i, D.s i * (c.factor i).mat g * D.p i := by
    rw [← Matrix.mul_one (τ g).val, ← D.sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Matrix.mul_assoc ..).symm.trans (congrArg (· * D.p i) (e g i).2)
  have one (g) (h : ρ.toHom g = 1) : τ g = 1 := Units.ext (by
    simp only [val, (toHom_eq_one _ g).1 (factor_eq_one c g h _), Matrix.mul_one, D.sum, Units.val_one])
  refine ⟨⟨⟨τ, continuous_of_val ?_⟩, ρ.unramified.mono fun _ u 𝔓 o g m => one g (u 𝔓 o g m)⟩, (IsobaricReciprocityDirectSums.st_semisimple _ _ r _ _ D τ _ e c.irreducible).1,
    fun g => (((IsobaricReciprocityDirectSums.st_charpoly _ r _ _ D).2 _ _ (e g)).1).trans (poly g).symm, poly, one, (geometric_split e).2⟩
  rw [funext val]
  exact continuous_finsetSum _ fun i _ => (continuous_const.matrix_mul (c.factor i).hom.continuous).matrix_mul continuous_const

theorem st_piece : St_piece := by
  intro F _ _ ℓ r d _ ρ U int
  have M := IntegralRep.main F ℓ
  refine ⟨fun con => ?_, fun w piece => ⟨fun ι => ?_, fun k => ?_⟩⟩
  · obtain ⟨c⟩ := M.basics.series ρ
    obtain ⟨w, pure⟩ := M.purity r ρ int c
    obtain ⟨i, iso⟩ := (M.basics.constituent ρ c U).1 con
    refine ⟨w i, fun e T h => ?_⟩
    have iso : T.IsIso (c.factor i) := iso_trans (isIso h con.1) iso
    exact ⟨(M.basics.constituent ρ c T).2 ⟨i, iso⟩, fun v g => charpoly_eq iso g ▸ pure.weight i v g⟩
  · have := IntegralRep.BPlaces.infinite (K := F)
    refine ((eventually_cofinite.2 (M.basics.good ρ)).mono fun v good 𝔓 max lies g acts α root => ?_).frequently
    rw [charpoly_dual_inv] at root
    exact (congrArg (· ^ 2) (norm_eq (hasWeight piece v g good ⟨𝔓, ⟨max.isPrime, lies⟩, acts⟩ α ((mem_roots (charpoly_monic _).ne_zero).2 root)) ι.toRingHom)).trans
      (by rw [← Variety.sq_rpow, Int.cast_natCast]; rfl)
  · rw [geometric_dual_iff, and_self]
    refine k.elim (geometric_of_constituents U · fun e T h => ?_) (geometric_rep U).2
    obtain ⟨E, _, _, j, S, P, frob, int, size⟩ := st_arithmetic F ℓ r e ρ T w int (piece e T h).1 (piece e T h).2
    exact geometric_dual_iff.1 ((geometric_dual_rep T).2 (GlobalDeRham.arithmeticRepresentationsAreDeRham F E ℓ j w e _ S P (continuous_dual T.toHom.continuous) frob int size
      (Dict.isSemisimple_dual (isSemisimple_of_isIrreducible h.1))))

end MainClauses.ArithmeticGeometry.Purity
