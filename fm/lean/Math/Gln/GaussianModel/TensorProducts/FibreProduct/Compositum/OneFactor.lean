import Gln.GaussianModel.TensorProducts.FibreProduct.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.CubeEdges
import Gln.GaussianModel.AllRanks.ModeratePlaces.NumberFieldShtukas

noncomputable section
namespace GaussianTensorProducts.Product
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Grand Grand.Count Grand.Lower Grand.Toric FarHeightComposite FormsAsCovers FormsAsCovers.Graph FormsAsCovers.Graph.JointVariety
open Chow (of)

namespace Fibre
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem exists_shape (μ) : ∃ 𝓖 : Grand.Setting L n, ∀ s ∈ 𝓖.sights, ∃ H, s = second H ∨ s = first μ H := by
  classical
  obtain rank | two := (fieldRank_pos n).nat_succ_le.eq_or_lt'
  swap
  · obtain ⟨S, shape, low⟩ := Lower.exists_low (L := L) two μ
    obtain ⟨𝓗, rfl, -⟩ := low le_rfl Set.countable_empty
    exact ⟨𝓗, shape⟩
  obtain ⟨A, c, e, -⟩ := exists_small (matrices L) n
  obtain ⟨M, legs⟩ := Graph.exists_legs μ e
  obtain ⟨ζ, leg, even, h⟩ := exists_zeta L n
  have back : Test.realPartFourierTransform ζ.exponentFieldMirror.val = ζ := congrArg Exponent.val even
  have one := (low_empty L n).succ (s := second A) (legs.leg 0) (legs.finite 0) (legs.zero 0) ((h A).2.2 c e) even (by simp)
  have two := one.succ (s := first μ A) (ζ := ζ.exponentFieldMirror) (legs.leg 1) (legs.finite 1) (by simpa [FarHeightComposite.heights] using legs.apart 0 1 (by simp))
    (((h A).2.2 c e).imp fun D h => ⟨h.1, fun j => by simpa only [Scalars.comp_apply, map_nsmul, Operator.fmirror_apply, back] using h.2 j⟩)
    (by rw [even]) ((forall_mem_insert ..).2 ⟨(h A).1, by simp⟩)
  obtain ⟨𝓖, e, -⟩ := Low.exists_setting ((by omega : 0 + 1 + 1 = 2 * frank n) ▸ two) (Sht.tameData L n) ⟨_, .inl rfl, leg⟩ subset_rfl Set.countable_empty
  refine ⟨𝓖, fun s m => ⟨A, ?_⟩⟩
  simpa [e, or_comm] using m

variable (𝓖 : Grand.Setting L n)

theorem num_map {h : GL (Fin n) 𝔸} (lin : h ∈ linearGL n) (x) :
    𝓖.numbers.num (Chow.map (DistribSMul.toAddMonoidHom _ h) x) = 𝔸.absDet h ^ frank n * 𝓖.numbers.num x := by
  have large (S) := (Graph.exists_setting (L := L) (n := n) S Set.countable_empty).imp fun _ => And.left
  obtain ⟨𝓗, shape⟩ := exists_shape (L := L) (n := n) (Classical.arbitrary _)
  obtain ⟨c, -, e⟩ := proportional 𝓖 𝓗 large
  have := LinearMap.congr_fun (num_comap 𝓗 large shape lin) x
  simp only [Numbers.comap_num, e, LinearMap.smul_apply, smul_eq_mul] at this ⊢
  rw [this, mul_left_comm]

theorem num_edges {E : Type} [AddCommGroup E] {d : ℕ} {Y : Numbers E d} {e : Fin d → E} (h : 0 < Volume.vol Y (cube e)) : Y.num (∏ j, of (seg (e j))) ≠ 0 := by
  have sum : of (cube e) = ∑ j, of (seg (e j)) := Eq.trans (congrArg of (by ext; simp [cube])) (Chow.of_sum fun _ _ => isToric_seg _)
  have ne := (div_ne_zero_iff.1 h.ne').1
  rw [sum, Fintype.sum_pow, map_sum] at ne
  obtain ⟨f, -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
  rwa [← (Finite.injective_iff_bijective.1 fun a b same => by_contra fun k => ne ?_ : f.Bijective).prod_comp]
  rw [← mul_prod_erase _ _ (mem_univ b), ← mul_prod_erase _ _ (mem_erase.2 ⟨k, mem_univ a⟩), same, ← mul_assoc, ← sq,
    show of (seg (e (f b))) ^ 2 = 0 from Chow.of_posPart_sq _, zero_mul, map_zero]

theorem exists_fibre : ∃ (Z Z' : Val (Exponent n) → ℝ) (H : Fin (2 * (frank n - 1)) → Val (Exponent n) → ℝ), IsPolytope Z ∧ IsPolytope Z' ∧
    (∀ a, IsPolytope (H a)) ∧ (∀ c : Chain n, Z c.val = Real.log 2 * c.z ∧ Z' c.val = Real.log 2 * c.mirror.z) ∧
      (Place.numbers 𝓖).num (of Z * of Z' * ∏ a, of (H a)) ≠ 0 := by
  obtain ⟨e, ⟨i, a⟩, ⟨k, b⟩, pos⟩ := JointVariety.exists_cube 𝓖
  have m : k ∈ univ.erase i := mem_erase.2 ⟨fun same => by
    obtain ⟨H, c, x, -⟩ := exists_small (matrices L) n
    obtain ⟨D, p, h⟩ := (size_two H).2.2 c x
    rw [← b, same, a] at h
    have := h 1 D p.le
    rw [one_smul] at this
    exact p.not_ge (by simpa using this.ge.trans (InvertibleMatrixClass.size_iff_tilt.1 (size_two H).1 D p.le)), mem_univ _⟩
  let q := (equivFinOfCardEq (s := (univ.erase i).erase k) (n := 2 * (frank n - 1)) (by rw [card_erase_of_mem m]; simp; omega)).symm
  have log : Real.log 2 ≠ 0 := by positivity
  have rat (c : Chain n) := c.fieldAnomaly_rat (a := JointVariety.two n) (k := 2) (by simp [JointVariety.two])
  refine ⟨seg (-e i), seg (-e k), fun a => seg (-e (q a)), isPolytope_seg _, isPolytope_seg _, fun _ => isPolytope_seg _, fun c => ?_, ?_⟩
  · simp only [seg, map_neg, a, b, val_anomalyExponent, val_fmirror_anomalyExponent, rat, Chain.fieldMirror_anomaly, Chain.z, mul_div_cancel₀ _ log]; simp
  rw [q.prod_comp fun a => of (seg (-e a)), prod_coe_sort _ fun a => of (seg (-e a)), mul_assoc, mul_prod_erase _ (fun a => of (seg (-e a))) m,
    mul_prod_erase _ (fun a => of (seg (-e a))) (mem_univ i), Place.numbers, Numbers.comap_num, map_prod]
  convert num_edges pos using 3 with j
  rw [Chow.map_of _ (isToric_seg _)]; congr 1; ext; simp [seg]

end Fibre

attribute [local instance] ratField

def Single.of {L : Lin} [World L] [Arith L] {n : ℕ} [NeZero n] (𝓖 : Grand.Setting L n) : Single n where
  numbers := Place.numbers 𝓖
  signed := 𝓖.signed
  places := Place.seesChains (Value.hasChains 𝓖)
  act h Δ p := by
    simp only [← Chow.map_of _ (p _).toric, ← map_prod, Place.numbers, Numbers.comap_num, ← Fibre.num_map 𝓖 h.2, ← AlgHom.comp_apply, ← Chow.map_comp]
    exact congrArg (fun f => 𝓖.numbers.num (Chow.map f _)) (AddMonoidHom.ext (by simp))
  exceptional two := (𝓖.shtukas two).exceptional
  fibre := Fibre.exists_fibre 𝓖

end GaussianTensorProducts.Product
