import Gln.Motives.AbelianVarieties.BaseExistence.SelectedPrimes
import Gln.GaussianModel.Varieties.Pascal.Main
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.VanishingDepth

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open GaussianFoundations.Motives.GaloisCurveConstruction (Restricts SameField)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z : Flow}
variable {S : Splitting L} {Θ Θ' : Integers.Theta L} {N : Cover Θ (.prod GalQ)}

namespace Transfer

theorem exists_layer {U : Set GalQ} (h : U ∈ 𝓝 1) : ∃ n, ↑(layer n).fixingSubgroup ⊆ U := by
  obtain ⟨E, _, _, k⟩ := GalQ.exists_field h
  obtain ⟨n, f, e⟩ := (Fields.NumberFieldEmbedding.eventually_factors (algebraMap E Qbar)).exists
  have le : E ≤ layer n := fun x m => by
    have : ((f ⟨x, m⟩ : layer n) : Qbar) = x := RingHom.congr_fun e ⟨x, m⟩
    exact this ▸ (f ⟨x, m⟩).2
  exact ⟨n, fun σ m => k (IntermediateField.fixingSubgroup_le le m)⟩

theorem sub_mem {n p : ℕ} {𝔭 : Ideles.Place (layer n)} {F G : Gal(layer n/ℚ)} (f : Fields.IsFrob p 𝔭 F) (g : Fields.IsFrob p 𝔭 G) (x : 𝓞 (layer n)) :
    (F⁻¹ * G) • x - x ∈ 𝔭.asIdeal := by
  refine 𝔭.isPrime.mem_of_pow_mem p ?_
  have a := 𝔭.asIdeal.sub_mem (𝔭.asIdeal.sub_mem (g.sub_mem x) (f.sub_mem x)) (f.sub_mem ((F⁻¹ * G) • x - x))
  rw [smul_sub, ← mul_smul, mul_inv_cancel_left] at a
  convert a using 1
  ring

theorem mem_fixing {n p : ℕ} {𝔭 : Ideles.Place (layer n)} (prime : p.Prime) (u : inertia p ≤ (layer n).fixingSubgroup) {σ τ : GalQ}
    (f : Fields.IsFrob p 𝔭 (GalQ.res (layer n) σ)) (g : Fields.IsFrob p 𝔭 (GalQ.res (layer n) τ)) : σ⁻¹ * τ ∈ (layer n).fixingSubgroup := by
  have := 𝔭.isPrime
  obtain ⟨ρ, e, i⟩ := exists_inInertia_lift prime f.mem (sub_mem f g)
  rw [← GalQ.res_eq_one, map_mul, map_inv, ← e, GalQ.res_eq_one]
  exact (inertia_le (layer n).fixingSubgroup_isClosed).1 u ρ i

omit [Sheaves L] [Places L] in
theorem smul_inf {U V W : L.Div} {c : ℝ} (k : 0 ≤ c) (v : 0 ≤ V) (l : V ≤ U) (w : 0 ≤ W) (h : U ⊓ W = 0) : c • V ⊓ W = 0 := by
  have z : V ⊓ W = 0 := le_antisymm ((inf_le_inf_right W l).trans_eq h) (le_inf v w)
  rw [Fields.NumberFieldEmbedding.inf_eq_zero (smul_nonneg k v) w]
  simp [(Fields.NumberFieldEmbedding.inf_eq_zero v w).1 z]

omit [Sheaves L] [Places L] in
theorem exists_primes (D : PrimeDivisors L Nat.Primes) {p} {V : L.Div} (v : 0 ≤ V) (d : 0 < ddeg V) (l : V ≤ D.div p) :
    ∃ (D' : PrimeDivisors L Nat.Primes) (c : ℝ), 0 < c ∧ D'.div p = c • V := by
  classical
  have k := (inv_pos.2 d).le
  refine ⟨⟨fun q => if q = p then (ddeg V)⁻¹ • V else D.div q, fun q => ?_, fun q => ?_, fun {q r} ne => ?_⟩, _, inv_pos.2 d, if_pos rfl⟩
  · split_ifs
    exacts [smul_nonneg k v, D.div_nonneg q]
  · split_ifs
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ d.ne']
    · exact D.divisorDegree_div q
  · split_ifs with a b b
    · exact (ne (a.trans b.symm)).elim
    · exact smul_inf k v l (D.div_nonneg r) (D.div_inf (Ne.symm b))
    · exact (inf_comm _ _).trans (smul_inf k v l (D.div_nonneg q) (D.div_inf (Ne.symm a)))
    · exact D.div_inf ne

theorem ae_iff {D : PrimeDivisors L Nat.Primes} {p} {V : L.Div} {c : ℝ} (k : 0 < c) (v : 0 ≤ V) (e : D.div p = c • V) {Q : L.Place → Prop} :
    (∀ᵐ x ∂placesOver D p, Q x) ↔ ∀ᵐ x, 0 < order V x → Q x := by
  rw [Values.ae_placesOver]
  refine eventually_congr ((order_smul v k.le).mono fun x h => ?_)
  rw [PrimeDivisors.ord, e, h, mul_pos_iff_of_pos_left k]

theorem isClosed_res (n) (γ : Z →ₜ* GalQ) (T : Gal(layer n/ℚ) → Prop) : IsClosed {u | T (GalQ.res (layer n) (γ u))} :=
  (isClosed_discrete {g | T g}).preimage ((InfiniteGalois.restrictNormalHom_continuous (layer n)).comp γ.continuous)

end Transfer

theorem AtPrimes.trueFrobenius (h : AtPrimes S N.act.periods (Flow.snd GalQ)) (e : Θ.primes = S.toPrimeDivisors) : TrueFrobenius N := fun U nhd => by
  obtain ⟨n, sub⟩ := Transfer.exists_layer nhd
  refine Integers.likely_of_ae ((eventually_primes_iff.2 (eventually_inertia_le (layer n))).mono fun p un => ?_)
  obtain ⟨s, hs⟩ := (finite_over n p).exists_finset
  rw [e]
  filter_upwards [S.ae_exists hs, Integers.ae_order_pos S.toPrimeDivisors p,
    (Integers.placesOver_ac S.toPrimeDivisors p).ae_le (ae_all_iff.2 fun 𝔭 : s => h p n 𝔭 ((hs _).1 𝔭.2))] with v ⟨𝔭, o⟩ pos all
  have m := (hs _).1 𝔭.2
  have := 𝔭.1.isPrime
  obtain ⟨φ, f⟩ := GaussianVarieties.Pascal.exists_frob p.2 m
  obtain ⟨σ, res, frob⟩ := exists_isFrobenius_lift p.2 m f.sub_mem
  exact ⟨σ, frob, fun u a b => sub (Transfer.mem_fixing p.2 un (res ▸ f) (all 𝔭 (o ▸ pos) u a b))⟩

theorem AtPrimes.realise [Integers.Large L] (h : AtPrimes S N.act.periods (Flow.snd GalQ)) {K : Cover Θ Z} {q} (r : Restricts K N q) (same : SameField Θ Θ')
    (R : Realisation (same.cover K) L') : AtPrimes (S.map R.ext) (fun v => R.curve.stab v) ((Flow.snd GalQ).comp q.hom) := fun p n 𝔭 m => by
  obtain ⟨D, c, k, e⟩ := Transfer.exists_primes S.toPrimeDivisors (S.part_nonneg n 𝔭) (S.divisorDegree_part_pos n 𝔭) (part_le_div S m)
  have part : (S.map R.ext).part n 𝔭 = R.ext.weak.div (S.part n 𝔭) := rfl
  have e' : (R.ext.weak.primes D).div p = c • (S.map R.ext).part n 𝔭 := by rw [part, WeakExt.primes_div, e, map_smul]
  have old : ∀ᵐ v ∂placesOver D p, ∀ u ∈ (same.cover K).act.periods v, Z.pos u = Real.log p →
      u ∈ {u | Fields.IsFrob p 𝔭 (GalQ.res (layer n) (((Flow.snd GalQ).comp q.hom) u))} :=
    (Transfer.ae_iff k (S.part_nonneg n 𝔭) e).2 ((h p n 𝔭 m).mono fun v h pos u a b => h pos _ (r.period a) ((q.pos_hom u).trans b))
  exact (Transfer.ae_iff k ((S.map R.ext).part_nonneg n 𝔭) e').1 (GaloisCurveConstruction.ae_stab R _ (Transfer.isClosed_res n _ _) old)

end AbelianMotives.BaseExistence₄
