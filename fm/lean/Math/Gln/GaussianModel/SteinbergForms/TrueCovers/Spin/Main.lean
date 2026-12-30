import Gln.GaussianModel.SteinbergForms.TrueCovers.Spin.FrobeniusDensity
import Gln.GaussianModel.SteinbergForms.TrueCovers.Spin.TrivialZeros
import Gln.GaussianModel.SteinbergForms.Automorphic.Consequences
import Gln.GaussianModel.FiniteCovers.Assembly.StageGroups
import Gln.GaussianModel.FiniteCovers.CuspForms.Main
import Gln.GaussianModel.QuaternionForms.LocalFactors.MotiveExtensions

noncomputable section
namespace SteinbergForms.Actual
open GaussianFoundations GaussianFoundations.Integers Filter Topology Finset LanglandsGroupTheory SteinbergForms.Statement ComplexConjugate
open GaussianFoundations.Ideles (Place pnorm)
open GaussianFoundations.Zeros.LFun (loc)
open SteinbergRankThree.Analysis.Image (charSpan)
open Maass.Legs (primesAbove eventually_primesAbove)
open Automorphic (IsChar)
open Analysis (sums Virtual Geometry)
open LanglandsGroupTheory.Forms (powerSum)
variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {F D : Type} [Field F] [NumberField F] {Λ : Labels N F}
  {φ : Λ.group → ℂ} {m : ℕ} {α : Place F → Multiset ℂ}

theorem Short.ind {H : Subgroup Z} (o : IsOpen (H : Set Z)) {f : H → ℂ} (h : Short m f) : Short m (Automorphic.ind f) := fun j g c => by
  classical
  have := Automorphic.Curve.finite_cosets o
  have := Fintype.ofFinite (Z ⧸ H)
  suffices ∀ x : Z, (fun q => if k : x⁻¹ * (g * j q) * x ∈ H then f ⟨_, k⟩ else 0) ∈ low m by
    convert sum_mem fun (c : Z ⧸ H) (_ : c ∈ univ) => this c.out
    rw [Automorphic.ind, finsum_eq_sum_of_fintype, Finset.sum_apply]
  intro x
  let i : QuaternionForms.S3 →* Z := .mk' (x⁻¹ * j · * x) (by simp [mul_assoc])
  have k : Continuous i := (j.2.const_mul _).mul_const _
  have mem (q) : i q ∈ H := (IsClopen.eq_univ (.preimage ⟨H.isClosed_of_isOpen o, o⟩ k) ⟨1, by simp⟩).ge trivial
  simp only [fun q => show x⁻¹ * (g * j q) * x = x⁻¹ * g * x * i q by simp [i, mul_assoc], mul_mem_cancel_right (mem _)]
  split_ifs with a
  exacts [h ⟨i.codRestrict H mem, k.subtype_mk _⟩ ⟨_, a⟩ fun q => Subtype.ext (show x⁻¹ * g * x * i q = i q * (x⁻¹ * g * x) by simp [i, mul_assoc, (c q).left_comm]), zero_mem _]

theorem exists_hasSum_local_terms (h : Equipped L) (abs : IsAbsolute N) (mem : φ ∈ charSpan _) (short : Short m φ) : ∀ᶠ S : Finset Nat.Primes in atTop,
    ∃ A ∈ quiet (-m / 2), ∀ s : ℂ, 1 < s.re → HasSum (fun p => if p ∈ S then 0 else loc (Automorphic.ind φ <| LanglandsGroupTheory.frob N p ^ ·) p s) (A s) := by
  obtain ⟨_, _, _, _, S, -, mor, -⟩ := FiniteCoverTheory.Join.exists_stage h abs
  have := S.ground.large
  obtain ⟨K, _, α, _, h⟩ := QuaternionForms.exists_presentsCover S.Θ.cover
  have := h.integral
  obtain ⟨X, _, k⟩ := h.exists_extension S.E.toCover
  obtain ⟨P, all⟩ := exists_good k (h.hypothesis S.ground.mainTheorems) m
  replace all (ρ : Zeros.URep Z) : ρ.char ∈ good P (LanglandsGroupTheory.frob N) := ⟨fun p => ⟨((all ρ).1 p).1, _, fun _ => ρ.norm_char_le _⟩, by
    filter_upwards [(all ρ).2, Analysis.eventually_outside (mor.frobenius (FiniteCoverTheory.Infinity.toUnitary ρ) Motives.Local.noSmall_unitary)] with T ⟨A, q, e⟩ c
    refine ⟨A, q, fun s l => (e s l).congr_fun fun p => ite_congr rfl (fun _ => rfl) fun n => congrArg (loc · p s) (funext fun j => ?_)⟩
    obtain ⟨g, c⟩ := c p n _ _ (isFrobenius_frob _ p) (isFrobenius_frob _ p)
    replace c : ρ.hom (LanglandsGroupTheory.frob S.E.toCover p) = ρ.hom _ := congrArg Subtype.val c
    refine .trans ?_ (congrArg Matrix.trace (by rw [map_pow, map_pow, c]) : ρ.char ((g * LanglandsGroupTheory.frob N p * g⁻¹) ^ j) = _)
    rw [conj_pow, ← Zeros.URep.char, ρ.char_comm, inv_mul_cancel_left]⟩
  have := Automorphic.Curve.finite_cosets Λ.isOpen
  let I : (Λ.group → ℂ) →ₗ[ℂ] Z → ℂ := ⟨⟨Automorphic.ind, fun _ _ => funext fun _ =>
    .trans (finsum_congr fun _ => by split <;> simp) (finsum_add_distrib (Set.toFinite _) (Set.toFinite _))⟩, fun c _ => funext fun _ =>
      .trans (finsum_congr fun _ => by split <;> simp) (smul_finsum c _).symm⟩
  have : charSpan _ ≤ (good P (LanglandsGroupTheory.frob N)).comap I := Submodule.span_le.2 fun f (c : ∃ d, IsChar d f) =>
    Automorphic.Curve.char_induction (P := fun _ f => f ∈ Submodule.comap I _) c.choose_spec (zero_mem _) (fun _ _ => add_mem) fun ρ c u irr => by
      obtain ⟨σ, τ, -, e, -⟩ := Automorphic.Curve.exists_untwisted Λ.isOpen ρ c u irr
      exact (congrArg (· ∈ good P _) (funext e)).mpr (good_shift (isFrobenius_frob N · |>.pos) τ (all σ))
  simpa only [(P _).short (f := I φ) (short.ind Λ.isOpen), loc_zero] using! (this mem).2

structure HasSums (φ : Λ.group → ℂ) (α : Place F → Multiset ℂ) : Prop where
  mem : φ ∈ charSpan _
  eq : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → ∀ k : ℕ+, φ (u ^ (k : ℕ)) = sums α v k

theorem exists_sums (Λ : Labels N F) (abs : IsAbsolute N) (h : Virtual Θ α) : ∃ φ : Λ.group → ℂ, HasSums φ α := by
  refine (Submodule.span_induction (p := fun g _ => ∃ φ ∈ charSpan _, ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → ∀ k : ℕ+, φ (u ^ (k : ℕ)) = g v k) ?_ ⟨0, by simp⟩
    (fun _ _ _ _ ⟨_, a, e⟩ ⟨_, b, k⟩ => ⟨_, add_mem a b, (e.and k).mono (by simp +contextual)⟩)
    (fun c _ _ ⟨_, a, e⟩ => ⟨_, Submodule.smul_mem _ c a, e.mono (by simp +contextual)⟩) h.mem_span).imp fun _ h => ⟨h.1, h.2⟩
  rintro g ⟨β, r, e⟩
  obtain ⟨a, ⟨d, f, c, val⟩, k⟩ := LanglandsGroupTheory.Forms.represents_iff.1 ((r.absolute abs).2 Λ)
  exact ⟨f, Submodule.subset_span ⟨d, c⟩, (e.and k).mono fun v e u frob j => by rw [val, e.1, e.2 u frob]; rfl⟩

theorem HasSums.factor (h : HasSums φ α) (unit : Analysis.IsUnitary α) : ∀ᶠ p : Nat.Primes in cofinite, ∀ s : ℂ, 0 < s.re →
    Complex.exp (loc (Automorphic.ind φ <| LanglandsGroupTheory.frob N p ^ ·) p s) = ∏ v ∈ primesAbove F p, ((α v).map fun z => (1 - z * (pnorm v : ℂ) ^ (-s))⁻¹).prod := by
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  filter_upwards [Λ.cycles, eventually_primesAbove.2 h.eq, eventually_primesAbove.2 unit.choose_spec] with p cycles eq unit s l
  have fr := isFrobenius_frob N p
  generalize LanglandsGroupTheory.frob N p = θ at fr
  obtain ⟨g, bij, u⟩ := cycles θ fr
  choose u val cls using u
  have pow v : ((g v)⁻¹ * θ * g v) ^ primeDegree v.1 = u v := by simpa [val] using conj_pow (a := (g v)⁻¹) (b := θ)
  replace eq (v : primesAbove F p) := eq v v.2 (u v) ⟨cls v, p, _, v.2, by simpa using fr.conj (g v)⁻¹, (pow v).symm⟩
  choose t sum prod using fun v => LanglandsGroupTheory.Forms.exists_roots (primeDegree_pos v) (α v)
  trans FiniteCoverTheory.Completion.factor (∑ v ∈ primesAbove F p, t v) p s
  · rw [FiniteCoverTheory.Completion.factor_eq_exp p (fun x i => ?_) l]
    · refine congrArg _ (tsum_congr fun j => congrArg (· / _ * _) (.trans ?_ (map_sum (AddMonoidHom.mk' (powerSum · j) (LanglandsGroupTheory.Forms.powerSum_add · · j)) t _).symm))
      beta_reduce
      rw [Automorphic.Tower.Cycles.ind_eq (π := .id Z) ⟨g, fun _ => rfl, bij⟩ Function.surjective_id (fun _ => primeDegree_pos _) pow
        (by rintro w _ rfl; exact ⟨w.2, rfl⟩) (fun _ _ => by rw [(coefficient_of_charSpan h.mem).2, inv_mul_cancel_left]) (j := j) (u := θ ^ (j : ℕ)) (.refl _),
        ← (primesAbove F p).sum_coe_sort]
      refine sum_congr rfl fun v _ => .trans ?_ (sum v j).symm
      exact ite_congr rfl (fun d => congrArg _ (eq v ⟨j / _, Nat.div_pos (Nat.le_of_dvd j.2 d) (primeDegree_pos _)⟩)) fun _ => rfl
    obtain rfl | n := eq_or_ne x 0; simp
    obtain ⟨v, a, i⟩ := Multiset.mem_sum.1 i
    obtain ⟨z, b, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((prod v x⁻¹).symm.trans (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨x, i, by simp [n]⟩))))
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (primeDegree_pos v).ne').1 (by simpa [(unit v a).2 z b] using congrArg norm (sub_eq_zero.1 e))).le
  rw [FiniteCoverTheory.Completion.factor, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  refine prod_congr rfl fun v a => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.prod_map_inv, Multiset.prod_map_inv, pnorm_eq_pow a, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  exact congrArg _ (prod v _)

variable [DivisionRing D] [Algebra F D] {f : Eigenform (m + 1) F D} (geometry : Geometry)
include geometry

theorem exists_not_short_norm_eq (Λ : Labels N F) (h : Equipped L) (abs : IsAbsolute N) (a : Admissible (m + 1) F D) (st : f.IsSteinberg) (r : f.Ramanujan) :
    ∃ φ ∈ charSpan _, ¬Short m φ ∧ ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → ‖φ u‖ = ‖∑ i, f.α v i‖ := by
  classical
  obtain ⟨χ, zeros⟩ := exists_zeros a f st r
  have virt := geometry.virtual Θ h (.tensor (.character χ) (.form a st r))
  have (z : ℂ) (s) : LanglandsGroupTheory.Statement.tensor {z} s = s.map (z * ·) := by simp [LanglandsGroupTheory.Statement.tensor, SProd.sprod, Multiset.product]
  simp only [this, Eigenform.satake, Multiset.map_map] at virt
  obtain ⟨φ, k⟩ := exists_sums Λ abs virt
  refine ⟨φ, k.mem, fun short => ?_, (k.eq.and (Analysis.Standard.eventually_charAt χ)).mono fun v e u frob => by
    simpa [sums, powerSum, ← mul_sum, Analysis.Standard.norm_charAt e.2, -Fin.univ_val_map] using congrArg norm (e.1 u frob 1)⟩
  have lim : Tendsto (Finset.biUnion · (primesAbove F)) atTop atTop := Monotone.tendsto_atTop_finset (fun _ _ => biUnion_subset_biUnion_of_subset_left _) fun v =>
    have ⟨p, i⟩ := Maass.Legs.exists_mem_primesAbove v; ⟨{p}, by rwa [singleton_biUnion]⟩
  obtain ⟨S, ⟨M, d, prod, zeros⟩, ⟨A, q, sum⟩, factor⟩ :=
    ((lim.eventually zeros).and ((exists_hasSum_local_terms h abs k.mem short).and (Analysis.eventually_outside (k.factor virt.unitary)))).exists
  refine zeros (eventually_ne_zero_of_mem_logFiniteOnLine d (τ := 1) (fun s l => (FiniteCoverTheory.Forms.hasProd_above ((hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S.biUnion (primesAbove F)})
    (f := fun v => ∏ i, (1 - SteinbergRankThree.Statement.charAt v χ * f.α v i * (pnorm v : ℂ) ^ (-s))⁻¹)).1 (prod s l))).unique ((sum s l).cexp.congr_fun fun p => ?_)) q)
  dsimp only [Function.comp]; split_ifs with i
  · exact (prod_eq_one fun v j => Set.mulIndicator_of_notMem (not_not.2 (mem_biUnion.2 ⟨p, i, j⟩)) _).trans Complex.exp_zero.symm
  rw [factor p i s (by positivity)]
  refine prod_congr rfl fun v j => (Set.mulIndicator_of_mem (fun b => ?_) _).trans (by rw [Multiset.map_map]; rfl)
  obtain ⟨q, x, y⟩ := mem_biUnion.1 b
  exact i (eq_of_primesAbove y j ▸ x)

theorem Interpolates.not_short_of_isSteinberg {b} (k : Interpolates Λ φ b) (h : Equipped L) (abs : IsAbsolute N) (a : Admissible (m + 1) F D) (st : f.IsSteinberg) (r : f.Ramanujan)
    (e : ∀ᶠ v in cofinite, (pnorm v).Prime → ‖b v‖ = ‖∑ i, f.α v i‖) : ¬Short m φ := fun s => by
  obtain ⟨ψ, mem, tall, val⟩ := exists_not_short_norm_eq geometry Λ h abs a st r
  have square {φ : Λ.group → ℂ} (c : IsCoefficient φ) := (coefficients _).mul_mem c c.star
  refine tall (s.of_norm mem fun g => ?_)
  have := eq_of_frobenius (square k.coefficient) (square (coefficient_of_charSpan mem).1) (by
    filter_upwards [k.all, e, val] with v k e val p u frob
    simp only [Pi.mul_apply, Complex.mul_conj', k p u frob, e p, val u frob]) g
  simpa [Complex.mul_conj', ← Complex.ofReal_pow] using this

omit geometry in
theorem Interpolates.comm {b} (k : Interpolates Λ φ b) (g x) : φ (g * x) = φ (x * g) := by
  simpa [mul_assoc] using eq_of_frobenius (coefficient_mul g g⁻¹ k.coefficient) k.coefficient
    (k.all.mono fun v e p u frob => (e p _ (frob.conj g)).trans (e p u frob).symm) (x * g)

theorem rankAtLeast : RankAtLeast where
  out {_ _ _ _ _ _ n _ _ _ _ _ _ _ _ _ _} h abs a st r k e _ o := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by have := a.three_le; omega)
    exact not_lt.1 fun l => k.not_short_of_isSteinberg geometry h abs a st r e (short_of_rank k.coefficient k.comm o l)
  zero k := funext (eq_of_frobenius k.coefficient (coefficients _).zero_mem k.all)

omit geometry in
open Polynomial in
theorem card_eq_of_sums {s t : Multiset ℂ} {c : ℂ} (a : 0 ∉ s) (b : 0 ∉ t) (h : ∀ k : ℕ+, c * powerSum s k = powerSum t k) : c * s.card = t.card := by
  have (P : ℂ[X]) : c * (s.map P.eval).sum - (t.map P.eval).sum = (c * s.card - t.card) * P.eval 0 := by
    induction P using Polynomial.induction_on' with
    | add P Q x y => simp only [eval_add, Multiset.sum_map_add]; linear_combination x + y
    | monomial k x =>
      obtain _ | k := k
      · simp; ring
      have : c * (s.map (· ^ (k + 1))).sum = (t.map (· ^ (k + 1))).sum := h k.succPNat
      simp [Multiset.sum_map_mul_left, ← this]; ring
  obtain ⟨P, z⟩ : ∃ P : ℂ[X], ∀ x, P.eval x = 0 ↔ x ∈ s ∨ x ∈ t := ⟨∏ y ∈ (s + t).toFinset, (X - C y), by simp [eval_prod, prod_eq_zero_iff, sub_eq_zero]⟩
  replace this := (this P).symm
  rw [Multiset.sum_eq_zero (by simp +contextual [z]), Multiset.sum_eq_zero (by simp +contextual [z])] at this
  simpa [z, a, b, sub_eq_zero] using this

theorem Interpolates.represents (k : Interpolates Λ φ (∑ i, f.α · i)) (h : Equipped L) (abs : IsAbsolute N) (a : Admissible (m + 1) F D) (st : f.IsSteinberg)
    (r : f.Ramanujan) (le : rank φ ≤ (m + 1) ^ 2) : Λ.Represents f.satake := by
  have virt := geometry.virtual Θ h (.form a st r)
  obtain ⟨ψ, mem, val⟩ := exists_sums Λ abs virt
  obtain rfl := funext <| eq_of_frobenius k.coefficient (coefficient_of_charSpan mem).1 <| (k.all.and val).mono fun v e p u frob =>
    (e.1 p u frob).trans (by simpa [sums, powerSum, Eigenform.satake, -Fin.univ_val_map] using (e.2 u frob 1).symm)
  obtain ⟨c, χ, char, rfl⟩ := exists_char mem (k.not_short_of_isSteinberg geometry h abs a st r (by simp)) le
  obtain ⟨ρ, e⟩ := Analysis.exists_unitary char
  refine ⟨_, ρ, (val.and r).mono fun v ⟨val, r⟩ u frob => Motives.Arithmetic.eq_of_power_sums fun j => ?_⟩
  replace val (k : ℕ+) := (congrArg (c * ·) (e u k).symm).trans (val u frob k)
  have card : (ρ u).1.charpoly.roots.card = (f.satake v).card := by simp [IsAlgClosed.card_roots_eq_natDegree, Eigenform.satake]
  obtain rfl : c = 1 := (mul_eq_right₀ (Nat.cast_ne_zero.2 (by simp [Eigenform.satake]))).1 <| card ▸ card_eq_of_sums
    (fun z => by simpa using (LanglandsGroupTheory.Forms.isSpectrum_iff.2 ⟨_, ρ, rfl⟩).norm_eq z) (fun z => by obtain ⟨i, -, z⟩ := Multiset.mem_map.1 z; simpa [z] using r i) val
  obtain rfl | p := j.eq_zero_or_pos
  exacts [by simp [card], (one_mul _).symm.trans (val ⟨j, p⟩)]

theorem hasCovers [RankAtMost] : HasCovers where
  out {_ _ _ Θ _ _ n _ _ _ _ _ _} Λ f h abs a st r := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by have := a.three_le; omega)
    obtain ⟨_, _, _, _, same, h', _, _, Λ', φ, abs', k, le⟩ := (RankAtMost.out h a st r).sameGroup h.hard Θ
    obtain ⟨d, ρ, e⟩ := ((Represents.transfer ⟨_, _, Λ', k.represents geometry h' abs' a st r le⟩ same).absolute abs).2 Λ
    obtain rfl : d = m + 1 := by
      obtain ⟨p, k⟩ := (eventually_primesAbove.2 (e.and Λ.eventually_exists) |>.and Λ.eventually_good).exists
      obtain ⟨v, i, -⟩ := k.2.prime (isFrobenius_frob _ p)
      obtain ⟨e, u, frob⟩ := k.1 v i
      simpa [IsAlgClosed.card_roots_eq_natDegree, Eigenform.satake] using congr($(e u frob).card)
    have c : IsChar _ fun g => (ρ g).1.trace := ⟨(Submonoid.subtype _).comp ρ.1, continuous_subtype_val.comp ρ.2, (ρ · |>.2), fun _ => rfl⟩
    refine ⟨ρ, e, isStrong ρ (Interpolates.not_short_of_isSteinberg (b := (∑ i, f.α · i)) geometry ⟨(coefficient_of_charSpan (Submodule.subset_span ⟨_, c⟩)).1, ?_⟩ h abs a st r (by simp))⟩
    filter_upwards [e, Λ.eventually_exists] with v e ⟨u, frob⟩ _
    exact ⟨u, frob, fun g => by rw [Matrix.trace_eq_sum_roots_charpoly, e _ (frob.conj g)]; rfl⟩

end SteinbergForms.Actual
