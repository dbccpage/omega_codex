import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.FrobeniusClassWeil
import Gln.GaussianModel.Foundations.Motives.EllipticExample.Examples
import Gln.GaussianModel.LanglandsGroup.TransferCountabilityGerms
import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.ChebotarevCovers

noncomputable section
namespace SteinbergForms.Crossing.Fibres
open GaussianFoundations GaussianFoundations.Galois Filter Topology MeasureTheory Set

section
open MvPolynomial
variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι ℝ}
  (c : Continuous ρ) (inj : Function.Injective ρ)
include c inj

theorem exists_polynomial {H : Subgroup G} (cl : IsClosed (H : Set G)) {x} (n : x ∉ H) :
    ∃ P : MvPolynomial (ι × ι) ℝ, (∀ g ∈ H, eval (fun i => ρ g i.1 i.2) P = 0) ∧ eval (fun i => ρ x i.1 i.2) P ≠ 0 := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 cl.isCompact
  let := borel H
  have : BorelSpace H := ⟨rfl⟩
  let μ : Measure H := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let ev : MvPolynomial (ι × ι) ℝ →ₐ[ℝ] C(G, ℝ) := aeval fun i => ⟨(ρ · i.1 i.2), c.matrix_elem ..⟩
  have e (g P) : eval (fun i => ρ g i.1 i.2) P = ev P g := by induction P using MvPolynomial.induction_on <;> simp_all [ev]
  have X (i g) : ev (X i) g = ρ g i.1 i.2 := by simp [ev]
  have int {f : H → ℝ} (c : Continuous f := by fun_prop) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have mean (P) : ∀ w : H → ℝ, Continuous w → ∃ Q, ∀ y, ev Q y = ∫ h, w h * ev P (y * h) ∂μ := by
    induction P using MvPolynomial.induction_on with intro w k
    | C a => exact ⟨C (∫ h, w h * a ∂μ), by simp⟩
    | add P P' a b =>
      obtain ⟨Q, a⟩ := a w k; obtain ⟨Q', b⟩ := b w k
      exact ⟨Q + Q', fun y => by simp only [map_add, ContinuousMap.add_apply, a, b, mul_add]; exact (integral_add int int).symm⟩
    | mul_X P i a =>
      have u (j) := c.matrix_elem j i.2
      choose Q a using fun j => a (fun h => w h * ρ h j i.2) (k.mul ((u j).comp continuous_subtype_val))
      refine ⟨∑ j, .X (i.1, j) * Q j, fun y => ?_⟩
      simp only [map_sum, map_mul, ContinuousMap.sum_apply, ContinuousMap.mul_apply, a, X, ← integral_const_mul, Matrix.mul_apply, Finset.mul_sum]
      rw [← integral_finsetSum]
      · congr! 3; ring
      exact fun j _ => int (continuous_const.mul ((k.mul ((u j).comp continuous_subtype_val)).mul (by fun_prop)))
  obtain ⟨u, zero, one, -⟩ := exists_continuous_zero_one_of_isClosed cl (cl.preimage (continuous_const_mul x⁻¹))
    (disjoint_left.2 fun g a b => n (by simpa using H.mul_mem a (H.inv_mem b)))
  obtain ⟨⟨_, P, rfl⟩, near⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints ev.range (fun g h ne => by
    obtain ⟨i, j, k⟩ : ∃ i j, ρ g i j ≠ ρ h i j := by simpa [← Matrix.ext_iff] using inj.ne ne
    exact ⟨_, ⟨_, ⟨.X (i, j), rfl⟩, rfl⟩, by simpa [X]⟩) u u.continuous 2⁻¹ (by simp)
  obtain ⟨Q, q⟩ := mean P 1 continuous_const
  simp only [e, Pi.one_apply, one_mul] at q ⊢
  refine ⟨Q - C (ev Q 1), fun g m => ?_, fun z => ?_⟩
  · simpa [q, sub_eq_zero] using integral_mul_left_eq_self (μ := μ) (ev P ·) ⟨g, m⟩
  have lt : ∫ h, ev P h ∂μ < ∫ h, ev P (x * h) ∂μ := by
    rw [← sub_pos, ← integral_sub int int]
    have (h : H) : 0 < ev P (x * h) - ev P h := by
      have a := abs_lt.1 (near h); have b := abs_lt.1 (near (x * h))
      rw [zero h.2] at a; rw [one (by simp)] at b
      simp at a b; linarith [a.2, b.1]
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (by fun_prop) (.of_compactSpace _) (this · |>.le) (this 1).ne'
  exact lt.ne' (by simpa [q, sub_eq_zero] using z)

theorem exists_least {J : Type} [Nonempty J] {H : J → Subgroup G} (cl : ∀ j, IsClosed (H j : Set G)) (d : Directed (· ≥ ·) H) : ∃ i, ∀ j, H i ≤ H j := by
  let I (j) := ⨅ g ∈ H j, RingHom.ker (eval fun i : ι × ι => ρ g i.1 i.2)
  obtain ⟨_, ⟨i, rfl⟩, max⟩ := wellFounded_gt.has_min (range I) (range_nonempty _)
  refine ⟨i, fun j x m => ?_⟩
  obtain ⟨k, a, b⟩ := d i j
  refine b (by_contra fun n => ?_)
  obtain ⟨P, u, v⟩ := exists_polynomial c inj (cl k) n
  exact max _ ⟨k, rfl⟩ (SetLike.lt_iff_le_and_exists.2 ⟨biInf_mono a, P, by simpa [I], by simpa [I] using ⟨x, m, v⟩⟩)

end

variable {Z Z' : Flow} {F : Type} [Field F] [NumberField F]

theorem isCompact_ker (Z : Flow) : IsCompact (Z.ker : Set Z) := isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace Z.ker))

theorem phase_conj (g u : Z) : Z.phase g * u * (Z.phase g)⁻¹ = g * u * g⁻¹ := by
  rw [Z.phase_apply, Z.real_comm _ g, mul_assoc g (Z.real _), Z.real_comm _ u]; group

theorem tendsto_pnorm : Tendsto (Ideles.pnorm (K := F)) cofinite atTop :=
  tendsto_atTop.2 fun b => (Ideles.finite_pnorm_le F b).subset fun _ h => (Nat.cast_le (α := ℝ)).2 (le_of_not_ge h)

theorem exists_conductor (A : SteinbergRankThree.Artin Z' F) (f : Z' →ₜ* Z) (pos : ∀ u, Z.pos (f u) = Z'.pos u) (lie : Z.Lie) :
    ∃ m ≠ 0, ∀ u ∈ Ideles.U F m, ∃ z, f z = 1 ∧ (z, u) ∈ A.rel := by
  obtain ⟨n, ρ, c, inj⟩ := Motives.Tests.lie_iff_matrices.1 lie
  let b := Module.finBasis ℝ (Matrix (Fin n) (Fin n) ℂ)
  let S (m : ℕ+) := Z'.ker.prod (Ideles.U F m) ⊓ A.rel
  have compact (m) : IsCompact (S m : Set (Z' × Ideles.Class F)) := ((isCompact_ker Z').prod Ideles.isCompact_U).inter_right A.closed
  have dir : Directed (· ≥ ·) S := fun a b => ⟨a * b, fun _ m => ⟨⟨m.1.1, Ideles.U_le (dvd_mul_right ..) m.1.2⟩, m.2⟩, fun _ m => ⟨⟨m.1.1, Ideles.U_le (dvd_mul_left ..) m.1.2⟩, m.2⟩⟩
  obtain ⟨m, least⟩ := exists_least (ρ := (Algebra.leftMulMatrix b).toMonoidHom.comp ρ) ((Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional.comp c)
    ((Algebra.leftMulMatrix_injective b).comp inj) (H := fun m => ((S m).map (f.1.comp (.fst Z' (Ideles.Class F)))).subgroupOf Z.ker)
    (fun m => by exact ((compact m).image ((map_continuous f).comp continuous_fst)).isClosed.preimage continuous_subtype_val)
    fun a b => (dir a b).imp fun _ => .imp (Subgroup.comap_mono <| Subgroup.map_mono ·) (Subgroup.comap_mono <| Subgroup.map_mono ·)
  refine ⟨m, m.ne_zero, fun u mem => ?_⟩
  obtain ⟨z, r⟩ := A.surjective u
  have zero : Z'.pos z = 0 := (A.pos_eq r).trans (Ideles.pos_of_U mem)
  have cl := isClosed_eq (f.continuous.comp (continuous_fst (Y := Ideles.Class F))) (continuous_const (y := f z))
  obtain ⟨⟨y, v⟩, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun m => (S m : Set (Z' × Ideles.Class F)) ∩ {x | f x.1 = f z})
    (fun a b => (dir a b).imp fun _ => .imp (inter_subset_inter_left _) (inter_subset_inter_left _))
    (fun k => @least k ⟨f z, (pos z).trans zero⟩ ⟨(z, u), ⟨⟨zero, mem⟩, r⟩, rfl⟩) (fun k => (compact k).inter_right cl) fun k => (compact k).isClosed.inter cl
  rw [mem_iInter] at h
  obtain rfl : v = 1 := by_contra fun n => let ⟨k, z, l⟩ := Ideles.exists_U_subset (compl_singleton_mem_nhds (Ne.symm n)); l (h ⟨k, z.bot_lt⟩).1.1.2 rfl
  exact ⟨z * y⁻¹, by simp [(h 1).2.out], by simpa using mul_mem r (inv_mem (h 1).1.2)⟩

theorem emb_ext {L k K Ω : Lin} [World L] [Tensor k] [Complete k] [Tensor K] [Complete K] [Tensor Ω] {Θ : Integers.Theta L} {N : Integers.Cover Θ Z}
    (𝓔 : SteinbergRankThree.Constants.Enlargement N k K) {σ τ : SitedFieldEmbedding K Ω} (c : ∀ (ι : Type) [Finite ι] (X : k.Sub ι), σ (𝓔.const X) = τ (𝓔.const X))
    (o : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → σ (𝓔.old X) = τ (𝓔.old X)) : σ = τ := SitedFieldEmbedding.ext fun _ _ _ =>
  (𝓔.generate ▸ sup_le ((SitedFieldEmbedding.range_le _).2 c) ((PartialFieldEmb.range_le _).2 o) : ⊤ ≤ SubField.equalizer σ τ) trivial

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O}

variable (C) in
structure Quot where
  Z : Flow
  N : Integers.Cover O.codes.Θ Z
  f : C.Z.Hom Z
  lie : Z.Lie
  restricts : Maass.Legs.Restricts C.N N f.1

def Quot.Sees (q : Quot C) (Λ : LanglandsGroupTheory.Labels C.N F) : Prop := ∀ g, q.f g = 1 → ∃ m, Λ.cls ⟨g, m⟩ = 1

theorem exists_quot (Λ : LanglandsGroupTheory.Labels C.N F) {V} (h : V ∈ 𝓝 (1 : C.Z)) : ∃ q : Quot C, q.Sees Λ ∧ ∀ g, q.f g = 1 → g ∈ V := by
  obtain ⟨W, n, small⟩ := LanglandsGroupTheory.lie_ideleClasses (E := F)
  obtain ⟨Z, N, f, lie, r, sub, -⟩ := Maass.Legs.ReciprocityClassField.ClassField.exists_lie_sub C.N
    (inter_mem h (Λ.isOpen.isOpenMap_subtype_val.image_mem_nhds ((map_continuous Λ.cls).tendsto' 1 1 (map_one Λ.cls) n)))
  refine ⟨⟨Z, N, f, lie, r⟩, fun g e => ?_, (sub · · |>.1)⟩
  obtain ⟨u, -, rfl⟩ := (sub g e).2
  refine ⟨u.2, (small ((f.1.1.ker.subgroupOf Λ.group).map Λ.cls.1) ?_).le ⟨u, e, rfl⟩⟩
  rintro _ ⟨v, e, rfl⟩
  obtain ⟨w, m, e⟩ := (sub v e).2
  exact Subtype.ext e ▸ m

theorem Quot.exists_artin (q : Quot C) (i : F →+* Motives.Qbar) : ∃ Q, (∀ᶠ x in Integers.likely O.codes.Θ.primes, Q x) ∧ ∀ᶠ 𝔭 in cofinite, ∀ p, Ideles.pnorm 𝔭 = p.1 →
    ∀ φ ∈ Sheets.frobeniusAt q.N i Q p 𝔭, ∀ y, ‖y.1‖ = (p.1 : ℝ)⁻¹ → ∃ z, q.f z = φ ∧ (z, ↑(Ideles.atFin 𝔭 y)) ∈ (C.W.artin i).rel := by
  obtain ⟨m, n, level⟩ := exists_conductor (C.W.artin i) q.f.1 q.restricts.pos_eq q.lie
  obtain ⟨Q, likely, h⟩ := Sheets.exists_artin C q.restricts q.lie i n
  refine ⟨Q, likely, (Ideles.finite_pnorm_le F m).eventually_cofinite_notMem.mono fun 𝔭 big p e φ mem y norm => ?_⟩
  obtain ⟨z, rfl, u, k, r⟩ := h p 𝔭 e φ mem
  have one : ‖(m : 𝔭.adicCompletion F)‖ = 1 := by
    have := (NumberField.FinitePlace.norm_eq_one_iff_notMem F 𝔭 m).2 fun k => 𝔭.isPrime.notMem_of_isCoprime_of_mem
      (Nat.coprime_of_lt_prime n (by simpa [e] using big) p.2).symm.cast k (e ▸ Ideal.absNorm_mem 𝔭.asIdeal)
    simpa using this
  obtain ⟨w, a, b⟩ := level _ (mul_mem (inv_mem k) ⟨Ideles.atFin 𝔭 y / Ideles.primeIdele 𝔭, by
    rw [Ideles.primeIdele, ← map_div]
    generalize ev : y / _ = v
    have : ‖v.1‖ = 1 := by rw [← ev, Units.val_div_eq_div_val, norm_div, Units.val_mk0, Ideles.norm_uniformiser, norm, e, div_self (by simp [p.2.ne_zero])]
    refine ⟨by simp, fun w => ?_⟩
    obtain rfl | ne := eq_or_ne w 𝔭
    · simpa [this, one, sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max v.1 (-1)
    · simp [Ideles.fin_ne ne], rfl⟩)
  exact ⟨z * w, (map_mul q.f.1 z w).trans (by rw [a, mul_one]), by simpa [Ideles.primeClass, mul_assoc] using mul_mem r b⟩

theorem Quot.Sees.exists_isFrob {q : Quot C} {Λ : LanglandsGroupTheory.Labels C.N F} (s : q.Sees Λ) {i} (true : Λ.IsTrue (RayClassTheory.primeDiv O.W i)) :
    ∃ Q, (∀ᶠ x in Integers.likely O.codes.Θ.primes, Q x) ∧ ∀ᶠ p in cofinite, ∀ 𝔭, Ideles.pnorm 𝔭 = p.1 →
      ∀ φ ∈ Sheets.frobeniusAt q.N i Q p 𝔭, ∃ u, Λ.IsFrob 𝔭 u ∧ q.f u = φ := by
  refine ⟨_, true.and (C.N.exists_period.and (LanglandsGroupTheory.likely_unramified q.N q.lie)), ((LanglandsGroupTheory.Main.frobenius C.N).conj.frobenius q.f.1 q.lie).mono fun p conj 𝔭 e φ mem => ?_⟩
  have d : LanglandsGroupTheory.primeDegree 𝔭 = 1 := ArithmeticFunction.cardFactors_apply_prime (e ▸ p.2)
  replace mem : φ ∈ closure {w | ∃ u, Λ.IsFrob 𝔭 u ∧ LanglandsGroupTheory.IsFrobenius C.N p u ∧ q.f.1 u = w} := closure_mono (by
    rintro w ⟨v, ⟨law, ⟨z, per, pos⟩, unr⟩, sel, per', pos'⟩
    obtain ⟨u, eq, k⟩ := law 𝔭 sel z per pos
    obtain ⟨p', θ, -, fr, eq'⟩ := k.power
    rw [d, pow_one] at eq eq'; subst eq eq'
    refine ⟨u, k, ⟨pos, (fr.pos.symm.trans pos) ▸ fr.point⟩, inv_mul_eq_one.1 (unr _ (mul_mem (inv_mem ?_) per') ?_)⟩
    · exact fun _ _ X x => (congrArg (Places.val v ·) (q.restricts.act_eq _ x)).trans (per _ _ (q.restricts.le x))
    · simp [q.restricts.pos_eq, pos, pos']) mem
  obtain ⟨_, u, ⟨-, p', θ, above, fr', eq⟩, fr, -⟩ := closure_nonempty_iff.1 ⟨_, mem⟩
  rw [d, pow_one] at eq; subst eq
  have c := ((isCompact_ker C.Z).image (f := fun g : C.Z => g * u.1 * g⁻¹) (by fun_prop)).inter_right ((Λ.group.isClosed_of_isOpen Λ.isOpen).isClosedMap_subtype_val _
    (isClosed_eq (LanglandsGroupTheory.toClassFlow.comp Λ.cls).continuous (continuous_const (y := LanglandsGroupTheory.toClassFlow ↑(Ideles.primeClass 𝔭)))))
  obtain ⟨_, ⟨⟨g, -, e⟩, v, cls, rfl⟩, k⟩ := mem_of_mem_of_subset mem <| (c.image q.f.1.continuous).isClosed.closure_subset_iff.2 <| by
    rintro _ ⟨v, a, b, rfl⟩
    obtain ⟨g, (e : q.f.1 v = _)⟩ := conj _ _ fr b
    obtain ⟨m, one⟩ := s (v.1⁻¹ * (g * u * g⁻¹)) (show q.f.1 _ = 1 by rw [map_mul, map_inv, e, inv_mul_cancel])
    exact ⟨_, ⟨⟨C.Z.phase g, by simp, phase_conj ..⟩, v * ⟨_, m⟩,
      congrArg LanglandsGroupTheory.toClassFlow ((map_mul Λ.cls ..).trans (by rw [one, mul_one, a.cls])), mul_inv_cancel_left ..⟩, e.symm⟩
  exact ⟨v, ⟨LanglandsGroupTheory.injective_toClassFlow cls, p', v, above, fr'.of_isConj (isConj_iff.2 ⟨g, e⟩), by simp [d]⟩, k⟩

end SteinbergForms.Crossing.Fibres
