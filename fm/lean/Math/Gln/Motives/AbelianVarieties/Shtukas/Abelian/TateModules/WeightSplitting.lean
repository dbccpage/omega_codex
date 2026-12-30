import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.SemisimpleRepresentations
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Frobenius
import Gln.Motives.AbelianVarieties.Weights.Purity.PureParts

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.TateModuleRepresentations
open Filter Module Polynomial TensorProduct Weights.Field Weights.Rep
open Weights.Purity (Conj weightPart)
open Weights.Statement hiding AbsoluteGaloisGroupOfRationals
open AutomorphicGLn.Factors (mem_eigs)

section Atoms
variable {k G V W : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V}

local instance instWellFoundedLTSubrepresentation : WellFoundedLT (Subrepresentation ρ) :=
  StrictMono.wellFoundedLT (f := Subrepresentation.toSubmodule) fun _ _ h => h

theorem exists_atom (h : ρ.IsSemisimpleRepresentation) {σ : G} {z : k} (S : Subrepresentation ρ)
    (hS : ∃ v ∈ S, v ≠ 0 ∧ ρ σ v = z • v) : ∃ B ≤ S, IsAtom B ∧ ∃ v ∈ B, v ≠ 0 ∧ ρ σ v = z • v := by
  induction S using WellFoundedLT.induction with | _ S ih =>
  obtain ⟨v, hv, ne, e⟩ := hS
  by_cases at' : IsAtom S
  · exact ⟨S, le_rfl, at', v, hv, ne, e⟩
  obtain ⟨A, lt, nb⟩ : ∃ A < S, A ≠ ⊥ := by
    by_contra! n
    exact at' ⟨fun h => ne (h.le hv), n⟩
  obtain ⟨C, c⟩ := h.exists_isCompl A
  have : v ∈ A.toSubmodule ⊔ C.toSubmodule := c.sup_eq_top.ge (x := v) trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 this
  by_cases a0 : a = 0
  · subst a0
    rw [zero_add] at hv ne e
    obtain ⟨B, le, h⟩ := ih (S ⊓ C) (inf_lt_left.2 fun le => nb (c.disjoint.eq_bot_of_le (lt.le.trans le))) ⟨b, ⟨hv, hb⟩, ne, e⟩
    exact ⟨B, le.trans inf_le_left, h⟩
  have : ρ σ a - z • a = z • b - ρ σ b := by
    rw [map_add] at e
    linear_combination (norm := module) e
  obtain ⟨B, le, h⟩ := ih A lt ⟨a, ha, a0, sub_eq_zero.1 <| c.inf_eq_bot.le
    ⟨A.toSubmodule.sub_mem (A.apply_mem_toSubmodule σ ha) (A.toSubmodule.smul_mem z ha),
      this ▸ C.toSubmodule.sub_mem (C.toSubmodule.smul_mem z hb) (C.apply_mem_toSubmodule σ hb)⟩⟩
  exact ⟨B, le.trans lt.le, h⟩

theorem aeval_intertwine {f : End k V} {g : End k W} (i : W →ₗ[k] V) (h : ∀ x, i (g x) = f (i x)) (P : k[X]) (x) :
    i (aeval g P x) = aeval f P (i x) := by
  induction P using Polynomial.induction_on generalizing x with
  | C a => simp
  | add P Q a b => simp only [map_add, LinearMap.add_apply, a, b]
  | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval f), End.mul_apply, ih, aeval_X, aeval_X, h]; rfl

theorem aeval_pow_eq_zero [IsAlgClosed k] {f : End k V} {P : k[X]} (h : ∀ z ∈ eigs f, P.IsRoot z) {n : ℕ}
    (hn : finrank k V ≤ n) : aeval f (P ^ n) = 0 := by
  refine aeval_eq_zero_of_dvd_aeval_eq_zero (.trans ?_ (pow_dvd_pow P hn)) f.aeval_self_charpoly
  rw [charpoly_eq_prod]
  simpa [card_eigs] using Multiset.prod_dvd_prod_of_dvd _ (fun _ => P) fun z hz => dvd_iff_isRoot.2 (h z hz)

end Atoms

variable {ℓ : ℕ} [Fact ℓ.Prime] {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module ℚ_[ℓ] V]
  [FiniteDimensional ℚ_[ℓ] V] {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V}

local notation "Ω" => PadicAlgCl ℓ

theorem conj_unique {k : Type} [Field k] [CharZero k] {z : k} {r s : ℝ} (a : Conj z (‖·‖ = r)) (b : Conj z (‖·‖ = s)) :
    r = s := by
  obtain ⟨c, h, h'⟩ := (a.and b).exists
  exact h.symm.trans h'

theorem eigs_baseChange {f : End ℚ_[ℓ] V} {P : ℤ[X]} (h : f.charpoly = P.map (Int.castRingHom _)) :
    eigs (f.baseChange Ω) = P.aroots Ω := by
  rw [eigs, LinearMap.charpoly_baseChange, h, Polynomial.map_map, aroots_def]
  congr 2

open Classical in
theorem roots_part (P : ℤ[X]) (r : ℝ) {k : Type} [Field k] [CharZero k] (j : ℚ →+* k) :
    ((weightPart (P.map (algebraMap ℤ ℚ)) r).map j).roots = (P.aroots k).filter fun z => Conj z (‖·‖ = r) := by
  rw [Weights.Purity.roots_weightPart, Polynomial.map_map, aroots_def, Subsingleton.elim (j.comp _) (algebraMap ℤ k)]

open Classical in
theorem pureAt_of_filter {f : End ℚ_[ℓ] V} {P : ℤ[X]} (mon : P.Monic) {r : ℝ}
    (h : eigs (f.baseChange Ω) = (P.aroots Ω).filter fun z => Conj z (‖·‖ = r)) : PureAt f r := by
  have m := Weights.Purity.monic_weightPart (P.map (algebraMap ℤ ℚ)) r
  obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ mon (Weights.Purity.weightPart_dvd (mon.map _).ne_zero r)
  rw [m.leadingCoeff, C_1, mul_one] at hQ
  have mQ : Q.Monic := monic_of_injective (algebraMap ℤ ℚ).injective_int (hQ ▸ m)
  have roots (k : Type) [Field k] [CharZero k] : Q.aroots k = (P.aroots k).filter fun z => Conj z (‖·‖ = r) := by
    rw [← roots_part P r (Rat.castHom k), ← hQ, Polynomial.map_map, aroots_def,
      Subsingleton.elim ((Rat.castHom k).comp _) (algebraMap ℤ k)]
  refine ⟨Q, map_injective _ (algebraMap ℚ_[ℓ] Ω).injective ?_, fun z hz => ?_⟩
  · rw [← LinearMap.charpoly_baseChange, charpoly_eq_prod, h, Polynomial.map_map]
    exact (congrArg _ (congrArg _ (roots Ω).symm)).trans ((IsAlgClosed.splits _).eq_prod_roots_of_monic (mQ.map _)).symm
  · exact (Multiset.mem_filter.1 (roots ℂ ▸ mem_aroots.2 ⟨mQ.ne_zero, hz⟩)).2.2 z (minpoly.aeval _ _)

theorem aeval_baseChange (f : End ℚ_[ℓ] V) (P : ℚ_[ℓ][X]) :
    aeval (f.baseChange Ω) (P.map (algebraMap _ Ω)) = (aeval f P).baseChange Ω := by
  rw [aeval_map_algebraMap]
  exact aeval_algHom_apply (End.baseChangeHom ℚ_[ℓ] Ω V) f P

def Pure (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V) (w : ℤ) : Prop :=
  ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → PureAt (ρ σ) ((ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ))

theorem one_lt_placeNorm₆ (v : Place K) : (1 : ℝ) < ResidueFieldSize v := by exact_mod_cast two_le_norm_place v

def inclusionOverClosure (A : Subrepresentation ρ) : (overClosure A.toRepresentation).IntertwiningMap (overClosure ρ) :=
  ⟨A.toSubmodule.subtype.baseChange Ω, fun g => by simp only [overClosure_apply, ← LinearMap.baseChange_comp]; rfl⟩

theorem inclusionOverClosure_injective (A : Subrepresentation ρ) : Function.Injective (inclusionOverClosure A) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) A.toSubmodule.subtype Subtype.val_injective

theorem exists_coord {x : Ω ⊗[ℚ_[ℓ]] V} (h : x ≠ 0) : ∃ (l : Ω →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (c : Ω ⊗[ℚ_[ℓ]] V →ₗ[ℚ_[ℓ]] V),
    c x ≠ 0 ∧ ∀ a v, c (a ⊗ₜ v) = l a • v := by
  classical
  let b := Module.Free.chooseBasis ℚ_[ℓ] Ω
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 ((equivFinsuppOfBasisLeft b).map_ne_zero_iff.2 h)
  exact ⟨b.coord i, Finsupp.lapply i ∘ₗ (equivFinsuppOfBasisLeft b).toLinearMap, hi,
    fun a v => equivFinsuppOfBasisLeft_apply_tmul_apply b a v i⟩

theorem semisimple_overClosure {G : Type} [Group G] {ρ : Representation ℚ_[ℓ] G V} (h : ρ.IsSemisimpleRepresentation) :
    (overClosure ρ).IsSemisimpleRepresentation := by
  refine semisimple_iff_trace.2 fun μ hμ => AlgebraTensorModule.curry_injective (LinearMap.ext_ring (LinearMap.ext fun v => ?_))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (asAlgebraHom_mem (overClosure ρ) μ)
  rw [← hc, Finsupp.sum] at hμ ⊢
  by_contra ne
  obtain ⟨l, π, ne, hπ⟩ := exists_coord ne
  have : ∑ g ∈ c.support, l (c g) • ρ g = 0 := Galois.eq_zero_of_trace h
    (sum_mem fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)) fun s => by
      have := congrArg l (hμ s)
      simp only [Finset.mul_sum, mul_smul_comm, ← map_mul, map_sum, map_smul, map_zero] at this ⊢
      refine (Finset.sum_congr rfl fun g _ => ?_).trans this
      rw [overClosure_apply, LinearMap.trace_baseChange, smul_eq_mul, smul_eq_mul, mul_comm (c g), ← Algebra.smul_def,
        map_smul, smul_eq_mul, mul_comm]
  refine ne (.trans ?_ (LinearMap.congr_fun this v))
  simp [overClosure_apply, smul_tmul', hπ]

theorem exists_split {p₀ : ℕ} (hA : MostPrimesBoundEveryPrimeNumberField ℓ p₀) (hC : PurityOfConstituentsNumberField ℓ p₀) (gal : IsNumberFieldGaloisRepresentation ρ)
    (ss : ρ.IsSemisimpleRepresentation) (small : MostlySmallOverNumberField ρ (1 / 2)) :
    ∃ V₀ V₁ : Subrepresentation ρ, IsCompl V₀ V₁ ∧ Pure V₀.toRepresentation 0 ∧ Pure V₁.toRepresentation 1 := by
  classical
  replace hA := hA K V ρ _ gal small
  replace hC := hC K V ρ _ gal small
  have good := Weights.Purity.eventually_good_place_of_isGaloisRep gal p₀
  obtain ⟨u, hu⟩ := good.exists
  obtain ⟨F, hF⟩ := exists_isFrobeniusAt u
  obtain ⟨P, hP, bound⟩ := hA u F hu hF
  have monic {f : End ℚ_[ℓ] V} {P : ℤ[X]} (e : f.charpoly = P.map (Int.castRingHom _)) : P.Monic :=
    monic_of_injective (Int.castRingHom ℚ_[ℓ]).injective_int (e ▸ f.charpoly_monic)
  have root {x} {z : Ω} (ne : x ≠ 0) (e : overClosure ρ F x = z • x) : z ∈ P.aroots Ω :=
    eigs_baseChange hP ▸ mem_eigs.2 ⟨x, ne, e⟩
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ℚ_[ℓ][X], ∀ z : Ω, (P₀.map (algebraMap _ Ω)).IsRoot z ↔ z ∈ P.aroots Ω ∧ Conj z (‖·‖ = 1) := by
    refine ⟨(weightPart (P.map (algebraMap ℤ ℚ)) 1).map (Rat.castHom _), fun z => ?_⟩
    rw [Polynomial.map_map, ← mem_roots ((Weights.Purity.monic_weightPart _ _).map _).ne_zero, roots_part, Multiset.mem_filter]
  let e := aeval (ρ F) (P₀ ^ finrank Ω (Ω ⊗[ℚ_[ℓ]] V))
  have he : e.baseChange Ω = aeval (overClosure ρ F) (P₀.map (algebraMap _ Ω) ^ finrank Ω (Ω ⊗[ℚ_[ℓ]] V)) := by
    rw [← Polynomial.map_pow, overClosure_apply, aeval_baseChange]
  clear_value e
  obtain ⟨V₀, h₀⟩ : ∃ V₀ : Subrepresentation ρ, ∀ v, v ∈ V₀.toSubmodule ↔ ∀ g, e (ρ g v) = 0 :=
    ⟨⟨⨅ g, (e ∘ₗ ρ g).ker, fun g v hv => Submodule.mem_iInf _ |>.2 fun s => by
      simpa using (Submodule.mem_iInf _).1 hv (s * g)⟩, by simp⟩
  obtain ⟨V₁, c⟩ := ss.exists_isCompl V₀
  have atom (A : Subrepresentation ρ) {v σ z} (hv : IsLargeUnramifiedPlace ℓ p₀ ρ v) (hσ : IsFrobeniusAt v σ)
      (hz : z ∈ eigs (overClosure A.toRepresentation σ)) : ∃ B ≤ (inclusionOverClosure A).range, ∃ w : ℤ,
      Conj z (‖·‖ = (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ)) ∧
      (∀ y : Ω, ∀ x ∈ B, x ≠ 0 → overClosure ρ F x = y • x → Conj y (‖·‖ = (ResidueFieldSize u : ℝ) ^ (w / 2 : ℝ))) ∧
      ∃ y : Ω, ∃ x ∈ B, x ≠ 0 ∧ overClosure ρ F x = y • x := by
    obtain ⟨x, ne, hx⟩ := mem_eigs.1 hz
    obtain ⟨B, le, a, x, hx, ne, eq⟩ := exists_atom (σ := σ) (z := z) (semisimple_overClosure ss) (inclusionOverClosure A).range
      ⟨inclusionOverClosure A x, ⟨x, rfl⟩, (map_ne_zero_iff _ (inclusionOverClosure_injective A)).2 ne, by rw [← (inclusionOverClosure A).isIntertwining, hx, map_smul]⟩
    obtain ⟨w, hw⟩ := hC ⊥ B a.bot_covBy
    have : Nontrivial B.toSubmodule := ⟨⟨x, hx⟩, 0, fun h => ne (congrArg Subtype.val h)⟩
    obtain ⟨y, hy⟩ := End.exists_eigenvalue (B.toRepresentation F)
    obtain ⟨t, ht⟩ := hy.exists_hasEigenvector
    exact ⟨B, le, w, hw v σ hv hσ z ⟨x, hx, ne, sub_eq_zero.2 eq⟩,
      fun y x hx ne eq => hw u F hu hF y ⟨x, hx, ne, sub_eq_zero.2 eq⟩,
      y, t, t.2, fun h => ht.2 (Subtype.ext h), congrArg Subtype.val ht.apply_eq_smul⟩
  have zero {v σ} (hv : IsLargeUnramifiedPlace ℓ p₀ ρ v) (hσ : IsFrobeniusAt v σ) (z) (hz : z ∈ eigs (overClosure V₀.toRepresentation σ)) :
      Conj z (‖·‖ = (ResidueFieldSize v : ℝ) ^ ((0 : ℤ) / 2 : ℝ)) := by
    obtain ⟨B, le, w, hz, hw, y, x, hx, ne, eq⟩ := atom V₀ hv hσ hz
    have : e.baseChange Ω x = 0 := by
      obtain ⟨x, rfl⟩ := le hx
      have : e ∘ₗ V₀.toSubmodule.subtype = 0 := LinearMap.ext fun v => by simpa using (h₀ v).1 v.2 1
      change (e.baseChange Ω ∘ₗ V₀.toSubmodule.subtype.baseChange Ω) x = 0
      rw [← LinearMap.baseChange_comp, this, LinearMap.baseChange_zero, LinearMap.zero_apply]
    rw [he, End.aeval_apply_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 eq, ne⟩, smul_eq_zero_iff_left ne, eval_pow] at this
    have := conj_unique (hw y x hx ne eq) ((hP₀ y).1 (eq_zero_of_pow_eq_zero this)).2
    rw [← Real.rpow_zero (ResidueFieldSize u), Real.rpow_right_inj (one_pos.trans (one_lt_placeNorm₆ u)) (one_lt_placeNorm₆ u).ne'] at this
    obtain rfl : w = 0 := by simpa using this
    exact hz
  have one {v σ} (hv : IsLargeUnramifiedPlace ℓ p₀ ρ v) (hσ : IsFrobeniusAt v σ) (z) (hz : z ∈ eigs (overClosure V₁.toRepresentation σ)) :
      Conj z (‖·‖ = (ResidueFieldSize v : ℝ) ^ ((1 : ℤ) / 2 : ℝ)) := by
    obtain ⟨B, le, w, hz, hw, y, x, hx, ne, eq⟩ := atom V₁ hv hσ hz
    have r := (mem_aroots.1 (root ne eq)).2
    have lo := (hw y x hx ne eq).one_le (Real.rpow_pos_of_pos (one_pos.trans (one_lt_placeNorm₆ u)) _) ⟨P, monic hP, r⟩
    obtain ⟨t, ht, ht'⟩ := ((hw y x hx ne eq).and (Weights.Purity.conj_of_root (monic hP).ne_zero r)).exists
    have hi := ht.symm.trans_le (bound t ht')
    rw [← Real.rpow_zero (ResidueFieldSize u)] at lo
    rw [Real.rpow_le_rpow_left_iff (one_lt_placeNorm₆ u)] at lo hi
    replace lo : 0 ≤ w := by rify; linarith
    replace hi : w ≤ 1 := by rify; linarith
    obtain rfl | rfl : w = 1 ∨ w = 0 := by omega
    · exact hz
    have kill (x) (hx : x ∈ B) : e.baseChange Ω x = 0 := by
      rw [he]
      refine (aeval_intertwine (g := B.toRepresentation F) B.toSubmodule.subtype (fun _ => rfl) _ ⟨x, hx⟩).symm.trans ?_
      rw [aeval_pow_eq_zero (fun y hy => ?_) B.toSubmodule.finrank_le]
      · rfl
      obtain ⟨t, n, h⟩ := mem_eigs.1 hy
      replace n : t.1 ≠ 0 := fun h => n (Subtype.ext h)
      exact (hP₀ y).2 ⟨root n (congrArg Subtype.val h), by simpa using hw y t t.2 n (congrArg Subtype.val h)⟩
    obtain ⟨l, π, ne, hπ⟩ := exists_coord ne
    have comm (f : End ℚ_[ℓ] V) (x) : f (π x) = π (f.baseChange Ω x) := by
      induction x using TensorProduct.inductionOn with
      | tmul => simp [hπ]
      | add _ _ a b => simp only [map_add, a, b]
    refine (ne (c.inf_eq_bot.le ⟨(h₀ _).2 fun g => ?_, ?_⟩)).elim
    · rw [comm, comm, ← overClosure_apply, kill _ (B.apply_mem_toSubmodule g hx), map_zero]
    · have this (x) : π (V₁.toSubmodule.subtype.baseChange Ω x) ∈ V₁.toSubmodule := by
        induction x using TensorProduct.inductionOn with
        | tmul a v => simpa [hπ] using V₁.toSubmodule.smul_mem _ v.2
        | add _ _ a b => simpa only [map_add] using add_mem a b
      obtain ⟨x, rfl⟩ := le hx
      exact this x
  have sum (σ) : eigs (overClosure ρ σ) = eigs (overClosure V₀.toRepresentation σ) + eigs (overClosure V₁.toRepresentation σ) :=
    congrFun (Weights.Purity.spec_eq_add fun σ => by
      simp only [overClosure_apply, LinearMap.trace_baseChange, ← map_add]
      exact congrArg _ (character_compl c σ).symm) σ
  have ne (v : Place K) : (ResidueFieldSize v : ℝ) ^ ((0 : ℤ) / 2 : ℝ) ≠ (ResidueFieldSize v : ℝ) ^ ((1 : ℤ) / 2 : ℝ) :=
    (Real.rpow_lt_rpow_of_exponent_lt (one_lt_placeNorm₆ v) (by norm_num)).ne
  refine ⟨V₀, V₁, c, good.mono fun v hv σ hσ => ?_, good.mono fun v hv σ hσ => ?_⟩ <;>
    obtain ⟨Q, hQ, -⟩ := hA v σ hv hσ <;> refine pureAt_of_filter (monic hQ) ?_ <;>
    rw [← eigs_baseChange hQ, ← overClosure_apply, ← overClosure_apply, sum, Multiset.filter_add]
  · rw [Multiset.filter_eq_self.2 (zero hv hσ), Multiset.filter_eq_nil.2 fun z hz h => ne v (conj_unique h (one hv hσ z hz)), add_zero]
  · rw [Multiset.filter_eq_self.2 (one hv hσ), Multiset.filter_eq_nil.2 fun z hz h => ne v (conj_unique (zero hv hσ z hz) h), zero_add]

theorem PureAt.trace {f : End ℚ_[ℓ] V} {r : ℝ} (h : PureAt f r) : SmallTrace f (finrank ℚ_[ℓ] V * r) := by
  obtain ⟨P, e, h⟩ := h
  have inj := (Int.castRingHom ℚ_[ℓ]).injective_int
  have mon : P.Monic := monic_of_injective inj (e ▸ f.charpoly_monic)
  refine ⟨-P.nextCoeff, by simp [trace_eq_nextCoeff, e, nextCoeff_map inj], ?_⟩
  have := (IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))).nextCoeff_eq_neg_sum_roots_of_monic (mon.map _)
  rw [nextCoeff_map (algebraMap ℤ ℂ).injective_int] at this
  have le := norm_multiset_sum_le (P.aroots ℂ)
  rw [← norm_neg, ← this, Multiset.map_congr rfl fun z hz => h z (mem_aroots.1 hz).2] at le
  rw [← f.charpoly_natDegree, e, mon.natDegree_map]
  simpa [IsAlgClosed.card_roots_eq_natDegree, mon.natDegree_map] using le

theorem galois_sub (h : IsNumberFieldGaloisRepresentation ρ) (A : Subrepresentation ρ) : IsNumberFieldGaloisRepresentation A.toRepresentation :=
  ⟨fun v l => by obtain ⟨l, rfl⟩ := l.exists_extend; exact h.continuous v l,
    h.unramified.mono fun v h σ hσ => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h σ hσ) x)⟩

theorem Pure.finite [Chebotarev] (h : Pure ρ 0) (c : IsContinuous ρ) (ss : ρ.IsSemisimpleRepresentation) :
    (Set.range ρ).Finite := by
  let T := Finset.Icc (-finrank ℚ_[ℓ] V : ℤ) (finrank ℚ_[ℓ] V)
  have tr (σ) : ∃ a : T, LinearMap.trace _ _ (ρ σ) = a.1 := by
    have := congrFun (eq_of_cofiniteFrobeniusFilter₂ (f := fun σ => ∏ a ∈ T, (LinearMap.trace _ _ (ρ σ) - a)) (g := 0)
      (continuous_finsetProd _ fun _ _ => (continuous_linear c _).sub continuous_const) continuous_const <|
      eventually_frobs.2 <| h.mono fun v h σ hσ => by
        obtain ⟨a, e, le⟩ := (h σ hσ).trace
        exact Finset.prod_eq_zero (i := a) (Finset.mem_Icc.2 (abs_le.1 (by rify; simpa using le))) (sub_eq_zero.2 e)) σ
    obtain ⟨a, ha, e⟩ := Finset.prod_eq_zero_iff.1 this
    exact ⟨⟨a, ha⟩, sub_eq_zero.1 e⟩
  obtain ⟨s, sub, span, ind⟩ := exists_linearIndependent ℚ_[ℓ] (Set.range ρ)
  have := ind.finite
  have (x : Set.range ρ) (y : s) : ∃ a : T, LinearMap.trace _ _ (y.1 * x.1) = a.1 := by
    obtain ⟨_, g, rfl⟩ := x
    obtain ⟨g', e⟩ := sub y.2
    rw [← e, ← map_mul]
    exact tr _
  choose a ha using this
  refine Finite.of_injective a fun x x' e => Subtype.ext <| sub_eq_zero.1 <| Galois.eq_zero_of_trace ss
    (sub_mem (Submodule.subset_span x.2) (Submodule.subset_span x'.2)) fun g => ?_
  refine (Submodule.span_le (p := (LinearMap.trace _ _ ∘ₗ LinearMap.mulRight ℚ_[ℓ] (x.1 - x'.1)).ker)).2 (fun y hy => ?_)
    (span.ge (Submodule.subset_span ⟨g, rfl⟩))
  change LinearMap.trace _ _ (y * _) = 0
  rw [mul_sub, map_sub, ha x ⟨y, hy⟩, ha x' ⟨y, hy⟩, e, sub_self]

end ShtukaTheory.Abelian.TateModuleRepresentations
