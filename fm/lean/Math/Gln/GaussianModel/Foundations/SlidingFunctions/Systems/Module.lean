import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Operations

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives Filter Set Matrix Module Submodule
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ s p : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {M : Coefs ℓ} {b : GalQ → Fin s → ℤ_[ℓ]}

namespace Proof

def combine (b : GalQ → Fin s → ℤ_[ℓ]) : (Fin s → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] GalQ → ℚ_[ℓ] := Fintype.linearCombination _ fun i σ => (b σ i : ℚ_[ℓ])

theorem combine_apply (x σ) : combine b x σ = (b σ ⬝ᵥ x : ℤ_[ℓ]) := by
  simp [combine, Fintype.linearCombination_apply, dotProduct, PadicInt.coe_sum, Algebra.smul_def, mul_comm]

theorem isBasis_iff : S.IsBasis b ↔ Function.Injective (combine b) ∧ (combine b).range = S.module := by
  rw [combine, ← linearIndependent_iff_injective_fintypeLinearCombination, Fintype.range_linearCombination]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem combine_act (h : M.IsModuleOfSystem S) (g) : combine (M.form 0) (M.act g *ᵥ M.f) = fun σ => S.f (σ * g) := by
  ext; simp [combine_apply, ← h _, Coefs.form, dotProduct_mulVec]

theorem isBasis (h : M.IsModuleOfSystem S) : S.IsBasis (M.form 0) := isBasis_iff.2
  ⟨(injective_iff_map_eq_zero _).2 fun x e => M.faithful x fun σ => by simpa [combine_apply] using! congrFun e σ, by
    simp only [LinearMap.range_eq_map, ← M.span_f, map_span, ← range_comp', combine_act h, System.module]⟩

theorem f_one : S.f 1 = S.r := by rw [S.f_eq_char, char_one, Fintype.card_fin]

theorem r_pos (h : M.IsModuleOfSystem S) : 0 < S.r := Nat.pos_of_ne_zero fun z => by
  have : IsEmpty (Fin S.r) := z ▸ inferInstance
  have e : S.f = 0 := char_eq (by simp) (by simp)
  obtain ⟨i, n⟩ := Function.ne_iff.1 (M.independent.ne_zero 0)
  refine (isBasis h).1.ne_zero i ?_
  simpa [System.module, e, ← Pi.zero_def] using (isBasis h).2.le (subset_span ⟨i, rfl⟩)

theorem span_module : span ℚ_[ℓ] S.module = translates ⊤ S.f := by simp [System.module, translates]

theorem finrank_translates (ι : ℚ_[ℓ] →+* ℂ) {H} (l : k.fixingSubgroup ≤ H) :
    finrank ℚ_[ℓ] (translates H S.f) = k.fixingSubgroup.relIndex H * ∑ u ∈ parts k.fixingSubgroup (S.char ι), dim u ^ 2 :=
  (finrank_translates_along ι _).symm.trans (Characters.finrank_translates (S.isChar ι) l (relIndex_ne_zero _ _)).2

theorem good_iff : S.Good p ↔ inertia p ≤ k.fixingSubgroup ∧ IsGood ℓ S.f p :=
  ⟨fun h => ⟨h.inertia_le, h.1, h.2, (inertia_le_kernel S.continuous_f).2 fun _ i => mem_kernel_of_eq_one (ρ := S.ρ.toMonoidHom) (h.3 i).2⟩,
    fun ⟨l, h⟩ => ⟨h.1, h.2, fun i => ⟨l i.mem, (mem_kernel_char (ρ := S.ρ.toMonoidHom) S.semisimple).1 (h.3 i.mem)⟩⟩⟩

variable [Densities]

theorem exists_basis (S : System k ℓ) : ∃ s, ∃ b : GalQ → Fin s → ℤ_[ℓ], S.IsBasis b := by
  obtain ⟨_, h⟩ := S.isTrace.small
  have one : ∀ σ, ‖S.f σ‖ ≤ 1 := (Densities.chebotarev h).induction (fun σ ⟨_, _, h, f⟩ => let ⟨a, e, _⟩ := h σ f; e ▸ Padic.norm_int_le_one a)
    (isClosed_le S.continuous_f.norm continuous_const)
  let j := (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).compLeft GalQ
  have inj : Function.Injective j := Subtype.val_injective.comp_left
  have e : (S.module.comap j).map j = S.module := map_comap_eq_self (span_le.2 (range_subset_iff.2 fun g => ⟨fun σ => ⟨_, one (σ * g)⟩, rfl⟩))
  have : FiniteDimensional ℚ_[ℓ] (translates ⊤ S.f) := by
    obtain ⟨ι⟩ : Nonempty (ℚ_[ℓ] →+* ℂ) := inferInstance
    have := (Characters.finrank_translates (f := along ι S.f) (S.isChar ι) le_top (relIndex_ne_zero _ _)).1
    rwa [FiniteDimensional, ← rank_lt_aleph0_iff, translates_along, rank_along, span_eq, rank_lt_aleph0_iff] at this
  obtain ⟨F, l⟩ := Finset.exists_inf_le fun σ => (LinearMap.proj σ ∘ₗ (translates ⊤ S.f).subtype).ker
  have : Module.Finite ℤ_[ℓ] (S.module.comap j) := .of_injective (LinearMap.funLeft ℤ_[ℓ] ℤ_[ℓ] ((↑) : F → GalQ) ∘ₗ Submodule.subtype _) <|
    (injective_iff_map_eq_zero _).2 fun x z => Subtype.ext <| funext fun σ => Subtype.ext <|
      @l σ ⟨j x, span_module.le (subset_span x.2)⟩ (mem_finsetInf.2 fun τ m => congrArg Subtype.val (congrFun z ⟨τ, m⟩))
  let B := finBasis ℤ_[ℓ] (S.module.comap j)
  refine ⟨_, fun σ i => (B i).1 σ, B.linearIndependent.map' (j ∘ₗ Submodule.subtype _) (LinearMap.ker_eq_bot.2 (inj.comp Subtype.val_injective)), .trans ?_ e⟩
  conv_rhs => rw [← map_subtype_top (S.module.comap j), ← B.span_eq, map_span, map_span, ← range_comp, ← range_comp]
  rfl

theorem exists_coefs (pos : 0 < S.r) (h : S.IsBasis b) : ∃ M : Coefs ℓ, M.IsModuleOfSystem S ∧ M.t = 0 ∧ M.s = s ∧ HEq (M.form 0) b := by
  obtain ⟨inj, r⟩ := isBasis_iff.1 h
  have mem i := h.2.le (subset_span ⟨i, rfl⟩)
  have t i := span_module.le (subset_span (mem i))
  have st g : S.module ≤ S.module.comap (LinearMap.funLeft _ _ (· * g)) :=
    span_le.2 (range_subset_iff.2 fun g' => subset_span ⟨g * g', by ext; simp [mul_assoc]⟩)
  obtain ⟨A, e⟩ : ∃ A : GalQ → Matrix (Fin s) (Fin s) ℤ_[ℓ], ∀ σ g, b σ ᵥ* A g = b (σ * g) := by
    choose A e using fun g i => r.ge (st g (mem i))
    exact ⟨fun g => (of (A g))ᵀ, fun σ g => funext fun i => Subtype.ext ((combine_apply ..).symm.trans (congrFun (e g i) σ))⟩
  have u : Function.Injective fun (A : Matrix (Fin s) (Fin s) ℤ_[ℓ]) σ => b σ ᵥ* A := fun A B e =>
    ext_iff_mulVec.2 fun x => inj (funext fun σ => by simp only [combine_apply, dotProduct_mulVec, congrFun e σ])
  have c : Continuous b := continuous_pi fun i => continuous_induced_rng.2 (continuous_of_mem_translates (t i) S.continuous_f)
  obtain ⟨f, z⟩ := r.ge (subset_span ⟨1, rfl⟩)
  replace z σ : (b σ ⬝ᵥ f : ℤ_[ℓ]) = S.f σ := by simpa [combine_apply] using congrFun z σ
  refine ⟨⟨s, ⟨⟨⟨A, u (by simp [e])⟩, fun _ _ => u (by simp [← vecMul_vecMul, e, mul_assoc])⟩, ?_⟩, ?_, f, ?_, 0, fun _ => b 1, ?_, fun x i => inj ?_⟩,
    fun σ => show (b 1 ᵥ* A σ ⬝ᵥ f : ℤ_[ℓ]) = S.f σ by rw [e, z, one_mul], rfl, rfl, heq_of_eq (funext fun σ => (e 1 σ).trans (by simp))⟩
  · have : CompactSpace (Matrix (Fin s) (Fin s) ℤ_[ℓ]) := Pi.compactSpace
    exact (Continuous.isClosedEmbedding (by fun_prop) u).continuous_iff.2 (by simp only [Function.comp_def, e]; fun_prop)
  · refine S.isTrace.good.mono fun p g q σ m => u (funext fun τ => (e τ σ).trans ?_)
    exact (funext fun i => Subtype.ext (((g q).of_mem_translates (t i)).3 m τ)).trans (vecMul_one _).symm
  · refine map_injective_of_injective inj ?_
    rw [Submodule.map_top, r, map_span, ← range_comp]
    exact congrArg (span _ <| range ·) (funext₂ fun g σ => show combine b (A g *ᵥ f) σ = _ by rw [combine_apply, dotProduct_mulVec, e, z])
  · exact (linearIndependent_unique_iff (ι := Fin 1)).2 fun e => by simpa [e, f_one, pos.ne'] using (z 1).symm
  · ext σ; simpa [combine_apply, e] using (show b 1 ᵥ* A σ ⬝ᵥ x = 0 from i σ)

end Proof

open Proof in
instance links [Densities] : Links S := by
  have t : Tight S.ρ.toMonoidHom := isSemisimple_iff.1 S.semisimple
  have s ι : IsSemisimple (S.hom ι) := isSemisimple_iff.2 ((tight_map _ ι).2 t)
  refine { semisimple_map := s, good_iff, isBasis, r_pos, exists_coefs_of_basis := exists_coefs, mem_pieces := ?_, eventually_good := ?_,
           exists_central := fun ⟨m, c⟩ => ?_, finrank_entries := fun ι => ?_, exists_tensor := fun S' => ?_, exists_restrict := fun {k' _} l => ?_,
           exists_coefs := fun pos => ?_, coefs_good := fun {M} h p => ?_, s_eq := fun h ι => ?_ }
  · intro ι u
    rw [← S.char_hom]
    refine ⟨fun m => ?_, fun ⟨U, e⟩ => e ▸ (Characters.mem_pieces_iff_hom U.irreducible (s ι)).2 U.piece⟩
    obtain ⟨d, ρ, i, rfl⟩ := isIrr_of_mem m
    exact ⟨⟨d, ρ, i, (Characters.mem_pieces_iff_hom i (s ι)).1 m⟩, rfl⟩
  · filter_upwards [S.isTrace.good, eventually_inertia_le k] with p g l q using good_iff.2 ⟨l q, g q⟩
  · obtain ⟨a, rfl⟩ := mem_translates.1 (unit_mul c.1 ▸ unit_mul_mem (fun _ => S.isChar_f.eq_zero) m)
    refine ⟨spread a, support_spread, convolve_spread S.isChar_f.mem_classes, fun ι u m => ?_⟩
    rw [show (spread a).mapRange ι (map_zero ι) = spread (MonoidAlgebra.mapRingHom _ ι a) from (Finsupp.embDomain_mapRange ..).symm,
      convolve_spread (isIrr_of_mem m).isChar.mem_classes]
    exact exists_smul (f := along ι S.f) (S.isChar ι) (shift_along a ▸ ⟨fun σ m => by simp [c.1 σ m], fun g m σ => congrArg ι (c.2 g m σ)⟩) m
  · let E := Function.ExtendByZero.linearMap ℚ_[ℓ] ((↑) : k.fixingSubgroup → GalQ)
    have e i j : E (S.ρ · i j) = entry S.ρ.toMonoidHom (.single j i 1) := by
      refine (entry_eq S.ρ.toMonoidHom (f := Function.extend Subtype.val (S.ρ · i j) 0) (fun σ h => ?_) (by simp [trace_mul_single])).symm
      exact Function.extend_apply' _ _ σ (by rintro ⟨g, rfl⟩; exact h g.2)
    rw [(equivMapOfInjective E (Function.extend_injective Subtype.val_injective _) _).finrank_eq, map_span, ← range_comp']
    convert (finrank_translates (S := S) ι le_rfl).trans (by rw [Subgroup.relIndex_self, one_mul]) using 1
    refine congrArg (fun V : Submodule .. => finrank _ V) (le_antisymm (span_le.2 (range_subset_iff.2 fun i => e .. ▸ tight_iff.1 t _)) fun x m => ?_)
    obtain ⟨a, rfl⟩ := mem_translates.1 m
    rw [S.f_eq_char, shift_char]
    induction alg S.ρ.toMonoidHom a using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B a b => rw [map_add]; exact add_mem a b
    | h_std_basis i j c => rw [← mul_one c, ← smul_eq_mul, ← smul_single, map_smul]; exact smul_mem _ _ (subset_span ⟨(j, i), e ..⟩)
  · refine ⟨((tight_resize _ finProdFinEquiv).2 (t.tensor (π := S'.ρ.toMonoidHom) (isSemisimple_iff.1 S'.semisimple) Classical.ofNonempty)).system ?_,
      finProdFinEquiv, fun _ => rfl⟩
    rw [char_resize, char_eq (f := S.f * S'.f) (fun _ h => by simp [S.isChar_f.eq_zero h]) (by simp [System.f_eq_char, tensor, trace_kronecker])]
    exact S.isTrace.mul S'.isTrace le_rfl
  · refine ⟨(isSemisimple_iff.1 (semisimple_restrict (ρ := S.ρ.toMonoidHom) l S.semisimple)).system ?_, .refl _, fun _ => rfl⟩
    rw [char_eq (f := unit k'.fixingSubgroup * S.f) (fun _ h => by simp [unit_of_notMem h]) fun g => by
      rw [Pi.mul_apply, unit_of_mem g.2, one_mul]; exact (char_of_mem S.ρ (l g.2)).symm]
    exact (IsTrace.unit k'.fixingSubgroup_isOpen).mul S.isTrace l
  · obtain ⟨_, b, h⟩ := exists_basis S
    exact (exists_coefs pos h).imp fun _ h => ⟨h.1, h.2.1⟩
  · rw [good_iff, and_iff_right_of_imp fun g => g.3.trans (S.isChar_f.kernel_le (by simp [f_one, (r_pos h).ne']))]
    refine ⟨fun g => ⟨g.1, g.2, fun τ m σ => by simp [← h _, Coefs.form, g.3 τ m]⟩, fun g => ⟨g.1, g.2, fun τ m => ?_⟩⟩
    refine toLin'.injective (LinearMap.ext_on_range M.span_f fun σ => (isBasis_iff.1 (isBasis h)).1 ?_)
    simp only [toLin'_apply, mulVec_mulVec, ← map_mul, one_mul, combine_act h]
    exact funext fun _ => eq_of_mk_eq g.3 (by simpa)
  · rw [← Subgroup.relIndex_top_right, ← finrank_translates ι le_top, ← span_module, ← (isBasis h).2, span_span_of_tower,
      finrank_span_eq_card ((LinearIndependent.iff_fractionRing ℤ_[ℓ] ℚ_[ℓ]).1 (isBasis h).1), Fintype.card_fin]

end GaussianFoundations.SlidingFunctions.Systems
