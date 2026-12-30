import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.HomologyAndWeil
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.BaseChange
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.ShimuraTaniyamaStatements
import Gln.Results.Clauses.AbelianVarieties.TateModules.SimpleFactor

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open Matrix Filter Topology

section
open MainClauses.AbelianCuspForms

structure Leaves : Prop where
  lattice : St_lattice
  index : St_index
  factor : St_simple_factor
  part : St_simple_part
  compatible : St_compatible
  shimuraTaniyama : ShimuraTaniyamaFormula

theorem leaves (h : ShtukaTheory.Abelian.NumberFieldAbelianVarietyTheorems) : Leaves :=
  have hP : MainClauses.AbelianCuspForms.CitedAbelianVarietyFacts := MainClauses.AbelianCuspForms.citedAbelianVarietyFacts_of_cited h
  have hC := homology_and_weil_holds.classical
  have lat := lattice hP hC coordinates induced
  have cen := centre_field (division hC) lat end_free
  have ind := index lat (division hC) cen end_free (square tensor_simple)
  have fal := faltings hP coordinates extend_semisimple commutant_extend
  have con := constituent lat (division hC) cen end_free fal
    (isotypic eigenspaces (matrix_units eigenspaces tensor_simple)) induced
  have uni := constituent_unique induced schur
  ⟨lat, ind, simple_factor hC induced lat, simple_part cen ind con eigenspaces lat schur induced «section» uni,
    compatible (power_traces homology_and_weil_holds.weil coordinates lat induced cen eigenspaces ind con uni)
      (power_sums MainClauses.IntegralRep.trace_pow) ind con uni,
    homology_and_weil_holds.shimuraTaniyama hP (frobenius_exists MainClauses.IntegralRep.frobenius)⟩

variable {G k : Type} [Field k] {m n : ℕ}

theorem exists_rep [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace k] [IsTopologicalRing k]
    (R : G →* Matrix (Fin n) (Fin n) k) (hR : Continuous R) (b : G → Matrix (Fin m) (Fin m) k)
    (J : Matrix (Fin n) (Fin m) k) (hJ : Function.Injective J.mulVec) (h : ∀ g, R g * J = J * b g) :
    ∃ t : G →ₜ* GL (Fin m) k, ∀ g, (t g).val = b g := by
  obtain ⟨L, hL⟩ := (Matrix.toLin' J).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hJ)
  have q : LinearMap.toMatrix' L * J = 1 := by
    rw [← LinearMap.toMatrix'_toLin' J, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e (g) : b g = LinearMap.toMatrix' L * (R g * J) := by rw [h, ← Matrix.mul_assoc, q, Matrix.one_mul]
  let B : G →* Matrix (Fin m) (Fin m) k :=
    { toFun := b
      map_one' := by rw [e, map_one, Matrix.one_mul, q]
      map_mul' x y := by
        rw [e, map_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc (R x), ← Matrix.mul_assoc, ← e] }
  have c : Continuous b := by
    rw [funext e]
    exact continuous_const.matrix_mul (hR.matrix_mul continuous_const)
  exact ⟨⟨B.toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩, fun _ => rfl⟩

theorem irreducible_of_span [NeZero m] (t : G → GL (Fin m) k)
    (h : Submodule.span k (Set.range fun g => (t g).val) = ⊤) : MainClauses.AbelianCuspForms.Irreducible t := by
  refine ⟨NeZero.pos m, fun V hV => or_iff_not_imp_left.2 fun ne => eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff V).1 ne
  have all (M : Matrix (Fin m) (Fin m) k) : M *ᵥ x ∈ V := by
    have : M ∈ Submodule.span k (Set.range fun g => (t g).val) := h ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem _ k => obtain ⟨g, rfl⟩ := k; exact hV g x hx
    | zero => simp
    | add _ _ _ _ a b => rw [add_mulVec]; exact V.add_mem a b
    | smul c _ _ a => rw [smul_mulVec]; exact V.smul_mem c a
  obtain ⟨f, hf⟩ := LinearMap.exists_extend_of_notMem (p := ⊥) (0 : (⊥ : Submodule k (Fin m → k)) →ₗ[k] (Fin m → k))
    (v := x) (by simpa using x0) y
  have := all (LinearMap.toMatrix' f)
  rwa [LinearMap.toMatrix'_mulVec, hf.2] at this

end

open ShtukaTheory.Abelian

theorem exists_closureEquiv (K : Type) [Field K] [NumberField K] [Algebra K Qbar] :
    Nonempty (AlgebraicClosure K ≃ₐ[K] Qbar) :=
  have : IsAlgClosure K Qbar := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  ⟨IsAlgClosure.equiv K _ _⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem u5b : U5b ℓ := by
  intro pub m _ κ β hβ sp
  have l := leaves pub
  obtain ⟨K, _, hK⟩ := u1c ℓ m β hβ
  obtain ⟨A, n, τ, i, ⟨S⟩, inj, hi⟩ := hK K ‹_› le_rfl
  have : NumberField K := {}
  obtain ⟨ι⟩ := exists_closureEquiv K
  let ρ : Representation ℚ_[ℓ] (MainClauses.AbelianCuspForms.GaloisGroup K) (Fin n → ℚ_[ℓ]) := τ.comp ι.autCongr.toMonoidHom
  obtain ⟨S'⟩ := u1b ℓ K _ _ ι.symm A _ τ ρ
    (fun σ => congrArg τ (ι.autCongr.apply_symm_apply σ)) S
  obtain ⟨T, e, -, he⟩ := (MainClauses.AbelianCuspForms.coordinates K ℓ _).2 _ ρ (MainClauses.AbelianCuspForms.Bridge.tateToCol S')
  obtain ⟨Λ⟩ := l.lattice K (MainClauses.AbelianCuspForms.Bridge.toCol A)
  have cont : Continuous T.ρ := ((Λ.tate ℓ).2 T).1
  set f := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
  let E := LinearMap.toMatrix' e.toLinearMap
  have hE (σ) : (T.ρ σ).val * E = E * LinearMap.toMatrix' (ρ σ) := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_toLin' (T.ρ σ).val, ← LinearMap.toMatrix'_comp]
    exact congrArg _ (LinearMap.ext fun a => (he σ a).symm)
  have inv : (LinearMap.toMatrix' e.symm.toLinearMap).map f * E.map f = 1 := by
    rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]; simp
  have injJ : Function.Injective (E.map f * i).mulVec := fun x y h => inj <| by
    have := congrArg ((LinearMap.toMatrix' e.symm.toLinearMap).map f).mulVec h
    rwa [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, inv, Matrix.one_mul] at this
  let g : MainClauses.AbelianCuspForms.GaloisGroup K → GalQ := fun σ => (ι.autCongr σ).restrictScalars ℚ
  have hJ (σ) : (T.ρ σ).val.map f * (E.map f * i) = E.map f * i * β (g σ) := by
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, hE, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    exact congrArg _ (hi (ι.autCongr σ) (g σ) fun _ => rfl)
  obtain ⟨t, ht⟩ := exists_rep (f.mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp T.ρ))
    ((Units.continuous_val.comp cont).matrix_map (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) :) (fun σ => β (g σ)) _ injJ hJ
  have irr : MainClauses.AbelianCuspForms.Irreducible t := by
    refine irreducible_of_span t (eq_top_iff.2 ((sp _ (K.fixingSubgroup_isOpen.mem_nhds K.fixingSubgroup.one_mem)).ge.trans
      (Submodule.span_mono ?_)))
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨ι.autCongr.symm (K.fixingSubgroupEquiv ⟨γ, hγ⟩), (ht _).trans (congrArg β ?_)⟩
    simp only [g, MulEquiv.apply_symm_apply]
    rfl
  have emb : MainClauses.AbelianCuspForms.Embeds t T.bar := ⟨Matrix.toLin' (E.map f * i), injJ, fun σ x => by
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, mulVec_mulVec, ht, ← hJ]; rfl⟩
  obtain ⟨B, U, hB, emb'⟩ := l.factor K ℓ m _ T t irr emb
  obtain ⟨P, ψ, d, hψ, con⟩ := l.part K ℓ m κ B U t hB irr emb'
  refine ⟨K, _, ‹_›, _, ι, P, ψ, d, t, hψ, con, .of_forall fun γ σ h => (congrArg β ?_).trans (ht σ).symm⟩
  ext a
  obtain ⟨x, rfl⟩ := ι.surjective a
  simp [g, ← h]

end AbelianMotives.ClassicalResults₂.Hodge
