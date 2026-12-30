import Gln.Results.AllFields.TensorMotives.MorphismLemmas
import Gln.Results.AllFields.TensorMotives.PowerSums

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

attribute [local irreducible] EtaleCohomologyTheory.W Variety.Coh Variety.pull Variety.mul Variety.one Variety.integral Variety.degree Variety.Product.cross Motive.π Motive.ρ Motive.Hom.app Alg gal χ

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] (K : TensorMotiveProperties k E) {v : Place E}

namespace PartsAux

open PartsLin

variable {M N : Motive k E} {w : ℤ} {g : Gal(Qb/k)}

variable (v M w g) in
def act : M.X.Coh v →ₗ[PadicAlgCl v.ℓ] M.X.Coh v := (exists_glue (K.ring.internal M.X v) fun i => if i + 2 * M.m = w then M.ρ v g ∘ₗ M.π v else 0).choose

variable (v M w g) in
def character : PadicAlgCl v.ℓ := LinearMap.trace _ _ (act K v M w g)

theorem act_apply {i x} (h : x ∈ M.X.degree v i) : act K v M w g x = if i + 2 * M.m = w then M.ρ v g (M.π v x) else 0 :=
  ((exists_glue (K.ring.internal M.X v) _).choose_spec i x h).trans (by split_ifs <;> rfl)

include K

theorem π_ρ (x) : M.π v (M.ρ v g x) = M.ρ v g (M.π v x) := by
  rw [K.basic.ρ, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, K.ring.galois_comm (K.basic.alg M), zpow_zero, one_smul]

theorem ρ_mem {i x} (h : x ∈ M.X.degree v i) : M.ρ v g x ∈ M.X.degree v i := by
  rw [K.basic.ρ]
  exact Submodule.smul_mem _ _ (K.ring.galois_mem _ v g i x h)

theorem ρ_one : M.ρ v 1 = .id := by rw [K.basic.ρ, (K.basic.χ v).1, (K.basic.gal _ v).1, one_zpow, one_smul]

theorem ρ_mul (g g') : M.ρ v (g * g') = M.ρ v g ∘ₗ M.ρ v g' := by
  rw [K.basic.ρ, K.basic.ρ, K.basic.ρ, ((K.basic.χ v).2 g g').2, (K.basic.gal _ v).2, mul_zpow, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]

theorem stable : ∀ x ∈ (M.X.degree v w).map (M.π v), M.ρ v g x ∈ (M.X.degree v w).map (M.π v) := by
  rintro _ ⟨y, h, rfl⟩
  exact ⟨_, ρ_mem K h, π_ρ K y⟩

theorem degree_ext₂ {X Y : Variety k} {A : Type} [AddCommGroup A] [Module (PadicAlgCl v.ℓ) A] {f f' : X.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v →ₗ[PadicAlgCl v.ℓ] A}
    (h : ∀ i : ℕ, ∀ x ∈ X.degree v i, ∀ j : ℕ, ∀ y ∈ Y.degree v j, f x y = f' x y) (x y) : f x y = f' x y :=
  LinearMap.congr_fun₂ (K.degree_ext fun i x hx => K.degree_ext (h i x hx)) x y

theorem powerSum_part {n} {R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl v.ℓ)} (h : M.IsPart v w R) (s) : powerSum s (R g).val.charpoly.roots = character K v M w (g ^ s) := by
  obtain ⟨ι, inj, range, eq⟩ := h
  have := K.ring.finite M.X v
  have zero : ι.range.mkQ ∘ₗ act K v M w (g ^ s) = 0 := K.degree_ext fun i x h => (Submodule.Quotient.mk_eq_zero _).2 <| by
    rw [act_apply K h, range]
    split_ifs with c
    · exact stable K _ ⟨x, eq_sub_of_add_eq c ▸ h, rfl⟩
    · exact zero_mem _
  rw [powerSum_roots, ← Units.val_pow_eq_pow_val, ← map_pow]
  refine (trace_eq inj (fun y => (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun zero y)) fun x => ?_).symm
  obtain ⟨y, h, e⟩ := range.le (LinearMap.mem_range_self ι x)
  rw [Matrix.toLin'_apply, eq, ← e, act_apply K (K.π_mem M h), ite_eq_left (sub_add_cancel ..), K.π_π]

theorem character_zero (h : w ∉ Finset.Icc (2 * M.m) (2 * M.X.d + 2 * M.m)) : character K v M w g = 0 := by
  have zero : act K v M w g = 0 := K.degree_ext fun i x m => by
    rw [act_apply K m]
    split_ifs with c
    · rw [Finset.mem_Icc] at h
      rw [K.ring.degree_bot _ v i (.inr (by omega)), Submodule.mem_bot] at m
      rw [m, map_zero, map_zero, map_zero]
    · rfl
  rw [character, zero, map_zero]

theorem act_π : act K v M w g ∘ₗ M.π v = act K v M w g := K.degree_ext fun i x h => by
  rw [LinearMap.comp_apply, act_apply K h, act_apply K (K.π_mem M h), K.π_π]

theorem character_retract (u : M.Hom N) (u' : N.Hom M) (h : u'.app v ∘ₗ u.app v = M.π v) : LinearMap.trace _ _ (act K v N w g ∘ₗ u.app v ∘ₗ u'.app v) = character K v M w g := by
  have := K.ring.finite M.X v
  have := K.ring.finite N.X v
  have e : act K v N w g ∘ₗ u.app v = u.app v ∘ₗ act K v M w g := K.degree_ext fun i x m => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, act_apply K m, act_apply K (K.ring.graded (K.basic.alg_app u) v i x m), apply_ite (u.app v), K.app_ρ, K.app_π, K.π_app, map_zero]
    exact if_congr (by omega) rfl rfl
  rw [← LinearMap.comp_assoc, e, LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.comp_assoc, h, act_π, character]

theorem character_twist (n : ℤ) : character K v (M.twist n) (w + 2 * n) g = χ v g ^ n * character K v M w g := by
  have key {T r p : M.X.Coh v →ₗ[PadicAlgCl v.ℓ] M.X.Coh v} (h : ∀ {i x}, x ∈ M.X.degree v i → T x = if i + 2 * (M.m + n) = w + 2 * n then r (p x) else 0)
      (ρ : r = χ v g ^ (M.m + n) • gal M.X v g) (π : p = M.π v) : LinearMap.trace _ _ T = χ v g ^ n * character K v M w g := by
    rw [add_comm, zpow_add₀ ((K.basic.χ v).2 g g).1, ← smul_smul, ← K.basic.ρ] at ρ
    have e : T = χ v g ^ n • act K v M w g := K.degree_ext fun i x m => by
      rw [LinearMap.smul_apply, h m, act_apply K m, smul_ite, smul_zero, π, ρ, LinearMap.smul_apply]
      exact if_congr (by omega) rfl rfl
    rw [e, map_smul, character, smul_eq_mul]
  exact key (act_apply K (M := M.twist n)) (K.basic.ρ (M.twist n) v g) (K.basic.twist_π M n v)

theorem χ_pow (s : ℕ) : χ v (g ^ s) = χ v g ^ s := map_pow (⟨⟨χ v, (K.basic.χ v).1⟩, fun g g' => ((K.basic.χ v).2 g g').2⟩ : Gal(Qb/k) →* _) g s

variable [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]
  {φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N} {Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X} (P : Pinned φ Q)

include P

theorem character_comp (u : M ⟶ N) (u' : N ⟶ M) (h : u ≫ u' = 𝟙 M) : LinearMap.trace _ _ (act K v N w g ∘ₗ (φ _ _ (u' ≫ u)).app v) = character K v M w g := by
  rw [P.comp, character_retract K _ _ (by rw [← P.comp, h, P.id])]

theorem character_iso (e : M ≅ N) : character K v M w g = character K v N w g := by
  rw [← character_comp K P e.hom e.inv e.hom_inv_id, e.inv_hom_id, P.id, act_π, character]

theorem character_sum [HasBinaryBiproduct M N] : character K v (M ⊞ N) w g = character K v M w g + character K v N w g := by
  rw [← character_comp K P _ _ (biprod.inl_fst (X := M) (Y := N)), ← character_comp K P _ _ (biprod.inr_snd (X := M) (Y := N)), ← map_add, ← LinearMap.comp_add, ← P.app_add,
    biprod.total, P.id, act_π, character]

theorem ρ_cross (x y) : (M ⊗ N).ρ v g ((Q M N).cross v x y) = (Q M N).cross v (M.ρ v g x) (N.ρ v g y) := by
  simp only [K.basic.ρ, LinearMap.smul_apply, K.gal_cross, map_smul, smul_smul, P.tensor_m, zpow_add₀ ((K.basic.χ v).2 g g).1, mul_comm]

theorem character_tensor : character K v (M ⊗ N) w g = ∑ a ∈ Finset.Icc (2 * M.m) (2 * M.X.d + 2 * M.m), character K v M a g * character K v N (w - a) g := by
  have := K.ring.finite M.X v
  have := K.ring.finite N.X v
  have := K.ring.finite (M ⊗ N).X v
  refine trace_cross (K.products.kunneth (Q M N) v) fun x y => (degree_ext₂ K (f := ((Q M N).cross v).compr₂ (act K v _ w g))
    (f' := ∑ a ∈ Finset.Icc (2 * M.m) (2 * M.X.d + 2 * M.m), ((Q M N).cross v).compl₁₂ (act K v M a g) (act K v N (w - a) g)) (fun i x hx j y hy => ?_) x y).trans
    (by simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply])
  rcases lt_or_ge (2 * M.X.d : ℤ) i with c | c
  · rw [K.ring.degree_bot _ v i (.inr c), Submodule.mem_bot] at hx
    rw [hx, map_zero, map_zero]
  rw [LinearMap.compr₂_apply, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_eq_single_of_mem (i + 2 * M.m) (Finset.mem_Icc.2 (by omega)) fun a _ ne => by
    rw [LinearMap.compl₁₂_apply, act_apply K hx, ite_eq_right ne.symm, map_zero, LinearMap.zero_apply], LinearMap.compl₁₂_apply, act_apply K hx, act_apply K hy, act_apply K (K.cross_mem _ hx hy), ite_eq_left rfl,
    apply_ite ((Q M N).cross v _), map_zero, P.tensor_π, ρ_cross K P, P.tensor_m]
  exact if_congr (by omega) rfl rfl

theorem character_pairing (u : N ⊗ M ⟶ 𝟙_ _) {B : N.X.Coh v →ₗ[PadicAlgCl v.ℓ] M.X.Coh v →ₗ[PadicAlgCl v.ℓ] PadicAlgCl v.ℓ} (bij : Function.Bijective B)
    (adjoint : ∀ x y, B (N.π v x) y = B x (M.π v y)) (ev : ∀ x y, (φ _ _ u).app v ((Q N M).cross v x y) = B x (M.π v y) • Variety.one _ v) :
    character K v N w g = character K v M (-w) g⁻¹ := by
  have := K.ring.finite M.X v
  have := K.ring.finite N.X v
  have int (x y) : B x (M.π v y) = Variety.integral _ v ((φ _ _ u).app v ((Q N M).cross v x y)) := by
    rw [ev, map_smul, ((K.examples.scalars _ P.unit.1 P.unit.2.1).1 v).1, smul_eq_mul, mul_one]
  have inv (x y) : B (N.ρ v g x) (M.π v (M.ρ v g y)) = B x (M.π v y) := by
    rw [int, int, ← ρ_cross K P, K.app_ρ, ev, map_smul, K.basic.ρ, P.unit.2.2.1, zpow_zero, one_smul, K.ring.galois_one]
  refine trace_pairing bij (degree_ext₂ K (f := B.compl₂ (act K v M (-w) g⁻¹)) (f' := B ∘ₗ act K v N w g) fun i x hx j y hy => ?_)
  have e : B (N.ρ v g (N.π v x)) y = B x (M.π v (M.ρ v g⁻¹ y)) := by
    rw [← π_ρ K, adjoint, ← inv x, ← LinearMap.comp_apply (M.ρ v g), ← ρ_mul K, mul_inv_cancel, ρ_one K, LinearMap.id_apply]
  have zero c := (int ..).trans (K.ring.integral_zero _ v _ c _ (K.ring.graded (K.basic.alg_app (φ _ _ u)) v _ _ (K.cross_mem (Q N M) hx (ρ_mem K (g := g⁻¹) hy))))
  rw [P.tensor_m, P.unit.2.1, P.unit.2.2.1] at zero
  rw [LinearMap.compl₂_apply, LinearMap.comp_apply, act_apply K hy, act_apply K hx, ← π_ρ K y]
  split_ifs with c c' c'
  · exact e.symm
  · rw [zero (by omega), map_zero, LinearMap.zero_apply]
  · rw [e, zero (by omega), map_zero]
  · rw [map_zero, map_zero, LinearMap.zero_apply]

theorem character_dual (D : Duals φ Q) [p : ExactPairing M N] : character K v N w g = character K v M (-w) g⁻¹ := by
  obtain ⟨q, a, b, adjoint, p', ev⟩ := D M
  obtain ⟨B, bij, eq⟩ : ∃ B : M.X.Coh v →ₗ[PadicAlgCl v.ℓ] M.X.Coh v →ₗ[PadicAlgCl v.ℓ] PadicAlgCl v.ℓ, Function.Bijective B ∧ ∀ x y, B x y = M.X.integral v (M.X.mul v x y) := by
    have := K.ring.finite M.X v
    have inj : Function.Injective ((M.X.mul v).compr₂ (M.X.integral v)) := (injective_iff_map_eq_zero _).2 fun x h => (K.ring.perfect _ v x).1 (LinearMap.congr_fun h)
    exact ⟨_, ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 inj⟩, fun _ _ => rfl⟩
  exact (character_iso K P (rightDualIso p p')).trans (character_pairing K P (ε_ M _) bij (fun x y => (eq ..).trans ((adjoint v x y).trans (eq ..).symm))
    fun x y => (ev v x y).trans (congrArg (· • _) (eq ..).symm))

end PartsAux

open PartsLin PartsAux

include K

theorem exists_part (M : Motive k E) (v : Place E) (w : ℤ) : ∃ n R, M.IsPart v w (n := n) R :=
  have := K.ring.finite M.X v
  exists_matrices ⟨⟨M.ρ v, ρ_one K⟩, ρ_mul K⟩ _ fun _ => stable K

variable [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]
  {φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N} {Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X}

theorem parts (P : Pinned φ Q) (D : Duals φ Q) [HasBinaryBiproducts (Motive k E)] : Parts (k := k) (E := E) := fun v => by
  choose n R part using fun M => exists_part K M v
  have monic (M w g) := (R M w g).val.charpoly_monic
  have sum (M w g) := powerSum_part K (g := g) (part M w)
  have zero (M : Motive k E) (w g) (h : w ∉ Finset.Icc (2 * M.m) (2 * M.X.d + 2 * M.m)) : (R M w g).val.charpoly.roots = 0 := ext_powerSum fun s => by
    rw [sum, character_zero K h, map_zero]
  refine ⟨fun M w g => (R M w g).val.charpoly, fun M w _ _ h g => ext_roots (Matrix.charpoly_monic _) (monic ..) (ext_powerSum fun s => by rw [sum, powerSum_part K h]), monic,
    fun M => (Finset.finite_toSet _).subset fun w => not_imp_comm.1 fun h => funext fun g => ext_roots (monic ..) Polynomial.monic_one ((zero M w g h).trans Polynomial.roots_one.symm),
    fun M N ⟨e⟩ => funext₂ fun w g => ext_roots (monic ..) (monic ..) (ext_powerSum fun s => by rw [sum, sum, character_iso K P e]),
    fun M N => funext₂ fun w g => ext_roots (monic ..) ((monic M w g).mul (monic N w g)) (ext_powerSum fun s => ?_), fun M N w g => ext_powerSum fun s => ?_,
    fun M N _ w g => ext_roots (monic ..) (monic ..) (ext_powerSum fun s => by rw [sum, sum, character_dual K P D (M := M), inv_pow]),
    fun M n w g => ext_powerSum fun s => by rw [powerSum_map, sum, sum, character_twist, χ_pow K, ← zpow_natCast, zpow_comm, zpow_natCast]⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Polynomial.roots_mul ((monic M w g).mul (monic N w g)).ne_zero, map_add, sum, sum, sum, character_sum K P]
  · rw [finsum_eq_sum_of_support_subset _ fun a => not_imp_comm.1 fun h => congrArg (Multiset.bind · _) (zero M a g h), map_sum, sum, character_tensor K P]
    simp only [powerSum_bind, sum]

end MainClauses.ArithmeticGeometry.Chow.Tensor
