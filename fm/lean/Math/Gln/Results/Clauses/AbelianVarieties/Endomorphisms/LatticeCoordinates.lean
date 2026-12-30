import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.TateModules.InducedMatrix

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Topology

namespace TateLatticeCoordinates
variable {ℓ : ℕ} [Fact ℓ.Prime] {n n' : ℕ} {M M' : Type} [Group M] [Group M']

def add (S : Coord ℓ n M) : (Fin n → ℚ_[ℓ]) →+ Additive M :=
  AddMonoidHom.mk' (fun x => Additive.ofMul (S.p (.ofAdd x))) fun a b => by rw [ofAdd_add, map_mul, ofMul_mul]

theorem p_eq_iff (S : Coord ℓ n M) (x y : Fin n → ℚ_[ℓ]) : S.p (.ofAdd x) = S.p (.ofAdd y) ↔ ∀ i, ‖x i - y i‖ ≤ 1 := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, S.ker]
  rfl

theorem unique (S : Coord ℓ n M) (T : Coord ℓ n' M') (u : M → M') (F F' : Matrix (Fin n') (Fin n) ℚ_[ℓ])
    (h : S.Induces T u F) (h' : S.Induces T u F') : F = F' :=
  InducedTateMatrix.matrix_unique (add T) T.ker F F' fun x => congrArg Additive.ofMul ((h x).trans (h' x).symm)

theorem exists_induces (S : Coord ℓ n M) (T : Coord ℓ n' M') (u : M →* M') : ∃ F, S.Induces T u F := by
  let f : (Fin n → ℚ_[ℓ]) →+ Additive M' :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (u (S.p (.ofAdd x)))) fun a b => by rw [ofAdd_add, map_mul, map_mul, ofMul_mul]
  obtain ⟨F, hF⟩ := InducedTateMatrix.exists_matrix (add T) T.ker f
    (fun x hx => by
      change u (S.p (.ofAdd x)) = 1
      rw [(S.ker x).2 hx, map_one])
    (fun x => by
      obtain ⟨k, hk⟩ := (S.range (S.p (.ofAdd x))).1 ⟨_, rfl⟩
      obtain ⟨w, hw⟩ := (T.range (u (S.p (.ofAdd x)))).2 ⟨k, by rw [← map_pow, hk, map_one]⟩
      exact ⟨w.toAdd, congrArg Additive.ofMul hw⟩)
  exact ⟨F, fun x => congrArg Additive.toMul (hF x)⟩

theorem dvd_of_norm (k : ℕ) (a : ℤ) (c : ℚ_[ℓ]) (h : (ℓ : ℚ_[ℓ]) ^ k * c = a) (hc : ‖c‖ ≤ 1) : (ℓ : ℤ) ^ k ∣ a := by
  rw [← Padic.norm_int_le_pow_iff_dvd, ← h, norm_mul, norm_pow, Padic.norm_p, _root_.zpow_neg, _root_.zpow_natCast, inv_pow]
  exact mul_le_of_le_one_right (by positivity) hc

theorem card_torsion (S : Coord ℓ n M) : Nat.card {y : M // y ^ ℓ = 1} = ℓ ^ n := by
  have hl : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hpow : ∀ x : Fin n → ℚ_[ℓ], S.p (.ofAdd x) ^ ℓ = 1 ↔ ∀ i, ‖(ℓ : ℚ_[ℓ]) * x i‖ ≤ 1 := fun x => by
    rw [← map_pow, ← ofAdd_nsmul, S.ker]
    simp only [Pi.smul_apply, nsmul_eq_mul]
  let f : (Fin n → Fin ℓ) → {y : M // y ^ ℓ = 1} := fun a => ⟨S.p (.ofAdd fun i => ((a i : ℕ) : ℚ_[ℓ]) / ℓ), (hpow _).2 fun i => by
    rw [mul_div_cancel₀ _ hl]
    exact_mod_cast Padic.norm_int_le_one (p := ℓ) ((a i : ℕ) : ℤ)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => funext fun i => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have h := (p_eq_iff S _ _).1 (congrArg Subtype.val hab) i
      have hd := dvd_of_norm 1 (((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ)) _ (by push_cast; field_simp) h
      rw [pow_one] at hd
      have h0 := Int.eq_zero_of_abs_lt_dvd hd (by have := (a i).2; have := (b i).2; rw [abs_lt]; constructor <;> omega)
      exact Fin.ext (by omega)
    · obtain ⟨x, rfl⟩ := (S.range y).2 ⟨1, by rwa [pow_one]⟩
      have hx := (hpow x.toAdd).1 hy
      let z : Fin n → ℤ_[ℓ] := fun i => ⟨_, hx i⟩
      refine ⟨fun i => ⟨PadicInt.appr (z i) 1, by simpa using PadicInt.appr_lt (z i) 1⟩, Subtype.ext ((p_eq_iff S _ x.toAdd).2 fun i => ?_)⟩
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec 1 (z i))
      have h := congrArg (fun t : ℤ_[ℓ] => (t : ℚ_[ℓ])) hw
      simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub] at h
      have hz : (z i : ℚ_[ℓ]) = ℓ * x.toAdd i := rfl
      have : ((PadicInt.appr (z i) 1 : ℕ) : ℚ_[ℓ]) / ℓ - x.toAdd i = -(w : ℚ_[ℓ]) := by
        field_simp
        linear_combination h + hz
      rw [this, norm_neg]
      exact w.2
  rw [← Nat.card_eq_of_bijective f hf]
  simp

variable (ℓ) in
def away : Subring ℚ where
  carrier := {w | ∃ (k : ℕ) (a : ℤ), (ℓ : ℚ) ^ k * w = a}
  mul_mem' := fun ⟨k, a, h⟩ ⟨k', a', h'⟩ => ⟨k + k', a * a', by push_cast; rw [← h, ← h']; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := fun ⟨k, a, h⟩ ⟨k', a', h'⟩ => ⟨k + k', ℓ ^ k' * a + ℓ ^ k * a', by push_cast; rw [← h, ← h']; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨k, a, h⟩ => ⟨k, -a, by push_cast; rw [← h]; ring⟩

theorem int_of_norm {w : ℚ} (hw : w ∈ away ℓ) (h : ‖(w : ℚ_[ℓ])‖ ≤ 1) : ∃ a : ℤ, w = a := by
  have hl : (ℓ : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨k, a, ha⟩ := hw
  obtain ⟨b, rfl⟩ := dvd_of_norm k a (w : ℚ_[ℓ]) (by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[ℓ]) ha) h
  exact ⟨b, mul_left_cancel₀ (pow_ne_zero k hl) (by rw [ha]; push_cast; rfl)⟩

theorem exists_approx (c : ℚ_[ℓ]) : ∃ w ∈ away ℓ, ‖c - (w : ℚ)‖ ≤ 1 := by
  have hl : (ℓ : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨a, k, z, hz, rfl⟩ := InducedTateMatrix.exists_split c
  refine ⟨a * ((ℓ : ℚ) ^ k)⁻¹, ⟨k, a, by push_cast; field_simp⟩, ?_⟩
  push_cast
  rwa [add_sub_cancel_left]

variable {K : Type} [Field K]

def specGal (σ : GaloisGroup K) : specAlong (algebraMap K (AlgebraicClosure K)) ⟶ specAlong (algebraMap K (AlgebraicClosure K)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact σ.commutes x)

theorem specGal_one : specGal (1 : GaloisGroup K) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  exact Spec.map_id _

theorem specGal_mul (σ τ : GaloisGroup K) : specGal (σ * τ) = specGal σ ≫ specGal τ := by
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl

theorem stabiliser_nhds (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] (y : specAlong (algebraMap K (AlgebraicClosure K)) ⟶ X) :
    ∀ᶠ σ : GaloisGroup K in 𝓝 1, specGal σ ≫ y = y := by
  let y₀ : Spec (.of (AlgebraicClosure K)) ⟶ X.left := y.left
  obtain ⟨i, x, hx⟩ := X.left.affineOpenCover.openCover.exists_eq (y₀ (IsLocalRing.closedPoint _))
  let R : CommRingCat := X.left.affineOpenCover.X i
  let j : Spec R ⟶ X.left := X.left.affineOpenCover.f i
  have : IsOpenImmersion j := X.left.affineOpenCover.map_prop i
  have hr : Set.range y₀ ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    exact ⟨x, by rw [Subsingleton.elim t (IsLocalRing.closedPoint _)]; exact hx⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift j y₀ hr)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (j ≫ X.hom)
  have hy : Spec.map φ ≫ j = y₀ := by rw [hφ, IsOpenImmersion.lift_fac]
  have hft : ψ.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hψ]
    infer_instance
  have hc : ψ ≫ φ = CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, ← Category.assoc, hy]
    exact Over.w y
  let : Algebra K R := ψ.hom.toAlgebra
  let φ' : R →ₐ[K] AlgebraicClosure K := ⟨φ.hom, fun a => congrArg (fun f => f.hom a) hc⟩
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType K R from hft).out
  have hopen : ∀ᶠ σ : GaloisGroup K in 𝓝 1, ∀ r ∈ s, σ (φ' r) = φ' r :=
    (eventually_all_finset s).2 fun r _ => (stabilizer_isOpen_of_isIntegral (K := K) (φ' r)).mem_nhds (Subgroup.one_mem _)
  filter_upwards [hopen] with σ hσ
  have he : (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp φ' = φ' := AlgHom.ext_of_adjoin_eq_top hs fun r hr => hσ r hr
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ y₀ = y₀
  rw [← hy, ← Category.assoc, ← Spec.map_comp]
  congr 2
  ext r
  exact DFunLike.congr_fun he r

def act (A : AbelianVariety K) (σ : GaloisGroup K) : A.BarPt →* A.BarPt :=
  MonoidHom.mk' (fun y => specGal σ ≫ y) fun a b => MonObj.comp_mul _ a b

end TateLatticeCoordinates

theorem lift : St_lift := by
  intro ℓ _ n n' M M' _ _ S T u
  refine ⟨?_, fun F hF i j => ?_, TateLatticeCoordinates.card_torsion S⟩
  · obtain ⟨F, hF⟩ := TateLatticeCoordinates.exists_induces S T u
    exact ⟨F, hF, fun F' hF' => TateLatticeCoordinates.unique S T u _ _ hF' hF⟩
  · have h1 : S.p (.ofAdd (Pi.single j 1)) = 1 := (S.ker _).2 fun a => by
      by_cases h : a = j
      · subst h; simp
      · simp [h]
    have h := hF (Pi.single j 1)
    rw [h1, map_one, T.ker] at h
    simpa using h i

theorem lattice_coord : St_lattice_coord := by
  intro ℓ _ n M _ e hker hrange
  choose w hw hw' using TateLatticeCoordinates.exists_approx (ℓ := ℓ)
  have key : ∀ (x : Fin n → ℚ_[ℓ]) (v : Fin n → ℚ), (∀ i, v i ∈ TateLatticeCoordinates.away ℓ) → (∀ i, ‖x i - v i‖ ≤ 1) →
      e (.ofAdd fun i => w (x i)) = e (.ofAdd v) := fun x v hv hx => by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, hker]
    refine fun i => TateLatticeCoordinates.int_of_norm (sub_mem (hw _) (hv i)) ?_
    have : (((fun i => w (x i)) - v : Fin n → ℚ) i : ℚ_[ℓ]) = (x i - v i) + -(x i - w (x i)) := by
      simp only [Pi.sub_apply]; push_cast; ring
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le (hx i) (by rw [norm_neg]; exact hw' _))
  let p : Multiplicative (Fin n → ℚ_[ℓ]) →* M := MonoidHom.mk' (fun x => e (.ofAdd fun i => w (x.toAdd i))) fun x y => by
    rw [← map_mul, ← ofAdd_add]
    refine key _ _ (fun i => add_mem (hw _) (hw _)) fun i => ?_
    have : (x * y).toAdd i - (((fun i => w (x.toAdd i)) + fun i => w (y.toAdd i) : Fin n → ℚ) i : ℚ) = (x.toAdd i - w (x.toAdd i)) + (y.toAdd i - w (y.toAdd i)) := by
      simp only [Pi.add_apply, toAdd_mul]; push_cast; ring
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le (hw' _) (hw' _))
  have hp : ∀ x : Fin n → ℚ_[ℓ], p (.ofAdd x) = e (.ofAdd fun i => w (x i)) := fun _ => rfl
  have hpow : ∀ (v : Fin n → ℚ) (m : ℕ), e (.ofAdd v) ^ ℓ ^ m = 1 ↔ ∀ i, ∃ a : ℤ, (ℓ : ℚ) ^ m * v i = a := fun v m => by
    rw [← map_pow, ← ofAdd_nsmul, hker]
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  refine ⟨⟨p, fun x => ⟨fun h i => ?_, fun h => ?_⟩, fun y => ⟨?_, ?_⟩⟩, fun u r hu x => ?_⟩
  · obtain ⟨a, ha⟩ := (hker _).1 ((hp x).symm.trans h) i
    have : x i = (x i - w (x i)) + (a : ℚ_[ℓ]) := by rw [show w (x i) = a from ha]; push_cast; ring
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le (hw' _) (Padic.norm_int_le_one a))
  · rw [hp, key x 0 (fun _ => zero_mem _) (by simpa using h), ofAdd_zero, map_one]
  · rintro ⟨x, rfl⟩
    choose k a hk using fun i => hw (x.toAdd i)
    refine ⟨∑ i, k i, (hpow _ _).2 fun i => ?_⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact ⟨ℓ ^ d * a i, by push_cast; rw [hd, ← hk i]; ring⟩
  · rintro ⟨m, hm⟩
    obtain ⟨v, rfl⟩ := (hrange y).2 ⟨ℓ ^ m, pow_pos (Fact.out : ℓ.Prime).pos m, hm⟩
    exact ⟨.ofAdd fun i => (v.toAdd i : ℚ_[ℓ]), key _ v.toAdd (fun i => ⟨m, (hpow v.toAdd m).1 hm i⟩) fun i => by simp⟩
  · change p _ = u (p _)
    rw [hp, hp, ← hu]
    refine key _ _ (fun i => show ∑ j, (r i j : ℚ) * w (x j) ∈ TateLatticeCoordinates.away ℓ from sum_mem fun j _ => mul_mem (intCast_mem _ _) (hw _)) fun i => ?_
    have : (r.map Int.cast *ᵥ x) i - ((r.map Int.cast *ᵥ fun i => w (x i) : Fin n → ℚ) i : ℚ) = ∑ j, (r i j : ℚ_[ℓ]) * (x j - w (x j)) := by
      simp only [mulVec, dotProduct, map_apply, mul_sub, Finset.sum_sub_distrib]; push_cast; rfl
    rw [this]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)).trans (hw' _)

theorem galois : St_galois := by
  intro K _ _ ℓ n _ A S
  choose F hF using fun σ => TateLatticeCoordinates.exists_induces S S (TateLatticeCoordinates.act A σ)
  let F' : GaloisGroup K →* Matrix (Fin n) (Fin n) ℚ_[ℓ] :=
    { toFun := F
      map_one' := TateLatticeCoordinates.unique S S _ _ _ (hF 1) fun x => by
        change _ = TateLatticeCoordinates.specGal 1 ≫ _
        rw [one_mulVec, TateLatticeCoordinates.specGal_one, Category.id_comp]
      map_mul' := fun σ τ => TateLatticeCoordinates.unique S S _ _ _ (hF _) fun x => by
        rw [← mulVec_mulVec, hF, hF]
        change TateLatticeCoordinates.specGal σ ≫ TateLatticeCoordinates.specGal τ ≫ _ = TateLatticeCoordinates.specGal (σ * τ) ≫ _
        rw [TateLatticeCoordinates.specGal_mul, Category.assoc] }
  have hc : Continuous F := by
    refine continuous_matrix fun i j => continuous_iff_continuousAt.2 fun σ₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[ℓ] ε⁻¹
    have ht : Tendsto (fun σ : GaloisGroup K => σ₀⁻¹ * σ) (𝓝 σ₀) (𝓝 1) := by
      rw [← inv_mul_cancel σ₀]
      exact (continuous_const.mul continuous_id).tendsto σ₀
    filter_upwards [ht.eventually (TateLatticeCoordinates.stabiliser_nhds A.X (S.p (.ofAdd (Pi.single j c))))] with σ hσ
    have h : S.p (.ofAdd (F σ *ᵥ Pi.single j c)) = S.p (.ofAdd (F σ₀ *ᵥ Pi.single j c)) := by
      rw [hF, hF]
      change TateLatticeCoordinates.specGal σ ≫ _ = TateLatticeCoordinates.specGal σ₀ ≫ _
      conv_rhs => rw [← hσ, ← Category.assoc, ← TateLatticeCoordinates.specGal_mul, mul_inv_cancel_left]
    have h' := (TateLatticeCoordinates.p_eq_iff S _ _).1 h i
    simp only [mulVec_single, Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h'
    rw [← sub_mul, norm_mul] at h'
    rw [dist_eq_norm]
    by_contra hn
    have h1 : 1 < ε * ‖c‖ := by rwa [← inv_lt_iff_one_lt_mul₀' hε]
    exact absurd h' (not_le.2 (h1.trans_le (mul_le_mul_of_nonneg_right (not_lt.1 hn) (norm_nonneg _))))
  refine ⟨F'.toHomUnits, Units.continuous_iff.2 ⟨hc, hc.comp continuous_inv⟩, fun σ x => congrArg (·.left) (hF σ x)⟩

end MainClauses.AbelianCuspForms
