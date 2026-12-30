import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.KummerAtFrobenius
import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.GaloisFixedElement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.LocalLift
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.CommutatorLimits
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace FramedDeformation.LpScA

variable {l : ℕ} [Fact l.Prime]

noncomputable def cy (l : ℕ) [Fact l.Prime] (g : G) : ℤ_[l]ˣ :=
  cyclotomicCharacter Qb l g.toRingEquiv

theorem cyclotomicChar_mul₃ (g h : G) : cy l (g * h) = cy l g * cy l h := by
  have : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  simp only [cy, this, map_mul]

theorem cyclotomicChar_one₂ : cy l 1 = 1 := by
  have : (1 : G).toRingEquiv = 1 := rfl
  simp only [cy, this, map_one]

theorem continuous_cyclotomicChar : Continuous (cy l) :=
  cyclotomicCharacter.continuous l ℚ Qb

theorem eps_pow_iff (g : G) (j : ℕ) : eps l g ^ j = 1 ↔ cy l g ^ j = 1 := by
  have h : eps l g ^ j = algebraMap ℚ_[l] (Ql l) (((cy l g ^ j : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) := by
    simp [eps, cy, map_pow]
  rw [h, ← map_one (algebraMap ℚ_[l] (Ql l)), (algebraMap ℚ_[l] (Ql l)).injective.eq_iff]
  constructor
  · intro h1
    have h2 : ((cy l g ^ j : ℤ_[l]ˣ) : ℤ_[l]) = 1 :=
      Subtype.ext (h1.trans PadicInt.coe_one.symm)
    exact Units.val_eq_one.mp h2
  · intro h1
    rw [h1]
    simp

theorem scal_of (tz : LpScSt.TorsionPadicRootsOfUnityBounded) (ei : LpScSt.EpsInf) (co : LpScSt.Core) : FramedDeformation.T.Scal := by
  intro l _ E L ι _ n ρ hE hL hρ
  by_contra hno
  push Not at hno
  obtain ⟨k, hk, hkt⟩ := tz l
  have := hL
  have hcl : IsClosed (Gal L : Set G) := by
    unfold Gal
    exact IntermediateField.fixingSubgroup_isClosed L
  have : CompactSpace (Gal L) := isCompact_iff_compactSpace.mp hcl.isCompact
  let ρ' : ∀ i, Gal L →* Matrix (Fin (n i)) (Fin (n i)) (Ql l) := fun i =>
    { toFun := fun g => ρ i g
      map_one' := (hρ i).2.1
      map_mul' := fun a b => (hρ i).1 a a.2 b b.2 }
  let ψ : Gal L →* ℤ_[l]ˣ :=
    { toFun := fun g => cy l g ^ k
      map_one' := by
        show cy l ((1 : Gal L) : G) ^ k = 1
        rw [Subgroup.coe_one, cyclotomicChar_one₂, one_pow]
      map_mul' := fun a b => by
        show cy l ((a * b : Gal L) : G) ^ k = cy l a ^ k * cy l b ^ k
        rw [Subgroup.coe_mul, cyclotomicChar_mul₃, mul_pow] }
  obtain ⟨k', hk', hk't⟩ := co l E (Gal L) ι n ρ' ψ hE (fun i => by
      refine ⟨(hρ i).2.2.1.domRestrict, fun g s t => (hρ i).2.2.2.1 g g.2 s t, ?_⟩
      have : Set.range (ρ' i) = ρ i '' (Gal L : Set G) :=
        Set.ext fun x => ⟨fun ⟨g, hg⟩ => ⟨g, g.2, hg⟩, fun ⟨g, hg, e⟩ => ⟨⟨g, hg⟩, e⟩⟩
      rw [this]
      exact (hρ i).2.2.2.2)
    (by
      show Continuous fun g : Gal L => cy l g ^ k
      exact (continuous_cyclotomicChar.comp continuous_subtype_val).pow k)
    (fun g hg => by
      obtain ⟨j, hj, he⟩ := hno g g.2 hg
      show cy l g ^ k = 1
      exact hkt _ j hj ((eps_pow_iff (g : G) j).mp he))
  obtain ⟨g, hg, hne⟩ := ei l L hL (k * k') (Nat.mul_pos hk hk')
  apply hne
  rw [eps_pow_iff, pow_mul]
  exact hk't ⟨g, hg⟩

end FramedDeformation.LpScA
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology

namespace FramedDeformation.LpScB

variable {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {ι : Type}

def nn (n : ι → ℕ) : Option ι → ℕ
  | none => 1
  | some i => n i

noncomputable def cz (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* Ql l :=
  (algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom

noncomputable def chr (ψ : K →* ℤ_[l]ˣ) : K →* Matrix (Fin 1) (Fin 1) (Ql l) :=
  ((Matrix.scalar (Fin 1)).comp (cz l)).toMonoidHom.comp ((Units.coeHom ℤ_[l]).comp ψ)

noncomputable def ext {n : ι → ℕ} (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l))
    (ψ : K →* ℤ_[l]ˣ) : ∀ o : Option ι, K →* Matrix (Fin (nn n o)) (Fin (nn n o)) (Ql l)
  | none => chr ψ
  | some i => ρ i

theorem coefficientMap_injective₂ : Function.Injective (cz l) := fun _ _ h =>
  Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective h)

theorem chr_apply (ψ : K →* ℤ_[l]ˣ) (g : K) (s t : Fin 1) : chr ψ g s t = cz l (ψ g) := by
  simp [chr, Matrix.scalar_apply, Subsingleton.elim s t]

theorem chr_eq_one (ψ : K →* ℤ_[l]ˣ) (g : K) : chr ψ g = 1 ↔ ψ g = 1 := by
  constructor
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    rw [chr_apply, Matrix.one_apply_eq, ← map_one (cz l)] at h1
    have h2 : ((ψ g : ℤ_[l])) = 1 :=
      coefficientMap_injective₂ h1
    exact Units.val_eq_one.mp h2
  · intro h
    rw [chr, MonoidHom.comp_apply, MonoidHom.comp_apply, h]
    simp

theorem chr_mem {E : Cf l} (ψ : K →* ℤ_[l]ˣ) (g : K) (s t : Fin 1) : chr ψ g s t ∈ OE E := by
  rw [chr_apply, mem_coefficientRing_iff]
  refine ⟨E.algebraMap_mem _, ?_⟩
  show ‖algebraMap ℚ_[l] (Ql l) ((ψ g : ℤ_[l]) : ℚ_[l])‖ ≤ 1
  rw [PadicAlgCl.norm_extends]
  exact PadicInt.norm_le_one _

theorem fam_ext [TopologicalSpace K] {E : Cf l} {n : ι → ℕ}
    (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (ψ : K →* ℤ_[l]ˣ)
    (hE : FiniteDimensional ℚ_[l] E)
    (hρ : ∀ i, Continuous (ρ i) ∧ (∀ g s t, ρ i g s t ∈ OE E) ∧
      Submodule.span (Ql l) (Set.range (ρ i)) = ⊤) (hψ : Continuous ψ) :
    LpScSt.Fam E (ext ρ ψ) := by
  refine ⟨hE, fun o => ?_⟩
  cases o with
  | some i => exact hρ i
  | none =>
    refine ⟨?_, ?_, ?_⟩
    · show Continuous (chr ψ)
      refine continuous_pi fun s => continuous_pi fun t => ?_
      have e : (fun g => chr ψ g s t) = fun g => cz l (ψ g) := funext fun g => chr_apply ψ g s t
      rw [e]
      exact (continuous_algebraMap ℚ_[l] (Ql l)).comp
        (continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[l])).comp hψ))
    · intro g s t
      exact chr_mem ψ g s t
    · show Submodule.span (Ql l) (Set.range (chr ψ)) = ⊤
      rw [eq_top_iff]
      intro M _
      have h1 : (1 : Matrix (Fin 1) (Fin 1) (Ql l)) ∈ Submodule.span (Ql l) (Set.range (chr ψ)) :=
        Submodule.subset_span ⟨1, map_one _⟩
      have : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) (Ql l)) := by
        ext s t
        simp [Subsingleton.elim s 0, Subsingleton.elim t 0]
      rw [this]
      exact Submodule.smul_mem _ _ h1

theorem core_of (le : LpScSt.LieLimitElement) (fi : LpScSt.Filt) : LpScSt.Core := by
  intro l _ E K _ _ _ _ ι _ n ρ ψ hE hρ hψ hsc
  by_contra hno
  push Not at hno
  have hF := fam_ext ρ ψ hE hρ hψ
  obtain ⟨g, c, hc, ht⟩ := le l E K (Option ι) (nn n) (ext ρ ψ) none hF rfl (fun k hk => by
    obtain ⟨g, hg⟩ := hno k hk
    exact ⟨g, fun h => hg (by
      rw [← map_pow]
      exact (chr_eq_one ψ (g ^ k)).mp (by rw [map_pow]; exact h))⟩)
  exact hc (fi l E K (Option ι) (nn n) (ext ρ ψ) none hF rfl
    (fun g hg => (chr_eq_one ψ g).mpr (hsc g fun i => hg (some i))) g c ht)

end FramedDeformation.LpScB
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology FramedDeformation.LpScSt2

namespace FramedDeformation.LpScC

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {ι : Type} {n : ι → ℕ}
  {ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)}

theorem zero_mem_lieLimit : (0 : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) ∈ LL ρ := by
  refine ⟨fun _ => 1, ?_⟩
  have : (fun m => LpScSt.dq ρ m (1 : K)) = fun _ => 0 := by
    funext m i
    simp [LpScSt.dq]
  rw [this]
  exact tendsto_const_nhds

theorem scale (a : ℚ_[l]) : ∃ M : ℕ, ‖(l : ℚ_[l]) ^ M * a‖ ≤ 1 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖a‖ hl
  refine ⟨M, ?_⟩
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
  have hp : (0 : ℝ) < (l : ℝ) ^ M := by positivity
  rw [inv_mul_le_iff₀ hp, mul_one]
  exact hM.le

theorem ad_add (k : K) (X Y : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) :
    ComponentwiseAdjoint ρ k (X + Y) = ComponentwiseAdjoint ρ k X + ComponentwiseAdjoint ρ k Y := by
  funext i
  simp [LpScSt2.ComponentwiseAdjoint, mul_add, add_mul]

theorem ad_smul (k : K) (a : ℚ_[l]) (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) :
    ComponentwiseAdjoint ρ k (a • X) = a • ComponentwiseAdjoint ρ k X := by
  funext i
  simp [LpScSt2.ComponentwiseAdjoint]

theorem ad_sub (k : K) (X Y : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) :
    ComponentwiseAdjoint ρ k (X - Y) = ComponentwiseAdjoint ρ k X - ComponentwiseAdjoint ρ k Y := by
  funext i
  simp [LpScSt2.ComponentwiseAdjoint, mul_sub, sub_mul]

theorem ad_mul (k : K) (X Y : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) :
    ComponentwiseAdjoint ρ k (X * Y) = ComponentwiseAdjoint ρ k X * ComponentwiseAdjoint ρ k Y := by
  funext i
  have h : ρ i k⁻¹ * ρ i k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  simp only [LpScSt2.ComponentwiseAdjoint, Pi.mul_apply]
  calc ρ i k * (X i * Y i) * ρ i k⁻¹ = ρ i k * X i * (ρ i k⁻¹ * ρ i k) * Y i * ρ i k⁻¹ := by
        rw [h]; simp [Matrix.mul_assoc]
    _ = ρ i k * X i * ρ i k⁻¹ * (ρ i k * Y i * ρ i k⁻¹) := by simp [Matrix.mul_assoc]

theorem ad_inv (k : K) (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) :
    ComponentwiseAdjoint ρ k⁻¹ (ComponentwiseAdjoint ρ k X) = X := by
  funext i
  have h : ρ i k⁻¹ * ρ i k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  simp only [LpScSt2.ComponentwiseAdjoint, inv_inv]
  calc ρ i k⁻¹ * (ρ i k * X i * ρ i k⁻¹) * ρ i k = (ρ i k⁻¹ * ρ i k) * X i * (ρ i k⁻¹ * ρ i k) := by
        simp [Matrix.mul_assoc]
    _ = X i := by rw [h, Matrix.one_mul, Matrix.mul_one]

theorem comm_one {i₀ : ι} (h : n i₀ = 1) (A B : Matrix (Fin (n i₀)) (Fin (n i₀)) (Ql l)) :
    A * B = B * A := by
  have : Subsingleton (Fin (n i₀)) := by rw [h]; infer_instance
  ext s t
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ s,
    Fintype.sum_subsingleton _ s, Subsingleton.elim t s, mul_comm]

def MatricesOverSubfield (E : Cf l) : Submodule ℚ_[l] (∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) where
  carrier := {X | ∀ i s t, X i s t ∈ E}
  add_mem' hX hY i s t := E.add_mem (hX i s t) (hY i s t)
  zero_mem' _ _ _ := E.zero_mem
  smul_mem' a X hX i s t := by
    show a • X i s t ∈ E
    exact E.smul_mem (hX i s t)

noncomputable def ev (E : Cf l) : MatricesOverSubfield (n := n) E →ₗ[ℚ_[l]] ((p : Σ i, Fin (n i) × Fin (n i)) → E) where
  toFun X p := ⟨(X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) p.1 p.2.1 p.2.2, X.2 p.1 p.2.1 p.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteDimensional_matricesOverSubfield [Fintype ι] {E : Cf l} (hE : FiniteDimensional ℚ_[l] E) :
    FiniteDimensional ℚ_[l] (MatricesOverSubfield (n := n) E) :=
  Module.Finite.of_injective (ev E) fun X Y h => Subtype.ext (funext fun i => Matrix.ext fun s t =>
    congrArg Subtype.val (congrFun h ⟨i, s, t⟩))

section
variable {E : Cf l} [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [Fintype ι]

theorem commutator_mem_span_lieLimit (br : LieLimitBracketMemSpan) (hF : LpScSt.Fam E ρ) {X Y : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)}
    (hX : X ∈ Submodule.span ℚ_[l] (LL ρ)) (hY : Y ∈ Submodule.span ℚ_[l] (LL ρ)) :
    X * Y - Y * X ∈ Submodule.span ℚ_[l] (LL ρ) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    induction hY using Submodule.span_induction with
    | mem y hy => exact br l E K ι n ρ hF x hx y hy
    | zero => simp
    | add y y' _ _ h h' =>
      have : x * (y + y') - (y + y') * x = (x * y - y * x) + (x * y' - y' * x) := by noncomm_ring
      rw [this]
      exact add_mem h h'
    | smul a y _ h =>
      have : x * (a • y) - (a • y) * x = a • (x * y - y * x) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [this]
      exact Submodule.smul_mem _ _ h
  | zero => simp
  | add x x' _ _ h h' =>
    have : (x + x') * Y - Y * (x + x') = (x * Y - Y * x) + (x' * Y - Y * x') := by noncomm_ring
    rw [this]
    exact add_mem h h'
  | smul a x _ h =>
    have : (a • x) * Y - Y * (a • x) = a • (x * Y - Y * x) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [this]
    exact Submodule.smul_mem _ _ h

theorem span_ad (ad : LieLimitConjStable) (hF : LpScSt.Fam E ρ) (k : K) {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)}
    (hX : X ∈ Submodule.span ℚ_[l] (LL ρ)) : ComponentwiseAdjoint ρ k X ∈ Submodule.span ℚ_[l] (LL ρ) := by
  induction hX using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (ad l E K ι n ρ hF x hx k)
  | zero =>
    have : ComponentwiseAdjoint ρ k 0 = 0 := by funext i; simp [LpScSt2.ComponentwiseAdjoint]
    rw [this]
    exact zero_mem _
  | add x y _ _ h h' => rw [ad_add]; exact add_mem h h'
  | smul a x _ h => rw [ad_smul]; exact Submodule.smul_mem _ _ h

theorem span_scale (add : LieLimitAddClosed) (zl : LieLimitPadicSmulClosed) (hF : LpScSt.Fam E ρ)
    {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)} (hX : X ∈ Submodule.span ℚ_[l] (LL ρ)) :
    ∃ N : ℕ, ((l : ℚ_[l]) ^ N) • X ∈ LL ρ := by
  induction hX using Submodule.span_induction with
  | mem x hx => exact ⟨0, by simpa using hx⟩
  | zero => exact ⟨0, by simpa using zero_mem_lieLimit⟩
  | add x y _ _ h h' =>
    obtain ⟨N, hN⟩ := h
    obtain ⟨M, hM⟩ := h'
    refine ⟨N + M, ?_⟩
    have e : ((l : ℚ_[l]) ^ (N + M)) • (x + y) = (((l : ℤ_[l]) ^ M : ℤ_[l]) : ℚ_[l]) •
        ((l : ℚ_[l]) ^ N • x) + (((l : ℤ_[l]) ^ N : ℤ_[l]) : ℚ_[l]) • ((l : ℚ_[l]) ^ M • y) := by
      push_cast
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, Nat.add_comm M N]
    rw [e]
    exact add l E K ι n ρ hF _ (zl l E K ι n ρ hF _ hN _) _ (zl l E K ι n ρ hF _ hM _)
  | smul a x _ h =>
    obtain ⟨N, hN⟩ := h
    obtain ⟨M, hM⟩ := scale a
    refine ⟨N + M, ?_⟩
    have e : ((l : ℚ_[l]) ^ (N + M)) • (a • x) =
        ((⟨(l : ℚ_[l]) ^ M * a, hM⟩ : ℤ_[l]) : ℚ_[l]) • ((l : ℚ_[l]) ^ N • x) := by
      show _ = ((l : ℚ_[l]) ^ M * a) • _
      rw [smul_smul, smul_smul, pow_add]
      ring_nf
    rw [e]
    exact zl l E K ι n ρ hF _ hN _

end

end FramedDeformation.LpScC
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology FramedDeformation.LpScSt2 FramedDeformation.LpScC

noncomputable section

namespace FramedDeformation.LpScD

variable {l : ℕ} [Fact l.Prime] {ι : Type} {n : ι → ℕ}

def LA (S : Submodule ℚ_[l] (∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)))
    (_hS : ∀ x ∈ S, ∀ y ∈ S, x * y - y * x ∈ S) : Type := S

section
variable {S : Submodule ℚ_[l] (∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l))}
  {hS : ∀ x ∈ S, ∀ y ∈ S, x * y - y * x ∈ S}

instance : AddCommGroup (LA S hS) := inferInstanceAs (AddCommGroup S)
instance : Module ℚ_[l] (LA S hS) := inferInstanceAs (Module ℚ_[l] S)

def LA.v (x : LA S hS) : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l) := Subtype.val (p := (· ∈ S)) x
theorem LA.mem (x : LA S hS) : x.v ∈ S := Subtype.property (p := (· ∈ S)) x
def LA.mk (x : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (h : x ∈ S) : LA S hS := (⟨x, h⟩ : S)
theorem LA.ext {x y : LA S hS} (h : x.v = y.v) : x = y := Subtype.ext (p := (· ∈ S)) h
@[simp] theorem LA.v_mk (x : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (h : x ∈ S) :
    (LA.mk (hS := hS) x h).v = x := rfl
@[simp] theorem LA.v_add (x y : LA S hS) : (x + y).v = x.v + y.v := rfl
@[simp] theorem LA.v_smul (a : ℚ_[l]) (x : LA S hS) : (a • x).v = a • x.v := rfl
@[simp] theorem LA.v_zero : (0 : LA S hS).v = 0 := rfl

instance : Bracket (LA S hS) (LA S hS) :=
  ⟨fun x y => LA.mk (x.v * y.v - y.v * x.v) (hS _ x.mem _ y.mem)⟩
@[simp] theorem LA.v_lie (x y : LA S hS) : (⁅x, y⁆).v = x.v * y.v - y.v * x.v := rfl

instance : LieRing (LA S hS) where
  toAddCommGroup := inferInstance
  toBracket := inferInstance
  add_lie x y z := LA.ext (by simp only [LA.v_lie, LA.v_add, add_mul, mul_add]; abel)
  lie_add x y z := LA.ext (by simp only [LA.v_lie, LA.v_add, add_mul, mul_add]; abel)
  lie_self x := LA.ext (by simp)
  leibniz_lie x y z := LA.ext (by
    simp only [LA.v_lie, LA.v_add, mul_sub, sub_mul, mul_assoc]
    abel)

instance : LieAlgebra ℚ_[l] (LA S hS) where
  toModule := inferInstance
  lie_smul a x y := LA.ext (by simp [mul_smul_comm, smul_mul_assoc, smul_sub])

def vL : LA S hS →ₗ[ℚ_[l]] (∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) where
  toFun := LA.v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

end FramedDeformation.LpScD

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology FramedDeformation.LpScSt2 FramedDeformation.LpScC FramedDeformation.LpScD

noncomputable section

namespace FramedDeformation.LpScE

variable {l : ℕ} [Fact l.Prime] {ι : Type} {n : ι → ℕ} {K : Type} [Group K]
  {ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)}
  {E : Cf l} [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [Fintype ι]

theorem hbr (br : LieLimitBracketMemSpan) (hF : LpScSt.Fam E ρ) : ∀ x ∈ Submodule.span ℚ_[l] (LL ρ),
    ∀ y ∈ Submodule.span ℚ_[l] (LL ρ), x * y - y * x ∈ Submodule.span ℚ_[l] (LL ρ) :=
  fun _ hx _ hy => commutator_mem_span_lieLimit br hF hx hy

def adE (br : LieLimitBracketMemSpan) (adh : LieLimitConjStable) (hF : LpScSt.Fam E ρ) (k : K) :
    LA (Submodule.span ℚ_[l] (LL ρ)) (hbr br hF) ≃ₗ⁅ℚ_[l]⁆ LA (Submodule.span ℚ_[l] (LL ρ)) (hbr br hF) where
  toFun x := LA.mk (ComponentwiseAdjoint ρ k x.v) (span_ad adh hF k x.mem)
  invFun x := LA.mk (ComponentwiseAdjoint ρ k⁻¹ x.v) (span_ad adh hF k⁻¹ x.mem)
  map_add' x y := LA.ext (by simp [ad_add])
  map_smul' a x := LA.ext (by simp [ad_smul])
  map_lie' {x y} := LA.ext (by simp [ad_sub, ad_mul])
  left_inv x := LA.ext (by simp [ad_inv])
  right_inv x := LA.ext (by
    have := ad_inv (ρ := ρ) k⁻¹ x.v
    rw [inv_inv] at this
    simpa using this)

theorem lieEl_of (add : LieLimitAddClosed) (zl : LieLimitPadicSmulClosed) (adh : LieLimitConjStable) (br : LieLimitBracketMemSpan) (lle : LieLimitEntriesMem) (ne : LieLimitNonzeroEntry)
    (pf : Perf) (ra : RadAut) (fx : LpScSt3.SolvableLieImageIrreducible) (av : Avg) : LpScSt.LieLimitElement := by
  intro l _ E K _ _ _ _ ι _ n ρ i₀ hF h1 hinf
  have hle : Submodule.span ℚ_[l] (LL ρ) ≤ MatricesOverSubfield E :=
    Submodule.span_le.mpr fun X hX => lle l E K ι n ρ hF X hX
  have : FiniteDimensional ℚ_[l] (MatricesOverSubfield (n := n) E) := finiteDimensional_matricesOverSubfield hF.1
  have hfd : FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] (LL ρ)) :=
    Submodule.finiteDimensional_of_le hle
  have hL : FiniteDimensional ℚ_[l] (LA (Submodule.span ℚ_[l] (LL ρ)) (hbr br hF)) := hfd
  let de : LA (Submodule.span ℚ_[l] (LL ρ)) (hbr br hF) →ₗ[ℚ_[l]]
      Matrix (Fin (n i₀)) (Fin (n i₀)) (Ql l) :=
    { toFun := fun x => x.v i₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hde : ∀ x y : LA (Submodule.span ℚ_[l] (LL ρ)) (hbr br hF), de ⁅x, y⁆ = 0 := fun x y => by
    show x.v i₀ * y.v i₀ - y.v i₀ * x.v i₀ = 0
    rw [comm_one h1, sub_self]
  obtain ⟨X, hX, hX0⟩ := ne l E K ι n ρ i₀ hF h1 hinf
  have hde0 : de ≠ 0 := fun h => hX0 (LinearMap.congr_fun h (LA.mk X (Submodule.subset_span hX)))
  obtain ⟨y, hy, hy0⟩ := pf ℚ_[l] _ _ de hde hde0
  let R := LieAlgebra.radical ℚ_[l] (LA (Submodule.span ℚ_[l] (LL ρ)) (hbr br hF))
  let φ : R →ₗ[ℚ_[l]] (∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) :=
    { toFun := fun x => (x : LA (Submodule.span ℚ_[l] (LL ρ)) (hbr br hF)).v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨U, hU, hfix⟩ := fx l K ι n ρ R φ (fun x y => rfl) (fun i => (hF.2 i).2.2)
    (fun k x => ⟨⟨adE br adh hF k x, ra ℚ_[l] _ (adE br adh hF k) x x.2⟩, rfl⟩)
  obtain ⟨x', hx', hsc, hx0⟩ := av l K ι n ρ i₀ (Submodule.span ℚ_[l] (LL ρ)) (φ ⟨y, hy⟩) U
    (fun i => (hF.2 i).2.2) h1 (fun k X hX => span_ad adh hF k hX) (LA.mem y) hy0 hU
    (fun u hu => hfix u hu ⟨y, hy⟩)
  obtain ⟨N, g, hg⟩ := span_scale add zl hF hx'
  choose z hz using hsc
  refine ⟨g, fun i => ((l : ℚ_[l]) ^ N) • z i, ?_, ?_⟩
  · intro h0
    apply hx0
    rw [hz i₀]
    have hz0 : z i₀ = 0 := by
      rcases smul_eq_zero.mp h0 with h | h
      · exact absurd h (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero))
      · exact h
    rw [hz0, zero_smul]
  · convert hg using 2
    funext i
    rw [Pi.smul_apply, hz i, smul_assoc]

end FramedDeformation.LpScE

end
end
section

open AutomorphyLiftingStatement

namespace FramedDeformation.LpScSt4

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def cj {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {m : ℕ}
    (ρ : K →* Matrix (Fin m) (Fin m) (Ql l)) (k : K) (a : Module.End (Ql l) (Fin m → Ql l)) :
    Module.End (Ql l) (Fin m → Ql l) :=
  Matrix.toLin' (ρ k) * a * Matrix.toLin' (ρ k⁻¹)

def LieSpanSolvable : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [LieRing L] [LieAlgebra ℚ_[l] L]
  [FiniteDimensional ℚ_[l] L] [LieAlgebra.IsSolvable L] (m : ℕ)
  (φ : L →ₗ[ℚ_[l]] Module.End (Ql l) (Fin m → Ql l)), (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) →
  LieAlgebra.IsSolvable (LieSubalgebra.lieSpan (Ql l) (Module.End (Ql l) (Fin m → Ql l)) (Set.range φ))

def ConjStableSolvableLieIrreducible : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Group K] (m : ℕ)
  (ρ : K →* Matrix (Fin m) (Fin m) (Ql l))
  (A : LieSubalgebra (Ql l) (Module.End (Ql l) (Fin m → Ql l))), LieAlgebra.IsSolvable A →
  Submodule.span (Ql l) (Set.range ρ) = ⊤ → (∀ k, ∀ a ∈ A, cj ρ k a ∈ A) →
  ∃ U : Subgroup K, U.FiniteIndex ∧ ∀ u ∈ U, ∀ a ∈ A, cj ρ u a = a

end FramedDeformation.LpScSt4
end
section

open AutomorphyLiftingStatement FramedDeformation.LpScSt4

noncomputable section

namespace FramedDeformation.LpScF

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {m : ℕ}

theorem inv_mul (ρ : K →* Matrix (Fin m) (Fin m) (Ql l)) (k : K) :
    Matrix.toLin' (ρ k⁻¹) * Matrix.toLin' (ρ k) = 1 := by
  have e : Matrix.toLin' (ρ k⁻¹) * Matrix.toLin' (ρ k) = Matrix.toLin' (ρ k⁻¹ * ρ k) :=
    (Matrix.toLin'_mul _ _).symm
  rw [e, ← map_mul, inv_mul_cancel, map_one, Matrix.toLin'_one]
  rfl

def cjH (ρ : K →* Matrix (Fin m) (Fin m) (Ql l)) (k : K) :
    Module.End (Ql l) (Fin m → Ql l) →ₗ⁅Ql l⁆ Module.End (Ql l) (Fin m → Ql l) where
  toFun := cj ρ k
  map_add' a b := by simp [cj, mul_add, add_mul]
  map_smul' c a := by simp [cj]
  map_lie' {a b} := by
    simp only [cj, Ring.lie_def]
    have h := inv_mul ρ k
    have e : ∀ x y : Module.End (Ql l) (Fin m → Ql l),
        Matrix.toLin' (ρ k) * x * Matrix.toLin' (ρ k⁻¹) * (Matrix.toLin' (ρ k) * y * Matrix.toLin' (ρ k⁻¹)) =
          Matrix.toLin' (ρ k) * (x * y) * Matrix.toLin' (ρ k⁻¹) := fun x y => by
      calc _ = Matrix.toLin' (ρ k) * x * (Matrix.toLin' (ρ k⁻¹) * Matrix.toLin' (ρ k)) * y *
            Matrix.toLin' (ρ k⁻¹) := by simp only [mul_assoc]
        _ = _ := by rw [h, mul_one]; simp only [mul_assoc]
    rw [e, e, mul_sub, sub_mul]

theorem solvableLieImageIrreducible_of_lieSpanSolvable (fs : LieSpanSolvable) (fw : ConjStableSolvableLieIrreducible) : LpScSt3.SolvableLieImageIrreducible := by
  intro l _ K _ ι _ n ρ L _ _ _ _ φ hφ hspan hstab
  have key : ∀ i, ∃ U : Subgroup K, U.FiniteIndex ∧
      ∀ u ∈ U, ∀ x, ρ i u * φ x i * ρ i u⁻¹ = φ x i := by
    intro i
    let φi : L →ₗ[ℚ_[l]] Module.End (Ql l) (Fin (n i) → Ql l) :=
      ((Matrix.toLin' (R := Ql l) (n := Fin (n i))).toLinearMap.restrictScalars ℚ_[l]).comp
        ((LinearMap.proj i).comp φ)
    have hφi : ∀ x, φi x = Matrix.toLin' (φ x i) := fun x => rfl
    have hbr : ∀ x y, φi ⁅x, y⁆ = φi x * φi y - φi y * φi x := by
      intro x y
      rw [hφi, hφi, hφi, hφ x y, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, map_sub,
        Matrix.toLin'_mul, Matrix.toLin'_mul]
      rfl
    have hsol := fs l L (n i) φi hbr
    have hst : ∀ k, ∀ a ∈ LieSubalgebra.lieSpan (Ql l) (Module.End (Ql l) (Fin (n i) → Ql l))
        (Set.range φi), cj (ρ i) k a ∈ LieSubalgebra.lieSpan (Ql l)
          (Module.End (Ql l) (Fin (n i) → Ql l)) (Set.range φi) := by
      intro k a ha
      have hle : LieSubalgebra.lieSpan (Ql l) (Module.End (Ql l) (Fin (n i) → Ql l)) (Set.range φi) ≤
          (LieSubalgebra.lieSpan (Ql l) (Module.End (Ql l) (Fin (n i) → Ql l))
            (Set.range φi)).comap (cjH (ρ i) k) := by
        rw [LieSubalgebra.lieSpan_le]
        rintro _ ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := hstab k x
        show cj (ρ i) k (φi x) ∈ LieSubalgebra.lieSpan (Ql l) (Module.End (Ql l) (Fin (n i) → Ql l))
          (Set.range φi)
        have e : cj (ρ i) k (φi x) = φi y := by
          rw [hφi, hφi, hy]
          show _ = Matrix.toLin' (ρ i k * φ x i * ρ i k⁻¹)
          rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
          rfl
        rw [e]
        exact LieSubalgebra.subset_lieSpan ⟨y, rfl⟩
      exact hle ha
    obtain ⟨U, hU, hfix⟩ := fw l K (n i) (ρ i) _ hsol (hspan i) hst
    refine ⟨U, hU, fun u hu x => ?_⟩
    have h1 := hfix u hu (φi x) (LieSubalgebra.subset_lieSpan ⟨x, rfl⟩)
    rw [cj, hφi] at h1
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    exact h1
  choose U hU hfix using key
  refine ⟨⨅ i, U i, Subgroup.finiteIndex_iInf hU, fun u hu x => ?_⟩
  funext i
  exact hfix i u (Subgroup.mem_iInf.mp hu i) x

end FramedDeformation.LpScF

end
end
section

namespace FramedDeformation.LpScT

theorem no_prim {l : ℕ} [hl : Fact l.Prime] {q : ℕ} (hq : q.Prime) (w y : ℤ_[l])
    (hw : IsPrimitiveRoot w q) (h1 : PadicInt.toZMod w = 1) (hy : w = y ^ 2) : False := by
  have hs := hw.geom_sum_eq_zero hq.one_lt
  have h3 := congrArg PadicInt.toZMod hs
  simp only [map_sum, map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, map_zero] at h3
  have hql : l = q :=
    (Nat.prime_dvd_prime_iff_eq hl.out hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp h3)
  subst hql
  rcases hl.out.eq_two_or_odd' with h2 | hodd
  · subst h2
    have hw1 : w ≠ 1 := hw.ne_one hq.one_lt
    have hw2 : w ^ 2 = 1 := hw.pow_eq_one
    have hwm : w = -1 := by
      have h5 : (w - 1) * (w + 1) = 0 := by ring_nf; rw [hw2]; ring
      rcases mul_eq_zero.mp h5 with h | h
      · exact absurd (sub_eq_zero.mp h) hw1
      · exact eq_neg_of_add_eq_zero_left h
    have h6 := congrArg (PadicInt.toZModPow 2) (hy.symm.trans hwm)
    rw [map_pow, map_neg, map_one] at h6
    revert h6
    generalize PadicInt.toZModPow 2 y = a
    revert a
    decide
  · have h4 : w - 1 ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by simp [RingHom.mem_ker, h1]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h4
    obtain ⟨b, hb⟩ := h4
    have h5 := odd_sq_dvd_geom_sum₂_sub (1 : ℤ_[l]) b hodd
    rw [show 1 + (l : ℤ_[l]) * b = w by rw [← hb]; ring] at h5
    simp only [one_pow, mul_one, hs, zero_sub, dvd_neg] at h5
    have h6 : (l : ℤ_[l]) ∣ 1 := by
      have h0 : (l : ℤ_[l]) ≠ 0 := by exact_mod_cast hl.out.ne_zero
      rw [← mul_dvd_mul_iff_left h0, mul_one, ← sq]
      exact h5
    exact PadicInt.prime_p.not_dvd_one h6

theorem torsZl : LpScSt.TorsionPadicRootsOfUnityBounded := by
  intro l hl
  refine ⟨2 * (l - 1), by have := hl.out.two_le; omega, fun u j hj huj => ?_⟩
  by_contra hne
  set v : ℤ_[l] := (u : ℤ_[l]) ^ (2 * (l - 1)) with hv
  have hv1 : v ≠ 1 := fun h => hne (Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h))
  have hvj : v ^ j = 1 := by
    rw [hv, ← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, huj, Units.val_one, one_pow]
  have hfin : IsOfFinOrder v := isOfFinOrder_iff_pow_eq_one.mpr ⟨j, hj, hvj⟩
  have he0 : 0 < orderOf v := hfin.orderOf_pos
  have he1 : orderOf v ≠ 1 := fun h => hv1 (orderOf_eq_one_iff.mp h)
  obtain ⟨q, hq, hqe⟩ := Nat.exists_prime_and_dvd he1
  have hp := IsPrimitiveRoot.orderOf v
  have hw : IsPrimitiveRoot (v ^ (orderOf v / q)) q := by
    have := hp.pow_of_dvd (Nat.div_pos (Nat.le_of_dvd he0 hqe) hq.pos).ne' (Nat.div_dvd_of_dvd hqe)
    rwa [Nat.div_div_self hqe he0.ne'] at this
  refine no_prim hq (v ^ (orderOf v / q)) ((u : ℤ_[l]) ^ ((l - 1) * (orderOf v / q))) hw ?_ ?_
  · have hu : PadicInt.toZMod (u : ℤ_[l]) ≠ 0 := (u.isUnit.map PadicInt.toZMod).ne_zero
    rw [map_pow, hv, map_pow, mul_comm 2, pow_mul, ZMod.pow_card_sub_one_eq_one hu, one_pow, one_pow]
  · rw [hv, ← pow_mul, ← pow_mul]
    congr 1
    ring

end FramedDeformation.LpScT
end
section

open AutomorphyLiftingStatement FramedDeformation.LpScSt4

noncomputable section

namespace FramedDeformation.LpScW1

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {m : ℕ} (ρ : K →* Matrix (Fin m) (Fin m) (Ql l))

def T (k : K) : Module.End (Ql l) (Fin m → Ql l) := Matrix.toLin' (ρ k)

theorem T_mul (k h : K) : T ρ (k * h) = T ρ k * T ρ h := by
  rw [T, T, T, map_mul]
  exact Matrix.toLin'_mul _ _

theorem T_one : T ρ 1 = 1 := by
  rw [T, map_one, Matrix.toLin'_one]
  rfl

theorem T_mul_inv (k : K) : T ρ k * T ρ k⁻¹ = 1 := by rw [← T_mul, mul_inv_cancel, T_one]

theorem T_inv_mul (k : K) : T ρ k⁻¹ * T ρ k = 1 := by rw [← T_mul, inv_mul_cancel, T_one]

theorem T_apply_inv (k : K) (v : Fin m → Ql l) : T ρ k (T ρ k⁻¹ v) = v := by
  rw [← Module.End.mul_apply, T_mul_inv, Module.End.one_apply]

theorem T_inv_apply (k : K) (v : Fin m → Ql l) : T ρ k⁻¹ (T ρ k v) = v := by
  rw [← Module.End.mul_apply, T_inv_mul, Module.End.one_apply]

theorem conjEnd_eq (k : K) (a : Module.End (Ql l) (Fin m → Ql l)) : cj ρ k a = T ρ k * a * T ρ k⁻¹ := rfl

theorem conjEnd_mul (k h : K) (a : Module.End (Ql l) (Fin m → Ql l)) :
    cj ρ (k * h) a = cj ρ k (cj ρ h a) := by
  simp only [conjEnd_eq, T_mul, mul_inv_rev, mul_assoc]

theorem conjEnd_one (a : Module.End (Ql l) (Fin m → Ql l)) : cj ρ 1 a = a := by
  simp [conjEnd_eq, T_one]

variable {ρ} (A : LieSubalgebra (Ql l) (Module.End (Ql l) (Fin m → Ql l)))
  (hst : ∀ k, ∀ a ∈ A, cj ρ k a ∈ A)

def cA (k : K) : A →ₗ[Ql l] A where
  toFun a := ⟨cj ρ k a, hst k a a.2⟩
  map_add' a b := Subtype.ext (by simp [conjEnd_eq, mul_add, add_mul])
  map_smul' c a := Subtype.ext (by simp [conjEnd_eq])

theorem coe_conjSubalgebra_apply (k : K) (a : A) : ((cA A hst k a : A) : Module.End (Ql l) (Fin m → Ql l)) = cj ρ k a := rfl

def act : MulAction K (Module.Dual (Ql l) A) where
  smul k χ := χ.comp (cA A hst k⁻¹)
  one_smul χ := LinearMap.ext fun a => by
    show χ (cA A hst 1⁻¹ a) = χ a
    congr 1
    exact Subtype.ext (by rw [coe_conjSubalgebra_apply, inv_one, conjEnd_one])
  mul_smul k h χ := LinearMap.ext fun a => by
    show χ (cA A hst (k * h)⁻¹ a) = χ (cA A hst h⁻¹ (cA A hst k⁻¹ a))
    congr 1
    exact Subtype.ext (by rw [coe_conjSubalgebra_apply, coe_conjSubalgebra_apply, coe_conjSubalgebra_apply, mul_inv_rev, conjEnd_mul])

def CharacterWeightSpace (χ : Module.Dual (Ql l) A) : Submodule (Ql l) (Fin m → Ql l) where
  carrier := {v | ∀ a : A, (a : Module.End (Ql l) (Fin m → Ql l)) v = χ a • v}
  add_mem' {v w} hv hw a := by
    rw [map_add, hv a, hw a, smul_add]
  zero_mem' a := by simp
  smul_mem' c v hv a := by
    rw [map_smul, hv a, smul_comm]

theorem mem_Wt {χ : Module.Dual (Ql l) A} {v : Fin m → Ql l} :
    v ∈ CharacterWeightSpace A χ ↔ ∀ a : A, (a : Module.End (Ql l) (Fin m → Ql l)) v = χ a • v := Iff.rfl

theorem T_Wt (k : K) (χ : Module.Dual (Ql l) A) {v : Fin m → Ql l} (hv : v ∈ CharacterWeightSpace A χ) :
    T ρ k v ∈ CharacterWeightSpace A (χ.comp (cA A hst k⁻¹)) := by
  intro a
  have h1 := hv (cA A hst k⁻¹ a)
  rw [coe_conjSubalgebra_apply, conjEnd_eq, inv_inv] at h1
  calc (a : Module.End (Ql l) (Fin m → Ql l)) (T ρ k v)
      = T ρ k ((T ρ k⁻¹ * a * T ρ k) v) := (T_apply_inv ρ k _).symm
    _ = T ρ k (χ (cA A hst k⁻¹ a) • v) := by rw [h1]
    _ = _ := map_smul _ _ _

end FramedDeformation.LpScW1

end
end
section

open AutomorphyLiftingStatement FramedDeformation.LpScSt4 FramedDeformation.LpScW1

noncomputable section

namespace FramedDeformation.LpScW2

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {m : ℕ} {ρ : K →* Matrix (Fin m) (Fin m) (Ql l)}
  (A : LieSubalgebra (Ql l) (Module.End (Ql l) (Fin m → Ql l)))

theorem hasEig {χ : Module.Dual (Ql l) A} (h : CharacterWeightSpace A χ ≠ ⊥) (a : A) :
    (a : Module.End (Ql l) (Fin m → Ql l)).HasEigenvalue (χ a) := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hv a), hv0⟩)

theorem fd_A : FiniteDimensional (Ql l) A :=
  (inferInstance : FiniteDimensional (Ql l) A.toSubmodule)

theorem fin_X : Set.Finite {χ : Module.Dual (Ql l) A | CharacterWeightSpace A χ ≠ ⊥} := by
  have := fd_A A
  let b := Module.finBasis (Ql l) A
  let f : Module.Dual (Ql l) A → (Fin (Module.finrank (Ql l) A) → Ql l) := fun χ j => χ (b j)
  have hf : Function.Injective f := fun χ ψ h => b.ext fun j => congrFun h j
  refine Set.Finite.of_finite_image ?_ hf.injOn
  refine (Set.Finite.pi (t := fun j => {μ | (b j : Module.End (Ql l) (Fin m → Ql l)).HasEigenvalue μ})
    fun j => Module.End.finite_hasEigenvalue _).subset ?_
  rintro _ ⟨χ, hχ, rfl⟩ j -
  exact hasEig A hχ (b j)

theorem exists_wt [Nontrivial (Fin m → Ql l)] (hsol : LieAlgebra.IsSolvable A) :
    ∃ χ : Module.Dual (Ql l) A, CharacterWeightSpace A χ ≠ ⊥ := by
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable (Ql l) A (Fin m → Ql l)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace (Fin m → Ql l) χ)
  refine ⟨χ, fun h => ?_⟩
  have h1 : v ∈ CharacterWeightSpace A χ := fun a => (LieModule.mem_weightSpace _ _).mp hv a
  rw [h] at h1
  exact hv0 (Subtype.ext ((Submodule.mem_bot _).mp h1))

def WW : Submodule (Ql l) (Fin m → Ql l) := ⨆ χ, CharacterWeightSpace A χ

theorem apply_mem_weightSpaceSum (hst : ∀ k, ∀ a ∈ A, cj ρ k a ∈ A) (k : K) {v : Fin m → Ql l} (hv : v ∈ WW A) : T ρ k v ∈ WW A :=
  Submodule.iSup_induction (motive := fun v => T ρ k v ∈ WW A) _ hv
    (fun χ v hv => Submodule.mem_iSup_of_mem _ (T_Wt A hst k χ hv))
    (by simp)
    (fun v w h h' => by rw [map_add]; exact add_mem h h')

theorem WW_eq_top_of_isSolvable [Nontrivial (Fin m → Ql l)] (hsol : LieAlgebra.IsSolvable A) (hst : ∀ k, ∀ a ∈ A, cj ρ k a ∈ A)
    (hspan : Submodule.span (Ql l) (Set.range ρ) = ⊤) : WW A = ⊤ := by
  obtain ⟨χ, hχ⟩ := exists_wt A hsol
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  have hvW : v ∈ WW A := Submodule.mem_iSup_of_mem χ hv
  have key : ∀ X ∈ Submodule.span (Ql l) (Set.range ρ), Matrix.toLin' X v ∈ WW A := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact apply_mem_weightSpaceSum A hst k hvW
    | zero => simp
    | add x y _ _ h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
    | smul c x _ h => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ h
  rw [hspan] at key
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  rw [eq_top_iff]
  intro w _
  have e : Matrix.toLin' (Matrix.of fun s t => if t = j then w s / v j else 0) v = w := by
    funext s
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq',
      div_mul_cancel₀ _ hj]
  rw [← e]
  exact key _ Submodule.mem_top

end FramedDeformation.LpScW2

end
end
section

open AutomorphyLiftingStatement FramedDeformation.LpScSt4 FramedDeformation.LpScW1 FramedDeformation.LpScW2

noncomputable section

namespace FramedDeformation.LpScW3

attribute [local instance 100] LieRing.ofAssociativeRing

theorem conjStableSolvableLieIrreducible_holds : ConjStableSolvableLieIrreducible := by
  intro l _ K _ m ρ A hsol hspan hst
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨⊤, inferInstance, fun u _ a _ => ?_⟩
    apply LinearMap.ext
    intro v
    funext i
    exact Fin.elim0 i
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have : Nontrivial (Fin m → Ql l) := Function.nontrivial
    letI := FramedDeformation.LpScW1.act A hst
    have hfin := fin_X A
    have : Finite {χ : Module.Dual (Ql l) A | CharacterWeightSpace A χ ≠ ⊥} := hfin.to_subtype
    refine ⟨⨅ χ : {χ : Module.Dual (Ql l) A | CharacterWeightSpace A χ ≠ ⊥}, MulAction.stabilizer K (χ : Module.Dual (Ql l) A),
      Subgroup.finiteIndex_iInf fun χ => ?_, ?_⟩
    · have hsub : MulAction.orbit K (χ : Module.Dual (Ql l) A) ⊆ {χ | CharacterWeightSpace A χ ≠ ⊥} := by
        rintro _ ⟨k, rfl⟩
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot χ.2
        intro h
        have h1 : T ρ k v ∈ CharacterWeightSpace A (k • (χ : Module.Dual (Ql l) A)) := T_Wt A hst k χ hv
        rw [h] at h1
        apply hv0
        rw [← T_inv_apply ρ k v, (Submodule.mem_bot _).mp h1, map_zero]
      constructor
      rw [MulAction.index_stabilizer]
      exact ((Set.ncard_pos (hfin.subset hsub)).mpr ⟨_, MulAction.mem_orbit_self _⟩).ne'
    · intro u hu a ha
      have hu' : ∀ χ : Module.Dual (Ql l) A, CharacterWeightSpace A χ ≠ ⊥ → u⁻¹ • χ = χ := fun χ hχ =>
        (MulAction.stabilizer K χ).inv_mem (Subgroup.mem_iInf.mp hu ⟨χ, hχ⟩)
      apply LinearMap.ext
      intro v
      have hv : v ∈ WW A := by rw [WW_eq_top_of_isSolvable A hsol hst hspan]; trivial
      refine Submodule.iSup_induction (motive := fun v => cj ρ u a v = a v) _ hv ?_ (by simp) ?_
      · intro χ v hv
        by_cases hχ : CharacterWeightSpace A χ = ⊥
        · rw [hχ] at hv
          rw [(Submodule.mem_bot _).mp hv, map_zero, map_zero]
        · have h1 : T ρ u⁻¹ v ∈ CharacterWeightSpace A χ := by
            have := T_Wt A hst u⁻¹ χ hv
            rwa [show χ.comp (cA A hst u⁻¹⁻¹) = u⁻¹ • χ from rfl, hu' χ hχ] at this
          have h2 : a (T ρ u⁻¹ v) = χ ⟨a, ha⟩ • T ρ u⁻¹ v := h1 ⟨a, ha⟩
          have h3 : a v = χ ⟨a, ha⟩ • v := hv ⟨a, ha⟩
          rw [conjEnd_eq, Module.End.mul_apply, Module.End.mul_apply, h2, map_smul, T_apply_inv, h3]
      · intro v w h h'
        rw [map_add, map_add, h, h']

end FramedDeformation.LpScW3

end
end
section

open scoped Matrix Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology FramedDeformation.CongruenceLevelEstimate FramedDeformation.LinearPaths.EvaluationMap FramedDeformation.LpScSt

noncomputable section
namespace FramedDeformation.ScalarElementProof
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {K : Type} [Group K] {ι : Type} {n : ι → ℕ}
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (h : ∀ i g s t, ρ i g s t ∈ OE E)
def rO (i : ι) (g : K) : Matrix (Fin (n i)) (Fin (n i)) (OE E) := fun s t => ⟨ρ i g s t, h i g s t⟩
theorem integralRep_mul (i g g') : rO ρ h i (g * g') = rO ρ h i g * rO ρ h i g' := by
  ext s t; simp [rO, Matrix.mul_apply]
theorem integralRep_one (i) : rO ρ h i 1 = 1 := by
  ext s t; simp only [rO, map_one, Matrix.one_apply]; split_ifs <;> rfl
def integralAdjointAction : K →* ∀ i, Matrix (Fin (n i) × Fin (n i)) (Fin (n i) × Fin (n i)) (OE E) where
  toFun g i := rO ρ h i g ⊗ₖ (rO ρ h i g⁻¹)ᵀ
  map_one' := by funext i; simp [integralRep_one]
  map_mul' g g' := by
    funext i
    rw [Pi.mul_apply, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, ← integralRep_mul, ← integralRep_mul, mul_inv_rev]
def dd (g : K) (i : ι) (a b : Fin (n i) × Fin (n i)) : Ql l :=
  ρ i g a.1 b.1 * ρ i g⁻¹ b.2 a.2 - (1 : Matrix _ _ (Ql l)) a b
theorem coe_integralAdjointAction_sub_one (g i a b) : (((integralAdjointAction ρ h g - 1) i a b : OE E) : Ql l) = dd ρ g i a b := by
  simp only [dd, integralAdjointAction, rO, Pi.sub_apply, Pi.one_apply, Matrix.sub_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem l_ne : (l : OE E) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem cast_mul (k : ℕ) (y : ∀ i, Matrix (Fin (n i) × Fin (n i)) (Fin (n i) × Fin (n i)) (OE E)) (i a b) :
    ((l : ∀ i, Matrix (Fin (n i) × Fin (n i)) (Fin (n i) × Fin (n i)) (OE E)) ^ k * y) i a b =
      (l : OE E) ^ k * y i a b := by
  rw [← Nat.cast_pow, ← nsmul_eq_mul]; simp
theorem lev_iff (k : ℕ) (g : K) : Lev l (integralAdjointAction ρ h) k g ↔ ∀ i a b, ‖dd ρ g i a b‖ ≤ ‖(l : Ql l)‖ ^ k := by
  constructor
  · rintro ⟨y, hy⟩ i a b
    rw [← coe_integralAdjointAction_sub_one ρ h, hy, add_sub_cancel_left, cast_mul]
    simpa using nrm_pow_of_dvd (x := (l : OE E)) (N := k) (dvd_mul_right _ (y i a b))
  · intro H
    have : ∀ i a b, (l : OE E) ^ k ∣ (integralAdjointAction ρ h g - 1) i a b := fun i a b =>
      dvd_of_nrm (pow_ne_zero _ l_ne) (by rw [coe_integralAdjointAction_sub_one]; simpa using H i a b)
    choose y hy using this
    refine ⟨y, eq_add_of_sub_eq' ?_⟩
    funext i a b; exact (hy i a b).trans (cast_mul k y i a b).symm
theorem scal_of (g : K) (i : ι) (H : ∀ a b, dd ρ g i a b = 0) : ∃ z : Ql l, ρ i g = z • 1 := by
  rcases isEmpty_or_nonempty (Fin (n i)) with e | ⟨⟨u⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  have k : ∀ s t, ρ i g s t * ρ i g⁻¹ u u = (1 : Matrix _ _ (Ql l)) s t := fun s t => by
    have := H (s, u) (t, u)
    simpa [dd, sub_eq_zero, Matrix.one_apply] using this
  have k0 : ρ i g⁻¹ u u ≠ 0 := fun e => by simpa [e] using k u u
  refine ⟨(ρ i g⁻¹ u u)⁻¹, ?_⟩
  ext s t
  rw [Matrix.smul_apply, smul_eq_mul, ← k s t]; field_simp
include h in
theorem norm_adjointDiff_le_of_near_scalar (g : K) (i : ι) (z : Ql l) (ε : ℝ) (H : ∀ s t, ‖(ρ i g - z • 1) s t‖ ≤ ε) (a b) :
    ‖dd ρ g i a b‖ ≤ ε := by
  obtain ⟨s, u⟩ := a
  obtain ⟨t, v⟩ := b
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (H s s)
  have int : ∀ g s t, ‖ρ i g s t‖ ≤ 1 := fun g s t => (mem_coefficientRing_iff.1 (h i g s t)).2
  set e := ρ i g - z • 1 with he
  have a1 : ρ i g = z • 1 + e := by rw [he]; abel
  have a2 : z • ρ i g⁻¹ = 1 - ρ i g⁻¹ * e := by
    have : ρ i g⁻¹ * ρ i g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [← this, he, Matrix.mul_sub, Matrix.mul_smul, mul_one]; abel
  have a3 : ‖(ρ i g⁻¹ * e) v u‖ ≤ ε := by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e0 fun w _ => ?_
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (int _ _ _)).trans (H _ _)
  have a4 : ‖e s t * ρ i g⁻¹ v u‖ ≤ ε := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (int _ _ _)).trans (H _ _)
  have a5 := congrFun (congrFun a2 v) u
  have a6 := congrFun (congrFun a1 s) t
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at a5 a6
  by_cases st : s = t
  · subst st
    have : dd ρ g i (s, u) (s, v) = -(ρ i g⁻¹ * e) v u + e s s * ρ i g⁻¹ v u := by
      simp only [dd, Matrix.one_apply, Prod.mk.injEq, true_and, if_true, mul_one, eq_comm (a := u)] at a5 a6 ⊢
      rw [a6, add_mul, a5]; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) a4)
  · have : dd ρ g i (s, u) (t, v) = e s t * ρ i g⁻¹ v u := by
      simp only [dd, Matrix.one_apply, Prod.mk.injEq, st, false_and, if_false, mul_zero, zero_add, sub_zero] at a6 ⊢
      rw [a6]
    rwa [this]
end FramedDeformation.ScalarElementProof

namespace FramedDeformation.LpScSt
open FramedDeformation.ScalarElementProof
theorem filt_holds : Filt := by
  intro l _ E K _ _ _ _ ι _ n ρ i₀ ⟨fd, fam⟩ n1 hsc g c lim
  have h : ∀ i g s t, ρ i g s t ∈ OE E := fun i => (fam i).2.1
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have lp : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 l0
  have l1 : ‖(l : Ql l)‖ < 1 := LocalLiftingRing.norm_l
  have : Subsingleton (Fin (n i₀)) := by rw [n1]; infer_instance
  let z : Fin (n i₀) := ⟨0, by omega⟩
  let χ : K →* Ql l := Matrix.detMonoidHom.comp (ρ i₀)
  have χe : ∀ g, χ g = ρ i₀ g z z := fun g => Matrix.det_eq_elem_of_subsingleton _ z
  obtain ⟨T, hT⟩ := net fd lp
  have cd : ∀ i a b, Continuous fun g => dd ρ g i a b := fun i a b =>
    ((((fam i).1.matrix_elem _ _).mul (((fam i).1.comp continuous_inv).matrix_elem _ _))).sub continuous_const
  have cχ : Continuous fun g => ‖χ g - 1‖ := by
    simp only [χe]; exact (((fam i₀).1.matrix_elem _ _).sub continuous_const).norm
  obtain ⟨n₁, h₁⟩ := est (l := l) (integralAdjointAction ρ h) χ {x | ∀ i a b, x i a b ∈ T}
    (Set.Finite.pi' fun i => Set.Finite.pi' fun a => Set.Finite.pi' fun b => T.finite_toSet)
    (fun x => by
      choose t ht ht' using fun i a b => hT (x i a b)
      choose y hy using fun i a b => dvd_of_nrm (l_ne (E := E)) (b := x i a b - t i a b) (ht' i a b).le
      refine ⟨t, ht, y, eq_add_of_sub_eq' ?_⟩
      funext i; ext a b
      have := cast_mul (l := l) 1 y i a b
      rw [pow_one, pow_one] at this
      rw [this, ← hy]; rfl) l0 (fun g => by rw [χe]; exact (mem_coefficientRing_iff.1 (h _ _ _ _)).2)
    (fun t t0 => by
      by_contra con
      push Not at con
      let C : ℕ → Set K := fun k => {g | (∀ i a b, ‖dd ρ g i a b‖ ≤ ‖(l : Ql l)‖ ^ k) ∧ t ≤ ‖χ g - 1‖}
      have cl : ∀ k, IsClosed (C k) := fun k => by
        have e : C k = (⋂ i, ⋂ a, ⋂ b, {g | ‖dd ρ g i a b‖ ≤ ‖(l : Ql l)‖ ^ k}) ∩ {g | t ≤ ‖χ g - 1‖} := by
          ext g; simp [C]
        rw [e]
        refine IsClosed.inter ?_ (isClosed_le continuous_const cχ)
        exact isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b =>
          isClosed_le (cd i a b).norm continuous_const
      obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
        (fun k g hg => ⟨fun i a b => (hg.1 i a b).trans (pow_le_pow_of_le_one lp.le l1.le k.le_succ), hg.2⟩)
        (fun k => (con k).imp fun g hg => ⟨(lev_iff ρ h k g).1 hg.1, hg.2.le⟩) (cl 0).isCompact cl
      have hg' := Set.mem_iInter.1 hg
      have := hsc g fun i => scal_of ρ g i fun a b => norm_le_zero_iff.1
        (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one lp.le l1) fun k => (hg' k).1 i a b)
      have t1 := (hg' 0).2
      rw [χe, this, Matrix.one_apply_eq, sub_self, norm_zero] at t1
      exact absurd t0 (not_lt.2 t1))
  have ent : ∀ i s t, Tendsto (fun m => ‖dq ρ m (g m) i s t - (c i • (1 : Matrix _ _ (Ql l))) s t‖) atTop (𝓝 0) :=
    fun i s t => tendsto_iff_norm_sub_tendsto_zero.1
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim i) s) t)
  have lz : Tendsto (fun m => ‖dq ρ m (g m) i₀ z z‖) atTop (𝓝 ‖c i₀‖) := by
    simpa using (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim i₀) z) z).norm
  have bd : ∀ j : ℕ, ‖c i₀‖ ≤ ‖(l : Ql l)‖ ^ j := fun j => by
    refine le_of_tendsto lz ?_
    have ev : ∀ᶠ m in atTop, ∀ i s t, ‖dq ρ m (g m) i s t - (c i • (1 : Matrix _ _ (Ql l))) s t‖ ≤
        ‖(l : Ql l)‖ ^ (n₁ + j) :=
      eventually_all.2 fun i => eventually_all.2 fun s => eventually_all.2 fun t =>
        (ent i s t).eventually (ge_mem_nhds (pow_pos lp _))
    filter_upwards [ev] with m hm
    have pm : (l : Ql l) ^ m ≠ 0 := pow_ne_zero _ l0
    have := h₁ (j + m) (g m) ((lev_iff ρ h _ _).2 fun i => norm_adjointDiff_le_of_near_scalar ρ h _ i (1 + (l : Ql l) ^ m * c i) _ fun s t => by
      have e : (ρ i (g m) - (1 + (l : Ql l) ^ m * c i) • (1 : Matrix (Fin (n i)) (Fin (n i)) (Ql l)) :
          Matrix (Fin (n i)) (Fin (n i)) (Ql l)) s t =
          (l : Ql l) ^ m * (dq ρ m (g m) i s t - (c i • (1 : Matrix _ _ (Ql l))) s t) := by
        simp only [dq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp; ring
      rw [e, norm_mul, norm_pow, ← add_assoc, pow_add _ _ m, mul_comm]
      exact mul_le_mul_of_nonneg_right (hm i s t) (by positivity))
    rw [χe] at this
    simp only [dq, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul, norm_mul, norm_inv,
      norm_pow]
    rw [inv_mul_le_iff₀ (pow_pos lp _), ← pow_add]
    exact this.trans (pow_le_pow_of_le_one lp.le l1.le (by omega))
  exact norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one lp.le l1) bd)
end FramedDeformation.LpScSt
end
end
section

open AutomorphyLiftingStatement

namespace FramedDeformation.LpSk

attribute [local instance 100] LieRing.ofAssociativeRing

theorem commutator_mem_span_of_generators {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s t u : Set E}
    (h : ∀ a ∈ s, ∀ b ∈ t, a * b - b * a ∈ Submodule.span K u) {a b : E}
    (ha : a ∈ Submodule.span K s) (hb : b ∈ Submodule.span K t) :
    a * b - b * a ∈ Submodule.span K u := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz =>
      have e : x * (y + z) - (y + z) * x = (x * y - y * x) + (x * z - z * x) := by noncomm_ring
      rw [e]; exact add_mem hy hz
    | smul c y _ hy =>
      have e : x * (c • y) - (c • y) * x = c • (x * y - y * x) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [e]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x z _ _ hx hz =>
    have e : (x + z) * b - b * (x + z) = (x * b - b * x) + (z * b - b * z) := by noncomm_ring
    rw [e]; exact add_mem hx hz
  | smul c x _ hx =>
    have e : (c • x) * b - b * (c • x) = c • (x * b - b * x) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [e]; exact Submodule.smul_mem _ c hx

section
variable {l : ℕ} [Fact l.Prime] {L : Type} [LieRing L] [LieAlgebra ℚ_[l] L] {m : ℕ}
  (φ : L →ₗ[ℚ_[l]] Module.End (Ql l) (Fin m → Ql l))
  (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x)
include hφ

noncomputable def spanSub : LieSubalgebra (Ql l) (Module.End (Ql l) (Fin m → Ql l)) :=
  { Submodule.span (Ql l) (Set.range φ) with
    lie_mem' := fun {a b} ha hb => by
      rw [Ring.lie_def]
      refine commutator_mem_span_of_generators ?_ ha hb
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      rw [← hφ x y]
      exact Submodule.subset_span ⟨_, rfl⟩ }

theorem lieSpan_le_span {a : Module.End (Ql l) (Fin m → Ql l)}
    (ha : a ∈ LieSubalgebra.lieSpan (Ql l) (Module.End (Ql l) (Fin m → Ql l)) (Set.range φ)) :
    a ∈ Submodule.span (Ql l) (Set.range φ) := by
  have h : a ∈ spanSub φ hφ :=
    (LieSubalgebra.lieSpan_le.mpr (Submodule.subset_span : Set.range φ ⊆ spanSub φ hφ)) ha
  exact h

theorem derivedSeries_lieSpan_mem_span_image (j : ℕ) :
    ∀ x ∈ LieAlgebra.derivedSeries (Ql l)
      (LieSubalgebra.lieSpan (Ql l) (Module.End (Ql l) (Fin m → Ql l)) (Set.range φ)) j,
    (x : Module.End (Ql l) (Fin m → Ql l)) ∈
      Submodule.span (Ql l) (φ '' (LieAlgebra.derivedSeries ℚ_[l] L j : Set L)) := by
  induction j with
  | zero =>
    intro x _
    have h1 := lieSpan_le_span φ hφ x.2
    have h2 : φ '' (LieAlgebra.derivedSeries ℚ_[l] L 0 : Set L) = Set.range φ := by
      ext y; simp [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
    rw [h2]; exact h1
  | succ j ih =>
    intro x hx
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def] at hx
    have hx' := (LieSubmodule.mem_toSubmodule _).mpr hx
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
    set T := LieSubalgebra.lieSpan (Ql l) (Module.End (Ql l) (Fin m → Ql l)) (Set.range φ)
    have key : Submodule.span (Ql l) { ⁅a, b⁆ | (a ∈ LieAlgebra.derivedSeries (Ql l) T j)
        (b ∈ LieAlgebra.derivedSeries (Ql l) T j) } ≤
        (Submodule.span (Ql l) (φ '' (LieAlgebra.derivedSeries ℚ_[l] L (j + 1) : Set L))).comap
          T.incl.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LieHom.coe_toLinearMap,
        LieSubalgebra.coe_incl, LieSubalgebra.coe_bracket, Ring.lie_def]
      refine commutator_mem_span_of_generators ?_ (ih a ha) (ih b hb)
      rintro _ ⟨a', ha', rfl⟩ _ ⟨b', hb', rfl⟩
      rw [← hφ]
      refine Submodule.subset_span ⟨_, ?_, rfl⟩
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        ← LieAlgebra.derivedSeries_def]
      exact LieSubmodule.lie_mem_lie ha' hb'
    exact key hx'

end

end FramedDeformation.LpSk
end
section

open AutomorphyLiftingStatement

namespace FramedDeformation.LpScSt4

attribute [local instance 100] LieRing.ofAssociativeRing

theorem lieSpanSolvable_holds : FramedDeformation.LpScSt4.LieSpanSolvable := by
  intro l _ L _ _ _ _ m φ hφ
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff ℚ_[l] L).mp inferInstance
  refine (LieAlgebra.isSolvable_iff (Ql l) _).mpr ⟨k, ?_⟩
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  have h := FramedDeformation.LpSk.derivedSeries_lieSpan_mem_span_image φ hφ k x hx
  rw [hk] at h
  simp at h
  exact h

end FramedDeformation.LpScSt4

end
section

namespace FramedDeformation

theorem scal_holds : FramedDeformation.T.Scal :=
  LpScA.scal_of LpScT.torsZl LpScSt.epsInf_holds
    (LpScB.core_of
      (LpScE.lieEl_of LpScSt2.lieLimitAddClosed_holds LpScSt2.lieLimitPadicSmulClosed_holds LpScSt2.lieLimitConjStable_holds
        (LpScSt2.lieLimitBracketMemSpan_holds LpScSt2.lieLimitEntriesMem_holds LpScSt2.lieLimitConjStable_holds) LpScSt2.lieLimitEntriesMem_holds
        LpScSt2.lieLimitNonzeroEntry_holds LpScSt2.perf_holds LpScSt2.radAut_holds
        (LpScF.solvableLieImageIrreducible_of_lieSpanSolvable LpScSt4.lieSpanSolvable_holds LpScW3.conjStableSolvableLieIrreducible_holds) LpScSt2.avg_holds)
      LpScSt.filt_holds)

end FramedDeformation

end
