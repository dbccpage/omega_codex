import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Mathlib.SetTheory.Cardinal.NatCard
import Gln.Reciprocity.RegularWeight.Valuations.Determinants.DeterminantValuation
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.PrimaryPartPoints
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {T : Type} [CommRing T] {g : ℕ}

theorem primary_zero {X : AbelianSchemeWithAction O T g} (w : W) {S : SmallScheme₄} {t : S ⟶ Sp T} : L.IsPrimaryPoint X w (0 : X.X.Pt t) :=
  ⟨0, smul_zero _, map_zero _⟩

theorem primary_exponent_mono {X : AbelianSchemeWithAction O T g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp T} {x : X.X.Pt t} {n : ℕ}
    (h1 : L.l ^ n • x = 0) (h2 : orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0) (k : ℕ) :
    L.l ^ (k + n) • x = 0 ∧ orderActionOnPoints X.i ((1 - L.e w) ^ (k + n)) x = 0 := by
  refine ⟨?_, ?_⟩
  · rw [pow_add, mul_smul, h1, smul_zero]
  · rw [pow_add, pt_mul, h2]; exact map_zero _

theorem primary_add {X : AbelianSchemeWithAction O T g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp T} {x y : X.X.Pt t} (hx : L.IsPrimaryPoint X w x)
    (hy : L.IsPrimaryPoint X w y) : L.IsPrimaryPoint X w (x + y) := by
  obtain ⟨n, h1, h2⟩ := hx
  obtain ⟨m, h3, h4⟩ := hy
  obtain ⟨a1, a2⟩ := primary_exponent_mono L h1 h2 m
  obtain ⟨b1, b2⟩ := primary_exponent_mono L h3 h4 n
  rw [add_comm n m] at b1 b2
  exact ⟨m + n, by rw [smul_add, a1, b1, add_zero], by rw [orderActionOnPoints, map_add]; rw [orderActionOnPoints] at a2 b2; rw [a2, b2, add_zero]⟩

theorem primary_neg {X : AbelianSchemeWithAction O T g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp T} {x : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) :
    L.IsPrimaryPoint X w (-x) := by
  obtain ⟨n, h1, h2⟩ := hx
  exact ⟨n, by rw [smul_neg, h1, neg_zero], by rw [orderActionOnPoints, map_neg]; rw [orderActionOnPoints] at h2; rw [h2, neg_zero]⟩

theorem lin_app {X Y : AbelianSchemeWithAction O T g} {φ : Hom X.X Y.X} (hφ : IsOrderLinearHom X.i Y.i φ) (b : O) {S : SmallScheme₄} {t : S ⟶ Sp T}
    (x : X.X.Pt t) : Hom.app φ t (orderActionOnPoints X.i b x) = orderActionOnPoints Y.i b (Hom.app φ t x) := by
  have := congrArg (fun ψ => Hom.app ψ t x) (hφ b)
  simp only [Hom.comp_app] at this
  exact this

theorem primary_act {X : AbelianSchemeWithAction O T g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp T} {x : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) (b : O) :
    L.IsPrimaryPoint X w (orderActionOnPoints X.i b x) := by
  obtain ⟨n, h1, h2⟩ := hx
  refine ⟨n, ?_, ?_⟩
  · rw [orderActionOnPoints, ← map_nsmul, h1]; exact map_zero _
  · rw [← pt_mul, mul_comm, pt_mul, h2]; exact map_zero _

theorem primary_map_of_linear {X Y : AbelianSchemeWithAction O T g} {φ : Hom X.X Y.X} (hφ : IsOrderLinearHom X.i Y.i φ) {w : W} {S : SmallScheme₄} {t : S ⟶ Sp T}
    {x : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) : L.IsPrimaryPoint Y w (Hom.app φ t x) := by
  obtain ⟨n, h1, h2⟩ := hx
  refine ⟨n, ?_, ?_⟩
  · rw [← map_nsmul, h1]; exact map_zero _
  · rw [← lin_app hφ, h2]; exact map_zero _

theorem app_eq_zero_of_app_unit_act_eq_zero {X Y : AbelianSchemeWithAction O T g} {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) {w : W} {b : O} (hb : L.IsUnitAtPlace w b)
    {S : SmallScheme₄} {t : S ⟶ Sp T} {x : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) (h0 : Hom.app f t (orderActionOnPoints X.i b x) = 0) :
    Hom.app f t x = 0 := by
  obtain ⟨n, hn, hp⟩ := hx
  obtain ⟨b', a, c, hb'⟩ := exists_inverse_mod_pow_of_unitAt L hb n
  have h2 : orderActionOnPoints X.i (b' * b) x = x := by
    rw [mul_comm b' b, hb', pt_add, pt_add, pt_one, mul_comm _ a, ← Nat.cast_pow, pt_kill _ _ _ _ hn, mul_comm _ c,
      pt_mul _ c, hp]
    simp only [add_zero]; exact (add_eq_left).2 (map_zero _)
  rw [← h2, pt_mul, lin_app hf, h0]
  exact map_zero _

theorem kernel_comp_unit_iff {X Y : AbelianSchemeWithAction O T g} {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) {w : W} {b : O} (hb : L.IsUnitAtPlace w b)
    (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A) :
    L.KernelAtPlace w (Hom.comp f (End.h (X.i b))) A x ↔ L.KernelAtPlace w f A x := by
  refine ⟨fun ⟨h1, h2⟩ => ⟨app_eq_zero_of_app_unit_act_eq_zero L hf hb h2 (by rw [Hom.comp_app] at h1; exact h1), h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
  rw [Hom.comp_app]
  change Hom.app f _ (orderActionOnPoints X.i b x) = 0
  rw [lin_app hf, h1]; exact map_zero _


theorem app_map {X Y : AbS T g} (φ : Hom X Y) {A B : Type} [CommRing A] [Algebra T A] [CommRing B] [Algebra T B]
    (h : A →ₐ[T] B) (x : X.P A) : P.map Y h (Hom.app φ _ x) = Hom.app φ _ (P.map X h x) :=
  (Hom.app_res φ _ _ x).symm

theorem cong_app {X Y : AbS T g} (φ : Hom X Y) {A : Type} [CommRing A] [Algebra T A] {a : A} {z : X.P A}
    (h : Cong a z) : Cong a (Hom.app φ _ z) := by
  unfold Cong at *; rw [app_map, h]; exact map_zero _

theorem cong_zero {X : AbS T g} {A : Type} [CommRing A] [Algebra T A] (a : A) : Cong a (0 : X.P A) := by
  unfold Cong; exact map_zero _

theorem kills_kernel_geometric_of_integral (hS : IntegralPointsReduction) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) [Algebra T 𝒪] [Algebra T Ω]
    [IsScalarTower T 𝒪 Ω] {w : W} {Y Z Y' : AbelianSchemeWithAction O T g} (ρ : Hom Y.X Z.X) (φ : Hom Y.X Y'.X)
    (h : ∀ z : Y.X.P 𝒪, L.KernelAtPlace w ρ 𝒪 z → Hom.app φ _ z = 0) : ∀ z : Y.X.P Ω, L.KernelAtPlace w ρ Ω z → Hom.app φ _ z = 0 := by
  intro z ⟨h1, n, h2, h3⟩
  obtain ⟨hY, -⟩ := hS Ω 𝒪 T g Y.X
  obtain ⟨hZ, -⟩ := hS Ω 𝒪 T g Z.X
  obtain ⟨z₀, rfl⟩ := hY.2 z
  have e1 : Hom.app ρ _ z₀ = 0 := hZ.1 (by rw [map_zero]; exact (app_map ρ _ z₀).trans h1)
  have e2 : L.l ^ n • z₀ = 0 := hY.1 (by rw [map_zero, map_nsmul]; exact h2)
  have e3 : orderActionOnPoints Y.i ((1 - L.e w) ^ n) z₀ = 0 :=
    hY.1 (by rw [map_zero]; exact (app_map (End.h (Y.i ((1 - L.e w) ^ n))) _ z₀).trans h3)
  rw [← app_map, h z₀ ⟨e1, n, e2, e3⟩, map_zero]

theorem kill_all {G H : Type} [AddCommGroup G] [AddCommGroup H] (p : G → Prop) (h0 : p 0)
    (hs : ∀ x y, p x → p y → p (x - y)) (φ : G →+ H) {q : ℕ} (hq : q.Prime)
    (hc : Nat.card {x // p x ∧ x ≠ 0} = q - 1) {x₀ : G} (hx₀ : p x₀) (hne : x₀ ≠ 0) (hφ : φ x₀ = 0) :
    ∀ x, p x → φ x = 0 := by
  classical
  have hneg : ∀ a, p a → p (-a) := fun a ha => by simpa using hs 0 a h0 ha
  let K : AddSubgroup G :=
    { carrier := {x | p x}
      zero_mem' := h0
      add_mem' := fun {a b} ha hb => by simpa using hs a (-b) ha (hneg b hb)
      neg_mem' := fun {a} ha => hneg a ha }
  have hq1 : q - 1 ≠ 0 := by have := hq.two_le; omega
  have : Finite {x // p x ∧ x ≠ 0} := Nat.finite_of_card_ne_zero (by rw [hc]; exact hq1)
  let e1 : {b : {x // p x} // b ≠ ⟨0, h0⟩} ≃ {x // p x ∧ x ≠ 0} :=
    { toFun := fun b => ⟨b.1.1, b.1.2, fun h => b.2 (Subtype.ext h)⟩,
      invFun := fun c => ⟨⟨c.1, c.2.1⟩, fun h => c.2.2 (congrArg Subtype.val h)⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hK : Nat.card K = q := by
    have h1 : Nat.card K = Nat.card {x // p x} := rfl
    have : Finite {b : {x // p x} // b ≠ ⟨0, h0⟩} := Finite.of_equiv _ e1.symm
    rw [h1, ← Nat.card_congr (Equiv.optionSubtypeNe (⟨0, h0⟩ : {x // p x})), Finite.card_option,
      Nat.card_congr e1, hc]
    have := hq.two_le; omega
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact hq.ne_zero)
  have hle : AddSubgroup.zmultiples x₀ ≤ K := AddSubgroup.zmultiples_le_of_mem hx₀
  have hd := AddSubgroup.card_dvd_of_le hle
  rw [hK] at hd
  rcases (Nat.dvd_prime hq).1 hd with h1 | h1
  · exfalso
    have := AddSubgroup.eq_bot_of_card_eq _ h1
    exact hne (by
      have hm : x₀ ∈ AddSubgroup.zmultiples x₀ := AddSubgroup.mem_zmultiples x₀
      rw [this] at hm; exact hm)
  · have heq := AddSubgroup.eq_of_le_of_card_ge hle (by rw [hK, h1])
    intro x hx
    have hm : x ∈ AddSubgroup.zmultiples x₀ := by rw [heq]; exact hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hm
    rw [map_zsmul, hφ, smul_zero]

end UnitaryVanishing.PrimaryPartPoints
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.IsogenyChainSteps
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyAtPlaceCancellation _root_.UnitaryVanishing.PrimaryPartPoints
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) {T : Type}
  [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω]
  [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]

theorem lin_comp {X Y Z : AbelianSchemeWithAction O T g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (hf : IsOrderLinearHom X.i Y.i f)
    (hf' : IsOrderLinearHom Y.i Z.i f') : IsOrderLinearHom X.i Z.i (Hom.comp f' f) := fun b => by
  rw [Hom.comp_assoc, hf b, ← Hom.comp_assoc, hf' b, Hom.comp_assoc]

theorem mem_allVertices_of_le {a : ℕ} (h : a ≤ 2 * Rank.r) : a ∈ jA := Finset.mem_range.2 (by omega)

variable {L}
variable {w : W} {t : ℕ} {X : AbelianSchemeWithAction O T g} {c : Cl.Pic X.X.A}

theorem chain_map_isQ (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ} (h : a ≤ 2 * Rank.r) : IsLinearQuasiInvertible (C.y a).f :=
  isQuasiInvertible_of_isogenyAtPlace (C.typ a (mem_allVertices_of_le h)).2.toAtW

theorem dg_of_chain (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ} (h : a ≤ 2 * Rank.r) : L.HasKernelDegreeAtPlace w (C.y a).f a := by
  have := (C.typ a (mem_allVertices_of_le h)).2.dg
  rwa [Nat.sub_sub_self h] at this

theorem chain_kernel_mono (C : IsogenyChainAtPlace L w t X c jA) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * Rank.r) {A : Type} [CommRing A]
    [Algebra T A] {x : X.X.P A} (hx : L.IsPrimaryPoint X w x) (h0 : Hom.app (C.y a).f _ x = 0) : Hom.app (C.y b).f _ x = 0 :=
  (kernelAt_le_of_dividesAt L (chain_map_isQ C hb).1 (C.dv a (mem_allVertices_of_le (hab.trans hb)) b (mem_allVertices_of_le hb) hab) A x ⟨h0, hx⟩).1

theorem step_q (K : LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ} (ha : a < 2 * Rank.r) {b : O} (hb : L.IsUnitAtPlace w b)
    (ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X) (hρ : Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) :
    IsLinearQuasiInvertible ρ ∧ L.HasKernelDegreeAtPlace w ρ 1 := by
  have hq2 : IsLinearQuasiInvertible (Hom.comp ρ (C.y a).f) := by
    rw [← hρ]; exact q_comp (q_act X (ne_zero_of_unitAt L w hb)) (chain_map_isQ C ha)
  have hq : IsLinearQuasiInvertible ρ := q_cancel (chain_map_isQ C ha.le) hq2
  refine ⟨hq, ?_⟩
  obtain ⟨d, hd⟩ := (K.dg _ _ L g T w (C.y a).Y (C.y (a + 1)).Y (C.y (a + 1)).Y ρ hq).1
  have h1 := (K.dg _ _ L g T w X (C.y a).Y (C.y (a + 1)).Y (C.y a).f (chain_map_isQ C ha.le)).2.2.1 ρ a d hq (dg_of_chain C ha.le) hd
  have h2 := (K.dg _ _ L g T w X X (C.y (a + 1)).Y (End.h (X.i b)) (q_act X (ne_zero_of_unitAt L w hb))).2.2.1 (C.y (a + 1)).f 0
    (a + 1) (chain_map_isQ C ha) ((K.dg _ _ L g T w X X X (End.h (X.i b)) (q_act X (ne_zero_of_unitAt L w hb))).2.2.2.2.2 b hb) (dg_of_chain C ha)
  rw [hρ] at h2
  have := (K.dg _ _ L g T w X (C.y (a + 1)).Y (C.y (a + 1)).Y (Hom.comp ρ (C.y a).f) hq2).2.1 _ _ h1 h2
  have hd1 : d = 1 := by omega
  rwa [hd1] at hd


variable {X' : AbelianSchemeWithAction O T g} {c' : Cl.Pic X'.X.A}

theorem not_sub (hG : KernelsOnGeometricGenericFibre) (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ} (ha : a < 2 * Rank.r)
    (h : ∀ x : X.X.P Ω, L.KernelAtPlace w (C.y (a + 1)).f Ω x → Hom.app (C.y a).f _ x = 0) : False := by
  have h1 := (hG _ _ L g Ω T w X _ _ (chain_map_isQ C ha.le)).1 a (dg_of_chain C ha.le)
  have h2 := (hG _ _ L g Ω T w X _ _ (chain_map_isQ C ha)).1 (a + 1) (dg_of_chain C ha)
  have hl := L.prime.two_le
  have : Finite {x : X.X.P Ω // L.KernelAtPlace w (C.y a).f Ω x} :=
    Nat.finite_of_card_ne_zero (by rw [h1]; exact pow_ne_zero _ (by omega))
  have h3 := Nat.card_le_card_of_injective
    (fun x : {x : X.X.P Ω // L.KernelAtPlace w (C.y (a + 1)).f Ω x} => (⟨x.1, h x.1 x.2, x.2.2⟩ :
      {x : X.X.P Ω // L.KernelAtPlace w (C.y a).f Ω x})) (fun x y hxy => by have := congrArg Subtype.val hxy; exact Subtype.ext this)
  rw [h1, h2] at h3
  have := Nat.pow_lt_pow_right (show 1 < L.l by omega) (Nat.lt_succ_self a)
  exact absurd h3 (not_le.2 this)

theorem step_low (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (C : IsogenyChainAtPlace L w t X c jA) (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X) (j : ℕ)
    (hU : IsUCorrespondencePoint C C' γ j Ω) {a : ℕ} (ha : a < j) {b₁ b₁' b₂ : O} (hb₁ : L.IsUnitAtPlace w b₁) (hb₁' : L.IsUnitAtPlace w b₁') (hb₂ : L.IsUnitAtPlace w b₂)
    (ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X) (hρ : Hom.comp (C.y (a + 1)).f (End.h (X.i b₁)) = Hom.comp ρ (C.y a).f)
    (ρ' : Hom (C'.y a).Y.X (C'.y (a + 1)).Y.X)
    (hρ' : Hom.comp (C'.y (a + 1)).f (End.h (X'.i b₁')) = Hom.comp ρ' (C'.y a).f)
    (ψ : Hom (C.y a).Y.X (C'.y a).Y.X) (hψ : Hom.comp (Hom.comp (C'.y a).f γ) (End.h (X.i b₂)) = Hom.comp ψ (C.y a).f)
    (hq : IsLinearQuasiInvertible ρ) (hc : Nat.card {z : (C.y a).Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} = L.l - 1) :
    IsOrderLinearHom (C.y a).Y.i (C'.y a).Y.i ψ ∧ (∀ z : (C.y a).Y.X.P 𝒪, L.KernelAtPlace w ρ 𝒪 z → L.KernelAtPlace w ρ' 𝒪 (Hom.app ψ _ z)) ∧
      ∀ z : (C.y a).Y.X.P 𝒪, L.KernelAtPlace w ρ 𝒪 z → Hom.app ψ _ z = 0 → z = 0 := by
  have hj := hU.le
  have qa := chain_map_isQ C (show a ≤ 2 * Rank.r by omega)
  have qa1 := chain_map_isQ C (show a + 1 ≤ 2 * Rank.r by omega)
  have qa' := chain_map_isQ C' (show a ≤ 2 * Rank.r by omega)
  have qa1' := chain_map_isQ C' (show a + 1 ≤ 2 * Rank.r by omega)
  have lγ := hU.quasiIsogeny.1
  have lfγ : IsOrderLinearHom X.i (C'.y a).Y.i (Hom.comp (C'.y a).f γ) := lin_comp lγ qa'.1
  have lψ : IsOrderLinearHom (C.y a).Y.i (C'.y a).Y.i ψ := lin_cancel qa (by
    rw [← hψ]; exact lin_comp (q_act X (ne_zero_of_unitAt L w hb₂)).1 lfγ)
  have lρ' : IsOrderLinearHom (C'.y a).Y.i (C'.y (a + 1)).Y.i ρ' := lin_cancel qa' (by
    rw [← hρ']; exact lin_comp (q_act X' (ne_zero_of_unitAt L w hb₁')).1 qa1'.1)
  have eψ : ∀ {S : SmallScheme₄} {t : S ⟶ Sp T} (y : X.X.Pt t), Hom.app ψ t (Hom.app (C.y a).f t y) =
      Hom.app (C'.y a).f t (Hom.app γ t (orderActionOnPoints X.i b₂ y)) := fun y => by
    have := congrArg (fun φ => Hom.app φ _ y) hψ; simp only [Hom.comp_app] at this; exact this.symm
  have eρ' : ∀ {S : SmallScheme₄} {t : S ⟶ Sp T} (y : X'.X.Pt t), Hom.app ρ' t (Hom.app (C'.y a).f t y) =
      Hom.app (C'.y (a + 1)).f t (orderActionOnPoints X'.i b₁' y) := fun y => by
    have := congrArg (fun φ => Hom.app φ _ y) hρ'; simp only [Hom.comp_app] at this; exact this.symm
  have kρ : ∀ (x : X.X.P Ω), L.KernelAtPlace w (Hom.comp ρ (C.y a).f) Ω x ↔ L.KernelAtPlace w (C.y (a + 1)).f Ω x := fun x => by
    rw [← hρ]; exact kernel_comp_unit_iff L qa1.1 hb₁ Ω x
  have kψ : ∀ (x : X.X.P Ω), L.KernelAtPlace w (Hom.comp ψ (C.y a).f) Ω x ↔ L.KernelAtPlace w (Hom.comp (C'.y a).f γ) Ω x := fun x => by
    rw [← hψ]; exact kernel_comp_unit_iff L lfγ hb₂ Ω x
  refine ⟨lψ, ?_, ?_⟩
  · have hq2 : IsLinearQuasiInvertible (Hom.comp ρ (C.y a).f) := by
      rw [← hρ]; exact q_comp (q_act X (ne_zero_of_unitAt L w hb₁)) qa1
    have hd : L.DividesAtPlace w (Hom.comp ρ (C.y a).f) (Hom.comp (Hom.comp ρ' ψ) (C.y a).f) := by
      refine (hG _ _ L g Ω T w X _ _ hq2).2 _ _ (lin_comp qa.1 (lin_comp lψ lρ')) ?_
      intro x hx
      obtain ⟨hx1, hxP⟩ := (kρ x).1 hx
      rw [Hom.comp_app, Hom.comp_app, eψ, eρ', lin_app qa1'.1]
      have : Hom.app (C'.y (a + 1)).f _ (Hom.app γ _ (orderActionOnPoints X.i b₂ x)) = 0 :=
        (hU.low (a + 1) (by omega) (orderActionOnPoints X.i b₂ x) (primary_act L hxP b₂)).2
          ⟨orderActionOnPoints X.i b₂ x, 0, primary_act L hxP b₂, primary_zero L w, (add_zero _).symm,
            by rw [lin_app qa1.1, hx1]; exact map_zero _, map_zero _⟩
      rw [this]; exact map_zero _
    have hk := kernelAt_le_of_dividesAt L (lin_comp lψ lρ') ((dividesAt_comp_right_iff L qa).1 hd)
    intro z hz
    obtain ⟨h1, h2⟩ := hk 𝒪 z hz
    exact ⟨by rw [Hom.comp_app] at h1; exact h1, primary_map_of_linear L lψ h2⟩
  · intro z hz hψz
    by_contra hne
    have hall := kill_all (fun z => L.KernelAtPlace w ρ 𝒪 z) ⟨map_zero _, primary_zero L w⟩
      (fun x y hx hy => ⟨by rw [map_sub, hx.1, hy.1, sub_zero], by
        have := primary_add L hx.2 (primary_neg L hy.2); rwa [← sub_eq_add_neg] at this⟩)
      (Hom.app ψ _) L.prime hc hz hne hψz
    have hΩ := kills_kernel_geometric_of_integral L hS 𝒪 ρ ψ hall
    have hd : L.DividesAtPlace w ρ ψ := (hG _ _ L g Ω T w (C.y a).Y _ ρ hq).2 _ ψ lψ hΩ
    have hk := kernelAt_le_of_dividesAt L (lin_comp qa.1 lψ) (dividesAt_comp_right L qa.1 hd)
    refine not_sub (Ω := Ω) hG C (show a < 2 * Rank.r by omega) fun x hx => ?_
    have h1 := hk Ω x ((kρ x).2 hx)
    obtain ⟨h2, -⟩ := (kψ x).1 h1
    rw [Hom.comp_app] at h2
    obtain ⟨x₁, x₂, p₁, p₂, rfl, e₁, e₂⟩ := (hU.low a (by omega) x hx.2).1 h2
    have f1 : Hom.app (C.y (a + 1)).f _ x₁ = 0 := chain_kernel_mono C (Nat.le_succ a) (by omega) p₁ e₁
    have f2 : Hom.app (C.y (a + 1)).f _ x₂ = 0 := by
      have := hx.1; rw [map_add, f1, zero_add] at this; exact this
    have f3 : Hom.app (C.y j).f _ x₂ = 0 := chain_kernel_mono C (show a + 1 ≤ j by omega) hj p₂ f2
    have := hU.dis x₂ p₂ e₂ f3
    rw [this, add_zero]; exact e₁


theorem not_sub2 (hG : KernelsOnGeometricGenericFibre) {Y₁ Y₂ : AbelianSchemeWithAction O T g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂)
    {d : ℕ} (h₁ : L.HasKernelDegreeAtPlace w f₁ d) (h₂ : L.HasKernelDegreeAtPlace w f₂ (d + 1))
    (h : ∀ x : X.X.P Ω, L.KernelAtPlace w f₂ Ω x → Hom.app f₁ _ x = 0) : False := by
  have h1 := (hG _ _ L g Ω T w X _ _ q₁).1 d h₁
  have h2 := (hG _ _ L g Ω T w X _ _ q₂).1 (d + 1) h₂
  have hl := L.prime.two_le
  have : Finite {x : X.X.P Ω // L.KernelAtPlace w f₁ Ω x} :=
    Nat.finite_of_card_ne_zero (by rw [h1]; exact pow_ne_zero _ (by omega))
  have h3 := Nat.card_le_card_of_injective
    (fun x : {x : X.X.P Ω // L.KernelAtPlace w f₂ Ω x} => (⟨x.1, h x.1 x.2, x.2.2⟩ : {x : X.X.P Ω // L.KernelAtPlace w f₁ Ω x}))
    (fun x y hxy => by have := congrArg Subtype.val hxy; exact Subtype.ext this)
  rw [h1, h2] at h3
  have := Nat.pow_lt_pow_right (show 1 < L.l by omega) (Nat.lt_succ_self d)
  exact absurd h3 (not_le.2 this)

theorem step_high (K : LocalIsogenyCalculus) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (C : IsogenyChainAtPlace L w t X c jA) (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X)
    (j : ℕ) (hU : IsUCorrespondencePoint C C' γ j Ω) {a : ℕ} (ha : j ≤ a) (ha2 : a < 2 * Rank.r) {b₁ b₁' b₂ : O} (hb₁ : L.IsUnitAtPlace w b₁)
    (hb₁' : L.IsUnitAtPlace w b₁') (hb₂ : L.IsUnitAtPlace w b₂)
    (ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X) (hρ : Hom.comp (C.y (a + 1)).f (End.h (X.i b₁)) = Hom.comp ρ (C.y a).f)
    (ρ' : Hom (C'.y a).Y.X (C'.y (a + 1)).Y.X)
    (hρ' : Hom.comp (C'.y (a + 1)).f (End.h (X'.i b₁')) = Hom.comp ρ' (C'.y a).f)
    (ψ : Hom (C'.y a).Y.X (C.y a).Y.X)
    (hψ : Hom.comp (Hom.comp (C.y a).f (L.mul X 1)) (End.h (X.i b₂)) = Hom.comp ψ (Hom.comp (C'.y a).f γ))
    (hq : IsLinearQuasiInvertible ρ') (hc : Nat.card {z : (C'.y a).Y.X.P 𝒪 // L.KernelAtPlace w ρ' 𝒪 z ∧ z ≠ 0} = L.l - 1) :
    IsOrderLinearHom (C'.y a).Y.i (C.y a).Y.i ψ ∧ (∀ z : (C'.y a).Y.X.P 𝒪, L.KernelAtPlace w ρ' 𝒪 z → L.KernelAtPlace w ρ 𝒪 (Hom.app ψ _ z)) ∧
      ∀ z : (C'.y a).Y.X.P 𝒪, L.KernelAtPlace w ρ' 𝒪 z → Hom.app ψ _ z = 0 → z = 0 := by
  have qa := chain_map_isQ C (show a ≤ 2 * Rank.r by omega)
  have qa1 := chain_map_isQ C (show a + 1 ≤ 2 * Rank.r by omega)
  have qa' := chain_map_isQ C' (show a ≤ 2 * Rank.r by omega)
  have qa1' := chain_map_isQ C' (show a + 1 ≤ 2 * Rank.r by omega)
  have qγ := hU.quasiIsogeny
  have qfγ : IsLinearQuasiInvertible (Hom.comp (C'.y a).f γ) := q_comp qγ qa'
  have qfγ1 : IsLinearQuasiInvertible (Hom.comp (C'.y (a + 1)).f γ) := q_comp qγ qa1'
  have lm : IsOrderLinearHom X.i (C.y a).Y.i (Hom.comp (C.y a).f (L.mul X 1)) := lin_comp (mul_lin L X 1) qa.1
  have lψ : IsOrderLinearHom (C'.y a).Y.i (C.y a).Y.i ψ := lin_cancel qfγ (by
    rw [← hψ]; exact lin_comp (q_act X (ne_zero_of_unitAt L w hb₂)).1 lm)
  have lρ : IsOrderLinearHom (C.y a).Y.i (C.y (a + 1)).Y.i ρ := lin_cancel qa (by
    rw [← hρ]; exact lin_comp (q_act X (ne_zero_of_unitAt L w hb₁)).1 qa1.1)
  have eψ : ∀ {S : SmallScheme₄} {t : S ⟶ Sp T} (y : X.X.Pt t), Hom.app ψ t (Hom.app (C'.y a).f t (Hom.app γ t y)) =
      Hom.app (C.y a).f t (L.l • orderActionOnPoints X.i b₂ y) := fun y => by
    have := congrArg (fun φ => Hom.app φ _ y) hψ
    simp only [Hom.comp_app, Hom.app_nsmul_id, pow_one] at this; exact this.symm
  have eρ : ∀ {S : SmallScheme₄} {t : S ⟶ Sp T} (y : X.X.Pt t), Hom.app ρ t (Hom.app (C.y a).f t y) =
      Hom.app (C.y (a + 1)).f t (orderActionOnPoints X.i b₁ y) := fun y => by
    have := congrArg (fun φ => Hom.app φ _ y) hρ; simp only [Hom.comp_app] at this; exact this.symm
  have eρ' : ∀ {S : SmallScheme₄} {t : S ⟶ Sp T} (y : X'.X.Pt t), Hom.app ρ' t (Hom.app (C'.y a).f t y) =
      Hom.app (C'.y (a + 1)).f t (orderActionOnPoints X'.i b₁' y) := fun y => by
    have := congrArg (fun φ => Hom.app φ _ y) hρ'; simp only [Hom.comp_app] at this; exact this.symm
  have k1 : ∀ x : X.X.P Ω, L.IsPrimaryPoint X w x → (Hom.app ρ' _ (Hom.app (C'.y a).f _ (Hom.app γ _ x)) = 0 ↔
      Hom.app (C'.y (a + 1)).f _ (Hom.app γ _ x) = 0) := fun x hx => by
    rw [eρ', ← lin_app qγ.1]
    constructor
    · intro h
      have := app_eq_zero_of_app_unit_act_eq_zero L qfγ1.1 hb₁' hx (by rw [Hom.comp_app]; exact h)
      rwa [Hom.comp_app] at this
    · intro h; rw [lin_app qγ.1, lin_app qa1'.1, h]; exact map_zero _
  have hq3 : IsLinearQuasiInvertible (Hom.comp ρ' (Hom.comp (C'.y a).f γ)) := by
    rw [← Hom.comp_assoc, ← hρ', Hom.comp_assoc]
    exact q_comp (q_comp qγ (q_act X' (ne_zero_of_unitAt L w hb₁'))) qa1'
  refine ⟨lψ, ?_, ?_⟩
  · have hd : L.DividesAtPlace w (Hom.comp ρ' (Hom.comp (C'.y a).f γ)) (Hom.comp (Hom.comp ρ ψ) (Hom.comp (C'.y a).f γ)) := by
      refine (hG _ _ L g Ω T w X _ _ hq3).2 _ _ (lin_comp qfγ.1 (lin_comp lψ lρ)) ?_
      intro x ⟨hx1, hxP⟩
      rw [Hom.comp_app, Hom.comp_app] at hx1
      rw [Hom.comp_app, Hom.comp_app, Hom.comp_app, eψ, eρ, ← map_nsmul, lin_app qa1.1,
        lin_app qa1.1]
      have h2 := ((hU.high (a + 1) (by omega) (by omega) x hxP).1 ((k1 x hxP).1 hx1)).2
      rw [h2]; simp only [map_zero]
    have hk := kernelAt_le_of_dividesAt L (lin_comp lψ lρ) ((dividesAt_comp_right_iff L qfγ).1 hd)
    intro z hz
    obtain ⟨h1, h2⟩ := hk 𝒪 z hz
    exact ⟨by rw [Hom.comp_app] at h1; exact h1, primary_map_of_linear L lψ h2⟩
  · intro z hz hψz
    by_contra hne
    have hall := kill_all (fun z => L.KernelAtPlace w ρ' 𝒪 z) ⟨map_zero _, primary_zero L w⟩
      (fun x y hx hy => ⟨by rw [map_sub, hx.1, hy.1, sub_zero], by
        have := primary_add L hx.2 (primary_neg L hy.2); rwa [← sub_eq_add_neg] at this⟩)
      (Hom.app ψ _) L.prime hc hz hne hψz
    have hΩ := kills_kernel_geometric_of_integral L hS 𝒪 ρ' ψ hall
    have hd : L.DividesAtPlace w ρ' ψ := (hG _ _ L g Ω T w (C'.y a).Y _ ρ' hq).2 _ ψ lψ hΩ
    have hk := kernelAt_le_of_dividesAt L (lin_comp qfγ.1 lψ) (dividesAt_comp_right L qfγ.1 hd)
    obtain ⟨dγ, hdγ⟩ := (K.dg _ _ L g T w X X' X' γ qγ).1
    have hD := (K.dg _ _ L g T w X X' (C'.y a).Y γ qγ).2.2.1 _ dγ a qa' hdγ (dg_of_chain C' (show a ≤ 2 * Rank.r by omega))
    have hD1 := (K.dg _ _ L g T w X X' (C'.y (a + 1)).Y γ qγ).2.2.1 _ dγ (a + 1) qa1' hdγ
      (dg_of_chain C' (show a + 1 ≤ 2 * Rank.r by omega))
    refine not_sub2 (Ω := Ω) hG qfγ qfγ1 hD (by rw [← add_assoc] at hD1; exact hD1) fun x ⟨hx1, hxP⟩ => ?_
    rw [Hom.comp_app] at hx1 ⊢
    have h1 := hk Ω x ⟨by rw [Hom.comp_app, Hom.comp_app]; exact (k1 x hxP).2 hx1, hxP⟩
    obtain ⟨h2, -⟩ := h1
    rw [Hom.comp_app, Hom.comp_app, eψ] at h2
    have h3 : Hom.app (C.y a).f _ (L.l • x) = 0 := by
      have := app_eq_zero_of_app_unit_act_eq_zero L lm hb₂ hxP (by rw [Hom.comp_app, Hom.app_nsmul_id, pow_one, map_nsmul, ← map_nsmul]; exact h2)
      rwa [Hom.comp_app, Hom.app_nsmul_id, pow_one] at this
    have h4 := ((hU.high (a + 1) (by omega) (by omega) x hxP).1 hx1).1
    exact (hU.high a ha (by omega) x hxP).2 ⟨h4, h3⟩

end UnitaryVanishing.IsogenyChainSteps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.ValuationDeterminantRelation
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel _root_.UnitaryVanishing.PrimaryPartPoints
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {T : Type}
  [CommRing T] [Algebra T 𝒪] {w : W}

theorem vax {v : 𝒪 → ℝ} (hv : IsNormalisedAddValuation v L.l) : UnitaryVanishing.DeterminantValuationKernel.VAx v L.l := ⟨hv.mul, hv.dvd, hv.one⟩

theorem cmp {v : 𝒪 → ℝ} (hv : IsNormalisedAddValuation v L.l) {Y Y' Z Z' : AbelianSchemeWithAction O T g} (ρ : Hom Y.X Z.X) (ρ' : Hom Y'.X Z'.X)
    (ψ : Hom Y.X Y'.X) (hmap : ∀ z : Y.X.P 𝒪, L.KernelAtPlace w ρ 𝒪 z → L.KernelAtPlace w ρ' 𝒪 (Hom.app ψ _ z))
    (hinj : ∀ z : Y.X.P 𝒪, L.KernelAtPlace w ρ 𝒪 z → Hom.app ψ _ z = 0 → z = 0)
    (τ : {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} → 𝒪) (hc : Nat.card {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} = L.l - 1)
    (hτ : ∀ z, τ z ≠ 0 ∧ ∀ a : 𝒪, Cong a z.1 ↔ a ∣ τ z)
    (τ' : {z : Y'.X.P 𝒪 // L.KernelAtPlace w ρ' 𝒪 z ∧ z ≠ 0} → 𝒪)
    (hc' : Nat.card {z : Y'.X.P 𝒪 // L.KernelAtPlace w ρ' 𝒪 z ∧ z ≠ 0} = L.l - 1)
    (hτ' : ∀ z, τ' z ≠ 0 ∧ ∀ a : 𝒪, Cong a z.1 ↔ a ∣ τ' z) :
    v (∏ᶠ z, τ z) ≤ v (∏ᶠ z, τ' z) ∧ (v (∏ᶠ z, τ z) = v (∏ᶠ z, τ' z) →
      ∀ (z : Y.X.P 𝒪) (a : 𝒪), L.KernelAtPlace w ρ 𝒪 z → Cong a (Hom.app ψ _ z) → Cong a z) := by
  classical
  have hl := L.prime.two_le
  have : Finite {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} := Nat.finite_of_card_ne_zero (by rw [hc]; omega)
  have : Finite {z : Y'.X.P 𝒪 // L.KernelAtPlace w ρ' 𝒪 z ∧ z ≠ 0} := Nat.finite_of_card_ne_zero (by rw [hc']; omega)
  let _ : Fintype {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} := Fintype.ofFinite _
  let _ : Fintype {z : Y'.X.P 𝒪 // L.KernelAtPlace w ρ' 𝒪 z ∧ z ≠ 0} := Fintype.ofFinite _
  let φ : {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} → {z : Y'.X.P 𝒪 // L.KernelAtPlace w ρ' 𝒪 z ∧ z ≠ 0} :=
    fun z => ⟨Hom.app ψ _ z.1, hmap z.1 z.2.1, fun h => z.2.2 (hinj _ z.2.1 h)⟩
  have hφ : Function.Injective φ := by
    intro z₁ z₂ h
    have h1 : Hom.app ψ _ (z₁.1 - z₂.1) = 0 := by
      have := congrArg Subtype.val h
      rw [map_sub]; exact sub_eq_zero.2 this
    have hk : L.KernelAtPlace w ρ 𝒪 (z₁.1 - z₂.1) := ⟨by rw [map_sub, z₁.2.1.1, z₂.2.1.1, sub_zero], by
      have := primary_add L z₁.2.1.2 (primary_neg L z₂.2.1.2); rwa [← sub_eq_add_neg] at this⟩
    exact Subtype.ext (sub_eq_zero.1 (hinj _ hk h1))
  have hcard : Fintype.card {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} =
      Fintype.card {z : Y'.X.P 𝒪 // L.KernelAtPlace w ρ' 𝒪 z ∧ z ≠ 0} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc, hc']
  have hd : ∀ s, τ s ∣ τ' (φ s) := fun s =>
    ((hτ' (φ s)).2 (τ s)).1 (cong_app ψ (((hτ s).2 (τ s)).2 dvd_rfl))
  obtain ⟨h1, h2⟩ := UnitaryVanishing.DeterminantValuationKernel.prod_cmp (vax hv) τ τ' φ hφ hcard (fun s => (hτ s).1) (fun s => (hτ' s).1) hd
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine ⟨h1, fun heq z a hz hcg => ?_⟩
  by_cases hz0 : z = 0
  · rw [hz0]; exact cong_zero a
  let s : {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} := ⟨z, hz, hz0⟩
  have e1 := h2 heq s
  have ha' : a ∣ τ' (φ s) := ((hτ' (φ s)).2 a).1 hcg
  have ha0 : a ≠ 0 := by
    rintro rfl; exact (hτ' (φ s)).1 (zero_dvd_iff.1 ha')
  have h3 := (hv.dvd a _ ha0 (hτ' (φ s)).1).1 ha'
  exact ((hτ s).2 a).2 ((hv.dvd a _ ha0 (hτ s).1).2 (by rw [e1]; exact h3))


section
variable [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]

theorem mat_rel (hF : FrCalc) (E : PlaceEmbeddings L T) (w : W) {X Y Z : AbelianSchemeWithAction O T g} (FX : Frm E X) (FY : Frm E Y)
    (FZ : Frm E Z) {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) (ρ : Hom Y.X Z.X) (f₂ : Hom X.X Z.X) (b : O)
    (hr : Hom.comp f₂ (End.h (X.i b)) = Hom.comp ρ f) :
    FX.mat FZ w f₂ * (E.χ w b • (1 : Matrix (Fin Rank.r) (Fin Rank.r) T)) = FY.mat FZ w ρ * FX.mat FY w f := by
  have H := hF O W L g T E w
  have h1 := (((H.1 X Y FX FY f).2.2 hf).2.1 Z FZ ρ)
  have h2 := (((H.1 X X FX FX (End.h (X.i b))).2.2 (fun a => IwahoriModel.OrderActionQuasiInverse.act_comm X.i b a)).2.1 Z FZ f₂)
  have h3 := (H.2.1 X FX).2 b
  rw [← h3, ← h2, hr, h1]

theorem det_rel (hF : FrCalc) (E : PlaceEmbeddings L T) (w : W) {X Y Z : AbelianSchemeWithAction O T g} (FX : Frm E X) (FY : Frm E Y)
    (FZ : Frm E Z) {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) (ρ : Hom Y.X Z.X) (f₂ : Hom X.X Z.X) (b : O)
    (hr : Hom.comp f₂ (End.h (X.i b)) = Hom.comp ρ f) :
    (FX.mat FZ w f₂).det * E.χ w b ^ Rank.r = (FY.mat FZ w ρ).det * (FX.mat FY w f).det := by
  have := congrArg Matrix.det (mat_rel hF E w FX FY FZ hf ρ f₂ b hr)
  rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
end

end UnitaryVanishing.ValuationDeterminantRelation
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.ValuationLowHighComparison
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.UnitaryVanishing.PrimaryPartPoints _root_.UnitaryVanishing.IsogenyChainSteps _root_.UnitaryVanishing.ValuationDeterminantRelation

theorem valuation_eq_add_of_mul_unit_pow {R : Type} [CommRing R] [IsDomain R] {v : R → ℝ} {l : ℕ} (hv : UnitaryVanishing.DeterminantValuationKernel.VAx v l) {x y z u : R} {n : ℕ}
    (hu : IsUnit u) (hx : x ≠ 0) (hz : z ≠ 0) (h : x * u ^ n = y * z) : v x = v y + v z := by
  have hy : y ≠ 0 := by
    rintro rfl; rw [zero_mul] at h; exact mul_ne_zero hx (pow_ne_zero _ hu.ne_zero) h
  have := congrArg v h
  rw [hv.mul _ _ hx (pow_ne_zero _ hu.ne_zero), hv.mul _ _ hy hz, UnitaryVanishing.DeterminantValuationKernel.v_unit hv (hu.pow n), add_zero] at this
  exact this

variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) {T : Type}
  [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω]
  [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  {w : W} {t : ℕ} {X X' : AbelianSchemeWithAction O T g} {c : Cl.Pic X.X.A} {c' : Cl.Pic X'.X.A}

theorem low_cmp (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hD : StepDetEqProdValuations) (E : PlaceEmbeddings L T)
    (hl : (L.l : T) ∈ maximalIdeal T) {v : 𝒪 → ℝ} (hv : IsNormalisedAddValuation v L.l)
    (C : IsogenyChainAtPlace L w t X c jA) (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X) (j : ℕ) (hU : IsUCorrespondencePoint C C' γ j Ω) {a : ℕ}
    (ha : a < j) (FX : Frm E X) (FX' : Frm E X') (Fa : Frm E (C.y a).Y) (Fb : Frm E (C.y (a + 1)).Y)
    (Fa' : Frm E (C'.y a).Y) (Fb' : Frm E (C'.y (a + 1)).Y)
    (h0 : algebraMap T 𝒪 (FX.mat Fa w (C.y a).f).det ≠ 0) (h1 : algebraMap T 𝒪 (FX.mat Fb w (C.y (a + 1)).f).det ≠ 0)
    (h0' : algebraMap T 𝒪 (FX'.mat Fa' w (C'.y a).f).det ≠ 0)
    (h1' : algebraMap T 𝒪 (FX'.mat Fb' w (C'.y (a + 1)).f).det ≠ 0) :
    v (algebraMap T 𝒪 (FX.mat Fb w (C.y (a + 1)).f).det) - v (algebraMap T 𝒪 (FX.mat Fa w (C.y a).f).det) ≤
      v (algebraMap T 𝒪 (FX'.mat Fb' w (C'.y (a + 1)).f).det) - v (algebraMap T 𝒪 (FX'.mat Fa' w (C'.y a).f).det) := by
  have hj := hU.le
  have ha2 : a < 2 * Rank.r := by omega
  have qa := chain_map_isQ C ha2.le
  have qa' := chain_map_isQ C' ha2.le
  obtain ⟨b₁, ρ, hb₁, hρ⟩ := C.dv a (mem_allVertices_of_le ha2.le) (a + 1) (mem_allVertices_of_le ha2) (Nat.le_succ a)
  obtain ⟨b₁', ρ', hb₁', hρ'⟩ := C'.dv a (mem_allVertices_of_le ha2.le) (a + 1) (mem_allVertices_of_le ha2) (Nat.le_succ a)
  obtain ⟨hqρ, hdρ⟩ := step_q K C ha2 hb₁ ρ hρ
  obtain ⟨hqρ', hdρ'⟩ := step_q K C' ha2 hb₁' ρ' hρ'
  obtain ⟨⟨τ, hcτ, hτ, hA⟩, -⟩ := hD _ _ L g Ω 𝒪 T E w hl _ _ Fa Fb ρ hqρ hdρ
  obtain ⟨⟨τ', hcτ', hτ', hA'⟩, -⟩ := hD _ _ L g Ω 𝒪 T E w hl _ _ Fa' Fb' ρ' hqρ' hdρ'
  obtain ⟨b₂, ψ, hb₂, hψ⟩ := (hG _ _ L g Ω T w X _ _ qa).2 _ (Hom.comp (C'.y a).f γ) (lin_comp hU.quasiIsogeny.1 qa'.1)
    (fun x hx => by
      rw [Hom.comp_app]
      exact (hU.low a ha.le x hx.2).2 ⟨x, 0, hx.2, primary_zero L w, (add_zero x).symm, hx.1, map_zero _⟩)
  obtain ⟨-, hmap, hinj⟩ := step_low 𝒪 hG hS C C' γ j hU ha hb₁ hb₁' hb₂ ρ hρ ρ' hρ' ψ hψ hqρ hcτ
  obtain ⟨hle, -⟩ := cmp hv ρ ρ' ψ hmap hinj τ hcτ hτ τ' hcτ' hτ'
  have e1 := congrArg (algebraMap T 𝒪) (det_rel hF E w FX Fa Fb qa.1 ρ _ b₁ hρ)
  have e2 := congrArg (algebraMap T 𝒪) (det_rel hF E w FX' Fa' Fb' qa'.1 ρ' _ b₁' hρ')
  rw [map_mul, map_mul, map_pow] at e1 e2
  have u1 := (E.un w b₁ hb₁).map (algebraMap T 𝒪)
  have u2 := (E.un w b₁' hb₁').map (algebraMap T 𝒪)
  have r1 := valuation_eq_add_of_mul_unit_pow (vax hv) u1 h1 h0 e1
  have r2 := valuation_eq_add_of_mul_unit_pow (vax hv) u2 h1' h0' e2
  have hn : algebraMap T 𝒪 (Fa.mat Fb w ρ).det ≠ 0 := by
    intro hz; rw [hz, zero_mul] at e1; exact mul_ne_zero h1 (pow_ne_zero _ u1.ne_zero) e1
  have hn' : algebraMap T 𝒪 (Fa'.mat Fb' w ρ').det ≠ 0 := by
    intro hz; rw [hz, zero_mul] at e2; exact mul_ne_zero h1' (pow_ne_zero _ u2.ne_zero) e2
  rw [UnitaryVanishing.DeterminantValuationKernel.v_assoc (vax hv) hA hn] at r1
  rw [UnitaryVanishing.DeterminantValuationKernel.v_assoc (vax hv) hA' hn'] at r2
  linarith


theorem high_cmp (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hD : StepDetEqProdValuations) (E : PlaceEmbeddings L T)
    (hl : (L.l : T) ∈ maximalIdeal T) {v : 𝒪 → ℝ} (hv : IsNormalisedAddValuation v L.l)
    (C : IsogenyChainAtPlace L w t X c jA) (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X) (j : ℕ) (hU : IsUCorrespondencePoint C C' γ j Ω) {a : ℕ}
    (ha : j ≤ a) (ha2 : a < 2 * Rank.r) (FX : Frm E X) (FX' : Frm E X') (Fa : Frm E (C.y a).Y)
    (Fb : Frm E (C.y (a + 1)).Y) (Fa' : Frm E (C'.y a).Y) (Fb' : Frm E (C'.y (a + 1)).Y)
    (h0 : algebraMap T 𝒪 (FX.mat Fa w (C.y a).f).det ≠ 0) (h1 : algebraMap T 𝒪 (FX.mat Fb w (C.y (a + 1)).f).det ≠ 0)
    (h0' : algebraMap T 𝒪 (FX'.mat Fa' w (C'.y a).f).det ≠ 0)
    (h1' : algebraMap T 𝒪 (FX'.mat Fb' w (C'.y (a + 1)).f).det ≠ 0) :
    v (algebraMap T 𝒪 (FX'.mat Fb' w (C'.y (a + 1)).f).det) - v (algebraMap T 𝒪 (FX'.mat Fa' w (C'.y a).f).det) ≤
      v (algebraMap T 𝒪 (FX.mat Fb w (C.y (a + 1)).f).det) - v (algebraMap T 𝒪 (FX.mat Fa w (C.y a).f).det) := by
  have qa := chain_map_isQ C ha2.le
  have qa' := chain_map_isQ C' ha2.le
  obtain ⟨b₁, ρ, hb₁, hρ⟩ := C.dv a (mem_allVertices_of_le ha2.le) (a + 1) (mem_allVertices_of_le ha2) (Nat.le_succ a)
  obtain ⟨b₁', ρ', hb₁', hρ'⟩ := C'.dv a (mem_allVertices_of_le ha2.le) (a + 1) (mem_allVertices_of_le ha2) (Nat.le_succ a)
  obtain ⟨hqρ, hdρ⟩ := step_q K C ha2 hb₁ ρ hρ
  obtain ⟨hqρ', hdρ'⟩ := step_q K C' ha2 hb₁' ρ' hρ'
  obtain ⟨⟨τ, hcτ, hτ, hA⟩, -⟩ := hD _ _ L g Ω 𝒪 T E w hl _ _ Fa Fb ρ hqρ hdρ
  obtain ⟨⟨τ', hcτ', hτ', hA'⟩, -⟩ := hD _ _ L g Ω 𝒪 T E w hl _ _ Fa' Fb' ρ' hqρ' hdρ'
  obtain ⟨b₂, ψ, hb₂, hψ⟩ := (hG _ _ L g Ω T w X _ _ (q_comp hU.quasiIsogeny qa')).2 _ (Hom.comp (C.y a).f (L.mul X 1))
    (lin_comp (IwahoriModel.IsogenyAtPlaceCancellation.mul_lin L X 1) qa.1)
    (fun x hx => by
      have h2 := hx.1
      rw [Hom.comp_app] at h2
      rw [Hom.comp_app, Hom.app_nsmul_id, pow_one]
      exact ((hU.high a ha ha2.le x hx.2).1 h2).2)
  obtain ⟨-, hmap, hinj⟩ := step_high 𝒪 K hG hS C C' γ j hU ha ha2 hb₁ hb₁' hb₂ ρ hρ ρ' hρ' ψ hψ hqρ' hcτ'
  obtain ⟨hle, -⟩ := cmp hv ρ' ρ ψ hmap hinj τ' hcτ' hτ' τ hcτ hτ
  have e1 := congrArg (algebraMap T 𝒪) (det_rel hF E w FX Fa Fb qa.1 ρ _ b₁ hρ)
  have e2 := congrArg (algebraMap T 𝒪) (det_rel hF E w FX' Fa' Fb' qa'.1 ρ' _ b₁' hρ')
  rw [map_mul, map_mul, map_pow] at e1 e2
  have u1 := (E.un w b₁ hb₁).map (algebraMap T 𝒪)
  have u2 := (E.un w b₁' hb₁').map (algebraMap T 𝒪)
  have r1 := valuation_eq_add_of_mul_unit_pow (vax hv) u1 h1 h0 e1
  have r2 := valuation_eq_add_of_mul_unit_pow (vax hv) u2 h1' h0' e2
  have hn : algebraMap T 𝒪 (Fa.mat Fb w ρ).det ≠ 0 := by
    intro hz; rw [hz, zero_mul] at e1; exact mul_ne_zero h1 (pow_ne_zero _ u1.ne_zero) e1
  have hn' : algebraMap T 𝒪 (Fa'.mat Fb' w ρ').det ≠ 0 := by
    intro hz; rw [hz, zero_mul] at e2; exact mul_ne_zero h1' (pow_ne_zero _ u2.ne_zero) e2
  rw [UnitaryVanishing.DeterminantValuationKernel.v_assoc (vax hv) hA hn] at r1
  rw [UnitaryVanishing.DeterminantValuationKernel.v_assoc (vax hv) hA' hn'] at r2
  linarith

end UnitaryVanishing.ValuationLowHighComparison
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.DegreeDifferenceMonotone
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel _root_.UnitaryVanishing.IsogenyChainSteps _root_.UnitaryVanishing.ValuationDeterminantRelation _root_.UnitaryVanishing.ValuationLowHighComparison

theorem diffs (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hD : StepDetEqProdValuations) (hC : FullChainDegrees) : ∀ (O : Type) [CommRing O]
  [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (v : 𝒪 → ℝ) (t : ℕ) (X X' : AbelianSchemeWithAction O T g) (c : Cl.Pic X.X.A) (c' : Cl.Pic X'.X.A) (C : IsogenyChainAtPlace L w t X c jA)
    (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X) (j : ℕ) (δ δ' : ℕ → T), IsNormalisedAddValuation v L.l → ¬ L.l ∣ t → IsUCorrespondencePoint C C' γ j Ω →
  C.Det E w δ → C'.Det E w δ' →
  (∀ a < j, v (algebraMap T 𝒪 (δ (a + 1))) - v (algebraMap T 𝒪 (δ a)) ≤
      v (algebraMap T 𝒪 (δ' (a + 1))) - v (algebraMap T 𝒪 (δ' a))) ∧
  (∀ a, j ≤ a → a < 2 * Rank.r → v (algebraMap T 𝒪 (δ' (a + 1))) - v (algebraMap T 𝒪 (δ' a)) ≤
      v (algebraMap T 𝒪 (δ (a + 1))) - v (algebraMap T 𝒪 (δ a))) := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl v t X X' c c' C C' γ j δ δ' hv ht hU hδ hδ'
  classical
  have hδ0 := hδ; have hδ0' := hδ'
  choose FX G hFG using hδ
  choose FX' G' hFG' using hδ'
  have m0 : 0 ∈ (jA : Finset ℕ) := mem_allVertices_of_le (Nat.zero_le _)
  have hinj : Function.Injective (algebraMap T 𝒪) := by
    have h := FaithfulSMul.algebraMap_injective T Ω
    rw [IsScalarTower.algebraMap_eq T 𝒪 Ω, RingHom.coe_comp] at h
    exact h.of_comp
  obtain ⟨hne, -⟩ := hC _ _ L g Ω 𝒪 T E w hl v t X c C δ hv ht (fun a h => ⟨G a h⟩) hδ0
  obtain ⟨hne', -⟩ := hC _ _ L g Ω 𝒪 T E w hl v t X' c' C' δ' hv ht (fun a h => ⟨G' a h⟩) hδ0'
  have hV : ∀ a (h : a ∈ jA), v (algebraMap T 𝒪 (δ a)) =
      v (algebraMap T 𝒪 ((FX 0 m0).mat (G a h) w (C.y a).f).det) ∧
      algebraMap T 𝒪 ((FX 0 m0).mat (G a h) w (C.y a).f).det ≠ 0 := by
    intro a h
    have hA := (((hF _ _ L g T E w).1 X _ (FX 0 m0) (G a h) (C.y a).f).2.2
      (chain_map_isQ C (by have := Finset.mem_range.1 h; omega)).1).2.2 (δ a) _ ⟨FX a h, G a h, hFG a h⟩ ⟨FX 0 m0, G a h, rfl⟩
    have h1 : algebraMap T 𝒪 (δ a) ≠ 0 := fun h0 => hne a h (hinj (by rw [h0, map_zero]))
    refine ⟨UnitaryVanishing.DeterminantValuationKernel.v_assoc (vax hv) (hA.map (algebraMap T 𝒪)) h1, fun h0 => h1 ?_⟩
    exact (hA.map (algebraMap T 𝒪)).eq_zero_iff.2 h0
  have hV' : ∀ a (h : a ∈ jA), v (algebraMap T 𝒪 (δ' a)) =
      v (algebraMap T 𝒪 ((FX' 0 m0).mat (G' a h) w (C'.y a).f).det) ∧
      algebraMap T 𝒪 ((FX' 0 m0).mat (G' a h) w (C'.y a).f).det ≠ 0 := by
    intro a h
    have hA := (((hF _ _ L g T E w).1 X' _ (FX' 0 m0) (G' a h) (C'.y a).f).2.2
      (chain_map_isQ C' (by have := Finset.mem_range.1 h; omega)).1).2.2 (δ' a) _ ⟨FX' a h, G' a h, hFG' a h⟩
      ⟨FX' 0 m0, G' a h, rfl⟩
    have h1 : algebraMap T 𝒪 (δ' a) ≠ 0 := fun h0 => hne' a h (hinj (by rw [h0, map_zero]))
    refine ⟨UnitaryVanishing.DeterminantValuationKernel.v_assoc (vax hv) (hA.map (algebraMap T 𝒪)) h1, fun h0 => h1 ?_⟩
    exact (hA.map (algebraMap T 𝒪)).eq_zero_iff.2 h0
  have hj := hU.le
  refine ⟨fun a ha => ?_, fun a ha ha2 => ?_⟩
  · have ma : a ∈ jA := mem_allVertices_of_le (by omega)
    have mb : a + 1 ∈ jA := mem_allVertices_of_le (by omega)
    rw [(hV a ma).1, (hV (a + 1) mb).1, (hV' a ma).1, (hV' (a + 1) mb).1]
    exact low_cmp 𝒪 K hF hG hS hD E hl hv C C' γ j hU ha (FX 0 m0) (FX' 0 m0) (G a ma) (G (a + 1) mb) (G' a ma)
      (G' (a + 1) mb) (hV a ma).2 (hV (a + 1) mb).2 (hV' a ma).2 (hV' (a + 1) mb).2
  · have ma : a ∈ jA := mem_allVertices_of_le (by omega)
    have mb : a + 1 ∈ jA := mem_allVertices_of_le (by omega)
    rw [(hV a ma).1, (hV (a + 1) mb).1, (hV' a ma).1, (hV' (a + 1) mb).1]
    exact high_cmp 𝒪 K hF hG hS hD E hl hv C C' γ j hU ha ha2 (FX 0 m0) (FX' 0 m0) (G a ma) (G (a + 1) mb)
      (G' a ma) (G' (a + 1) mb) (hV a ma).2 (hV (a + 1) mb).2 (hV' a ma).2 (hV' (a + 1) mb).2


theorem mono_le (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hD : StepDetEqProdValuations) (hC : FullChainDegrees) : ∀ (O : Type) [CommRing O]
  [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (v : 𝒪 → ℝ) (t : ℕ) (X X' : AbelianSchemeWithAction O T g) (c : Cl.Pic X.X.A) (c' : Cl.Pic X'.X.A) (C : IsogenyChainAtPlace L w t X c jA)
    (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X) (j : ℕ) (δ δ' : ℕ → T), IsNormalisedAddValuation v L.l → ¬ L.l ∣ t → IsUCorrespondencePoint C C' γ j Ω →
  C.Det E w δ → C'.Det E w δ' → ∀ a ≤ 2 * Rank.r, v (algebraMap T 𝒪 (δ a)) ≤ v (algebraMap T 𝒪 (δ' a)) := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl v t X X' c c' C C' γ j δ δ' hv ht hU hδ hδ'
  obtain ⟨hlo, hhi⟩ := diffs K hF hG hS hD hC O W L g Ω 𝒪 T E w hl v t X X' c c' C C' γ j δ δ' hv ht hU hδ hδ'
  obtain ⟨-, h0, hr, -⟩ := hC _ _ L g Ω 𝒪 T E w hl v t X c C δ hv ht
    (fun a h => ⟨(hδ a h).choose_spec.choose⟩) hδ
  obtain ⟨-, h0', hr', -⟩ := hC _ _ L g Ω 𝒪 T E w hl v t X' c' C' δ' hv ht
    (fun a h => ⟨(hδ' a h).choose_spec.choose⟩) hδ'
  have hj := hU.le
  have low : ∀ a, a ≤ j → v (algebraMap T 𝒪 (δ a)) ≤ v (algebraMap T 𝒪 (δ' a)) := by
    intro a
    induction a with
    | zero => intro; rw [h0, h0']
    | succ a ih => intro ha; have := hlo a (by omega); have := ih (by omega); linarith
  have high : ∀ k a, a + k = 2 * Rank.r → j ≤ a → v (algebraMap T 𝒪 (δ a)) ≤ v (algebraMap T 𝒪 (δ' a)) := by
    intro k
    induction k with
    | zero => intro a ha _; rw [add_zero] at ha; subst ha; rw [hr, hr']
    | succ k ih =>
      intro a ha hja
      have := ih (a + 1) (by omega) (by omega)
      have := hhi a hja (by omega)
      linarith
  intro a ha
  by_cases haj : a ≤ j
  · exact low a haj
  · exact high (2 * Rank.r - a) a (by omega) (by omega)

end UnitaryVanishing.DegreeDifferenceMonotone
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing.LowStepKernelIntersection
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.UnitaryVanishing.PrimaryPartPoints _root_.UnitaryVanishing.IsogenyChainSteps _root_.UnitaryVanishing.ValuationDeterminantRelation
  _root_.UnitaryVanishing.ValuationLowHighComparison

variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) {T : Type}
  [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω]
  [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  {w : W} {t : ℕ} {X X' : AbelianSchemeWithAction O T g} {c : Cl.Pic X.X.A} {c' : Cl.Pic X'.X.A}

theorem mat_key (hF : FrCalc) (E : PlaceEmbeddings L T) {A : Type} [CommRing A] (φ : T →+* A) {Y Z : AbelianSchemeWithAction O T g}
    (FX : Frm E X) (FY : Frm E Y) (FZ : Frm E Z) {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) (ρ : Hom Y.X Z.X)
    (f₂ : Hom X.X Z.X) (b : O) (hr : Hom.comp f₂ (End.h (X.i b)) = Hom.comp ρ f) :
    (FY.mat FZ w ρ).map φ * (FX.mat FY w f).map φ = φ (E.χ w b) • (FX.mat FZ w f₂).map φ := by
  rw [← Matrix.map_mul, ← mat_rel hF E w FX FY FZ hf ρ f₂ b hr, Matrix.mul_smul, Matrix.mul_one]
  ext i k; simp [Matrix.map_apply, map_mul]


theorem low_eq (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hD : StepDetEqProdValuations) (hI : StepMapTangentInjective) (E : PlaceEmbeddings L T)
    (hl : (L.l : T) ∈ maximalIdeal T) {v : 𝒪 → ℝ} (hv : IsNormalisedAddValuation v L.l)
    (C : IsogenyChainAtPlace L w t X c jA) (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X) (j : ℕ) (hU : IsUCorrespondencePoint C C' γ j Ω) {a : ℕ}
    (ha : a < j) (FX : Frm E X) (FX' : Frm E X') (Fa : Frm E (C.y a).Y) (Fb : Frm E (C.y (a + 1)).Y)
    (Fa' : Frm E (C'.y a).Y) (Fb' : Frm E (C'.y (a + 1)).Y)
    (h0 : algebraMap T 𝒪 (FX.mat Fa w (C.y a).f).det ≠ 0) (h1 : algebraMap T 𝒪 (FX.mat Fb w (C.y (a + 1)).f).det ≠ 0)
    (h0' : algebraMap T 𝒪 (FX'.mat Fa' w (C'.y a).f).det ≠ 0)
    (h1' : algebraMap T 𝒪 (FX'.mat Fb' w (C'.y (a + 1)).f).det ≠ 0)
    (heq : v (algebraMap T 𝒪 (FX.mat Fb w (C.y (a + 1)).f).det) - v (algebraMap T 𝒪 (FX.mat Fa w (C.y a).f).det) =
      v (algebraMap T 𝒪 (FX'.mat Fb' w (C'.y (a + 1)).f).det) - v (algebraMap T 𝒪 (FX'.mat Fa' w (C'.y a).f).det))
    (x : Fin Rank.r → ResidueField 𝒪)
    (hx : (FX.mat Fb w (C.y (a + 1)).f).map (algebraMap T (ResidueField 𝒪)) *ᵥ x = 0)
    (hγ : (FX.mat FX' w γ).map (algebraMap T (ResidueField 𝒪)) *ᵥ x = 0) :
    (FX.mat Fa w (C.y a).f).map (algebraMap T (ResidueField 𝒪)) *ᵥ x = 0 := by
  have hj := hU.le
  have ha2 : a < 2 * Rank.r := by omega
  have qa := chain_map_isQ C ha2.le
  have qa' := chain_map_isQ C' ha2.le
  obtain ⟨b₁, ρ, hb₁, hρ⟩ := C.dv a (mem_allVertices_of_le ha2.le) (a + 1) (mem_allVertices_of_le ha2) (Nat.le_succ a)
  obtain ⟨b₁', ρ', hb₁', hρ'⟩ := C'.dv a (mem_allVertices_of_le ha2.le) (a + 1) (mem_allVertices_of_le ha2) (Nat.le_succ a)
  obtain ⟨hqρ, hdρ⟩ := step_q K C ha2 hb₁ ρ hρ
  obtain ⟨hqρ', hdρ'⟩ := step_q K C' ha2 hb₁' ρ' hρ'
  obtain ⟨⟨τ, hcτ, hτ, hA⟩, -⟩ := hD _ _ L g Ω 𝒪 T E w hl _ _ Fa Fb ρ hqρ hdρ
  obtain ⟨⟨τ', hcτ', hτ', hA'⟩, -⟩ := hD _ _ L g Ω 𝒪 T E w hl _ _ Fa' Fb' ρ' hqρ' hdρ'
  obtain ⟨b₂, ψ, hb₂, hψ⟩ := (hG _ _ L g Ω T w X _ _ qa).2 _ (Hom.comp (C'.y a).f γ) (lin_comp hU.quasiIsogeny.1 qa'.1)
    (fun x hx => by
      rw [Hom.comp_app]
      exact (hU.low a ha.le x hx.2).2 ⟨x, 0, hx.2, primary_zero L w, (add_zero x).symm, hx.1, map_zero _⟩)
  obtain ⟨lψ, hmap, hinj⟩ := step_low 𝒪 hG hS C C' γ j hU ha hb₁ hb₁' hb₂ ρ hρ ρ' hρ' ψ hψ hqρ hcτ
  obtain ⟨-, heqc⟩ := cmp hv ρ ρ' ψ hmap hinj τ hcτ hτ τ' hcτ' hτ'
  have e1 := congrArg (algebraMap T 𝒪) (det_rel hF E w FX Fa Fb qa.1 ρ _ b₁ hρ)
  have e2 := congrArg (algebraMap T 𝒪) (det_rel hF E w FX' Fa' Fb' qa'.1 ρ' _ b₁' hρ')
  rw [map_mul, map_mul, map_pow] at e1 e2
  have u1 := (E.un w b₁ hb₁).map (algebraMap T 𝒪)
  have u2 := (E.un w b₁' hb₁').map (algebraMap T 𝒪)
  have r1 := valuation_eq_add_of_mul_unit_pow (vax hv) u1 h1 h0 e1
  have r2 := valuation_eq_add_of_mul_unit_pow (vax hv) u2 h1' h0' e2
  have hn : algebraMap T 𝒪 (Fa.mat Fb w ρ).det ≠ 0 := by
    intro hz; rw [hz, zero_mul] at e1; exact mul_ne_zero h1 (pow_ne_zero _ u1.ne_zero) e1
  have hn' : algebraMap T 𝒪 (Fa'.mat Fb' w ρ').det ≠ 0 := by
    intro hz; rw [hz, zero_mul] at e2; exact mul_ne_zero h1' (pow_ne_zero _ u2.ne_zero) e2
  rw [UnitaryVanishing.DeterminantValuationKernel.v_assoc (vax hv) hA hn] at r1
  rw [UnitaryVanishing.DeterminantValuationKernel.v_assoc (vax hv) hA' hn'] at r2
  have hcong := heqc (by linarith)
  have hsi := hI _ _ L g Ω 𝒪 T E w hl _ _ _ Fa Fb Fa' ρ ψ hqρ hdρ lψ hcong
  apply hsi
  · rw [Matrix.mulVec_mulVec, mat_key hF E _ FX Fa Fb qa.1 ρ _ b₁ hρ, Matrix.smul_mulVec, hx, smul_zero]
  · rw [Matrix.mulVec_mulVec, mat_key hF E _ FX Fa Fa' qa.1 ψ _ b₂ hψ, Matrix.smul_mulVec,
      ((((hF _ _ L g T E w).1 X X' FX FX' γ).2.2 hU.quasiIsogeny.1).2.1 _ Fa' (C'.y a).f), Matrix.map_mul,
      ← Matrix.mulVec_mulVec, hγ, Matrix.mulVec_zero, smul_zero]

end UnitaryVanishing.LowStepKernelIntersection
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing.KernelIntersectionStrictBound
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel _root_.UnitaryVanishing.IsogenyChainSteps _root_.UnitaryVanishing.ValuationDeterminantRelation _root_.UnitaryVanishing.ValuationLowHighComparison _root_.UnitaryVanishing.LowStepKernelIntersection

theorem ker_inter (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hD : StepDetEqProdValuations) (hI : StepMapTangentInjective) (hC : FullChainDegrees) : ∀ (O : Type) [CommRing O]
  [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (v : 𝒪 → ℝ) (t : ℕ) (X X' : AbelianSchemeWithAction O T g) (c : Cl.Pic X.X.A) (c' : Cl.Pic X'.X.A) (C : IsogenyChainAtPlace L w t X c jA)
    (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X) (j : ℕ) (δ δ' : ℕ → T) (_ : IsNormalisedAddValuation v L.l) (_ : ¬ L.l ∣ t) (hU : IsUCorrespondencePoint C C' γ j Ω)
  (F0 : Frm E X) (F0' : Frm E X') (G : ∀ a, a ∈ jA → Frm E (C.y a).Y) (G' : ∀ a, a ∈ jA → Frm E (C'.y a).Y),
  (∀ a (h : a ∈ jA), algebraMap T 𝒪 (F0.mat (G a h) w (C.y a).f).det ≠ 0) →
  (∀ a (h : a ∈ jA), algebraMap T 𝒪 (F0'.mat (G' a h) w (C'.y a).f).det ≠ 0) →
  v (algebraMap T 𝒪 (F0.mat (G 0 (mem_allVertices_of_le (Nat.zero_le _))) w (C.y 0).f).det) = 0 →
  (∀ a (ha : a < j), v (algebraMap T 𝒪 (F0.mat (G (a + 1) (mem_allVertices_of_le (by have := hU.le; omega))) w (C.y (a + 1)).f).det) -
      v (algebraMap T 𝒪 (F0.mat (G a (mem_allVertices_of_le (by have := hU.le; omega))) w (C.y a).f).det) =
    v (algebraMap T 𝒪 (F0'.mat (G' (a + 1) (mem_allVertices_of_le (by have := hU.le; omega))) w (C'.y (a + 1)).f).det) -
      v (algebraMap T 𝒪 (F0'.mat (G' a (mem_allVertices_of_le (by have := hU.le; omega))) w (C'.y a).f).det)) →
  ∀ x : Fin Rank.r → ResidueField 𝒪,
    (F0.mat (G j (mem_allVertices_of_le hU.le)) w (C.y j).f).map (algebraMap T (ResidueField 𝒪)) *ᵥ x = 0 →
    (F0.mat F0' w γ).map (algebraMap T (ResidueField 𝒪)) *ᵥ x = 0 → x = 0 := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl v t X X' c c' C C' γ j δ δ' hv ht hU F0 F0' G G'
    hn hn' h00 hst x hx hγ
  have hj := hU.le
  have hdesc : ∀ k a (ha : a + k = j), (F0.mat (G a (mem_allVertices_of_le (by omega))) w (C.y a).f).map
      (algebraMap T (ResidueField 𝒪)) *ᵥ x = 0 := by
    intro k
    induction k with
    | zero => intro a ha; rw [add_zero] at ha; subst ha; exact hx
    | succ k ih =>
      intro a ha
      exact low_eq 𝒪 K hF hG hS hD hI E hl hv C C' γ j hU (show a < j by omega) F0 F0' _ _ _ _ (hn _ _) (hn _ _)
        (hn' _ _) (hn' _ _) (hst a (by omega)) x (ih (a + 1) (by omega)) hγ
  have h0 := hdesc j 0 (by omega)
  have hu : IsUnit (algebraMap T 𝒪 (F0.mat (G 0 (mem_allVertices_of_le (Nat.zero_le _))) w (C.y 0).f).det) := by
    refine isUnit_of_dvd_one ((hv.dvd _ 1 (hn _ _) one_ne_zero).2 ?_)
    rw [h00, UnitaryVanishing.DeterminantValuationKernel.v_one (vax hv)]
  have hd : ((F0.mat (G 0 (mem_allVertices_of_le (Nat.zero_le _))) w (C.y 0).f).map (algebraMap T (ResidueField 𝒪))).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, IsScalarTower.algebraMap_apply T 𝒪 (ResidueField 𝒪),
      ResidueField.algebraMap_eq, residue_ne_zero_iff_isUnit]
    exact hu
  exact Matrix.eq_zero_of_mulVec_eq_zero hd h0


theorem bound_T {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T] [Algebra T 𝒪] {v : 𝒪 → ℝ} {l : ℕ}
    (hv : UnitaryVanishing.DeterminantValuationKernel.VAx v l) (hl : (l : 𝒪) ≠ 0) (M N : Matrix (Fin Rank.r) (Fin Rank.r) T) (u : T) (hu : IsUnit u)
    (h : N * M = (u * l) • (1 : Matrix (Fin Rank.r) (Fin Rank.r) T)) :
    v (algebraMap T 𝒪 M.det) ≤
      Module.finrank (ResidueField 𝒪) (LinearMap.ker (M.map (algebraMap T (ResidueField 𝒪))).mulVecLin) := by
  have h2 : N.map (algebraMap T 𝒪) * M.map (algebraMap T 𝒪) =
      (algebraMap T 𝒪 u * l) • (1 : Matrix (Fin Rank.r) (Fin Rank.r) 𝒪) := by
    rw [← Matrix.map_mul, h]; ext i k; simp [Matrix.one_apply]; split_ifs <;> simp
  have := UnitaryVanishing.DeterminantValuationKernel.det_le_ker hv hl (M.map (algebraMap T 𝒪)) (N.map (algebraMap T 𝒪)) _ (hu.map _) h2
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_map] at this
  have he : (⇑(residue 𝒪) ∘ ⇑(algebraMap T 𝒪)) = ⇑(algebraMap T (ResidueField 𝒪)) := by
    funext y
    rw [Function.comp_apply, IsScalarTower.algebraMap_apply T 𝒪 (ResidueField 𝒪), ResidueField.algebraMap_eq]
  rw [he] at this; exact this


section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {T : Type} [CommRing T]

theorem mul_mat (hF : FrCalc) (E : PlaceEmbeddings L T) (w : W) {X : AbelianSchemeWithAction O T g} (FX : Frm E X) :
    FX.mat FX w (L.mul X 1) = (L.l : T) • (1 : Matrix (Fin Rank.r) (Fin Rank.r) T) := by
  have h1 := ((hF _ _ L g T E w).1 X X FX FX (Hom.id X.X)).2.1 (L.l ^ 1)
  have h2 := ((hF _ _ L g T E w).2.1 X FX).1
  rw [h2] at h1
  show FX.mat FX w (L.l ^ 1 • Hom.id X.X) = _
  rw [h1, pow_one, ← Nat.cast_smul_eq_nsmul T]

theorem exists_matrix_mul_eq_smul_of_dvd (hF : FrCalc) (E : PlaceEmbeddings L T) (w : W) {X Y : AbelianSchemeWithAction O T g} (FX : Frm E X) (FY : Frm E Y)
    {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) (hdv : L.DividesAtPlace w f (L.mul X 1)) :
    ∃ (N : Matrix (Fin Rank.r) (Fin Rank.r) T) (u : T), IsUnit u ∧
      N * FX.mat FY w f = (u * L.l) • (1 : Matrix (Fin Rank.r) (Fin Rank.r) T) := by
  obtain ⟨b, σ, hb, hσ⟩ := hdv
  have := mat_rel hF E w FX FY FX hf σ (L.mul X 1) b hσ
  refine ⟨FY.mat FX w σ, E.χ w b, E.un w b hb, ?_⟩
  rw [← this, mul_mat hF E w FX, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm]
end


section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {T : Type}
  [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Algebra T Ω] [FaithfulSMul T Ω]
  {w : W} {t : ℕ} {X X' : AbelianSchemeWithAction O T g} {c : Cl.Pic X.X.A} {c' : Cl.Pic X'.X.A}

theorem comp_dvd_mul_and_mul_dvd_comp (hG : KernelsOnGeometricGenericFibre) (C : IsogenyChainAtPlace L w t X c jA) (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X) (j : ℕ)
    (hU : IsUCorrespondencePoint C C' γ j Ω) :
    L.DividesAtPlace w (Hom.comp (C'.y j).f γ) (L.mul X 1) ∧ L.DividesAtPlace w (L.mul X 1) (Hom.comp (C'.y j).f γ) := by
  have hj := hU.le
  have q' := chain_map_isQ C' hj
  have qfγ : IsLinearQuasiInvertible (Hom.comp (C'.y j).f γ) := IwahoriModel.OrderActionQuasiInverse.q_comp hU.quasiIsogeny q'
  refine ⟨(hG _ _ L g Ω T w X _ _ qfγ).2 _ _ (IwahoriModel.IsogenyAtPlaceCancellation.mul_lin L X 1) fun x ⟨h1, hP⟩ => ?_,
    (hG _ _ L g Ω T w X _ _ (IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (IwahoriModel.IsogenyAtPlaceCancellation.isogenyAt_mul L X c 1 (w := w)))).2 _ _ qfγ.1 fun x ⟨h1, hP⟩ => ?_⟩
  · rw [Hom.comp_app] at h1
    obtain ⟨e1, e2⟩ := (hU.high j le_rfl hj x hP).1 h1
    rw [Hom.app_nsmul_id, pow_one]
    exact hU.dis _ (UnitaryVanishing.PrimaryPartPoints.primary_map_of_linear L (IwahoriModel.IsogenyAtPlaceCancellation.mul_lin L X 1) hP |> fun h => by
      rwa [Hom.app_nsmul_id, pow_one] at h) e1 e2
  · rw [Hom.app_nsmul_id, pow_one] at h1
    rw [Hom.comp_app]
    exact (hU.high j le_rfl hj x hP).2 ⟨by rw [h1]; exact map_zero _, by rw [h1]; exact map_zero _⟩
end


section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T] [Algebra T 𝒪]

theorem val_r {v : 𝒪 → ℝ} (hv : UnitaryVanishing.DeterminantValuationKernel.VAx v L.l) (hl : (L.l : 𝒪) ≠ 0) (A N N' : Matrix (Fin Rank.r) (Fin Rank.r) T)
    (u u' : T) (hu : IsUnit u) (hu' : IsUnit u') (h1 : N * A = (u * L.l) • (1 : Matrix (Fin Rank.r) (Fin Rank.r) T))
    (h2 : A * (u' • (1 : Matrix (Fin Rank.r) (Fin Rank.r) T)) = N' * ((L.l : T) • 1)) :
    v (algebraMap T 𝒪 A.det) = Rank.r := by
  have d1 := congrArg (fun M => algebraMap T 𝒪 (Matrix.det M)) h1
  have d2 := congrArg (fun M => algebraMap T 𝒪 (Matrix.det M)) h2
  simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, map_mul, map_pow,
    map_natCast] at d1 d2
  have hu1 := hu.map (algebraMap T 𝒪)
  have hu2 := hu'.map (algebraMap T 𝒪)
  have hc : algebraMap T 𝒪 u * L.l ≠ 0 := mul_ne_zero hu1.ne_zero hl
  have hA : algebraMap T 𝒪 A.det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at d1; exact pow_ne_zero _ hc d1.symm
  have hN : algebraMap T 𝒪 N.det ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at d1; exact pow_ne_zero _ hc d1.symm
  have hN' : algebraMap T 𝒪 N'.det ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at d2; exact mul_ne_zero hA (pow_ne_zero _ hu2.ne_zero) d2
  have e1 := congrArg v d1
  rw [hv.mul _ _ hN hA, UnitaryVanishing.DeterminantValuationKernel.v_pow hv hc, hv.mul _ _ hu1.ne_zero hl, UnitaryVanishing.DeterminantValuationKernel.v_unit hv hu1, hv.one] at e1
  have e2 := congrArg v d2
  rw [hv.mul _ _ hA (pow_ne_zero _ hu2.ne_zero), UnitaryVanishing.DeterminantValuationKernel.v_unit hv (hu2.pow _), hv.mul _ _ hN' (pow_ne_zero _ hl),
    UnitaryVanishing.DeterminantValuationKernel.v_pow hv hl, hv.one] at e2
  have := UnitaryVanishing.DeterminantValuationKernel.v_nonneg hv hN
  have := UnitaryVanishing.DeterminantValuationKernel.v_nonneg hv hN'
  linarith
end


theorem strict (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hD : StepDetEqProdValuations) (hI : StepMapTangentInjective) (hC : FullChainDegrees) : ∀ (O : Type) [CommRing O]
  [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (v : 𝒪 → ℝ) (t : ℕ) (X X' : AbelianSchemeWithAction O T g) (c : Cl.Pic X.X.A) (c' : Cl.Pic X'.X.A) (C : IsogenyChainAtPlace L w t X c jA)
    (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X) (j : ℕ) (δ δ' : ℕ → T), IsNormalisedAddValuation v L.l → ¬ L.l ∣ t → IsUCorrespondencePoint C C' γ j Ω →
  C.Det E w δ → C'.Det E w δ' →
  (v (algebraMap T 𝒪 (δ' j)) = v (algebraMap T 𝒪 (δ j)) → ∃ m : ℕ, v (algebraMap T 𝒪 (δ j)) = m) := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl v t X X' c c' C C' γ j δ δ' hv ht hU hδ hδ' heq
  classical
  obtain ⟨hlo, -⟩ := UnitaryVanishing.DegreeDifferenceMonotone.diffs K hF hG hS hD hC O W L g Ω 𝒪 T E w hl v t X X' c c' C C' γ j δ δ' hv ht hU hδ hδ'
  have hδ0 := hδ; have hδ0' := hδ'
  choose FX G hFG using hδ
  choose FX' G' hFG' using hδ'
  have m0 : 0 ∈ (jA : Finset ℕ) := mem_allVertices_of_le (Nat.zero_le _)
  have hinj : Function.Injective (algebraMap T 𝒪) := by
    have h := FaithfulSMul.algebraMap_injective T Ω
    rw [IsScalarTower.algebraMap_eq T 𝒪 Ω, RingHom.coe_comp] at h
    exact h.of_comp
  obtain ⟨hne, h0, -⟩ := hC _ _ L g Ω 𝒪 T E w hl v t X c C δ hv ht (fun a h => ⟨G a h⟩) hδ0
  obtain ⟨hne', h0', -⟩ := hC _ _ L g Ω 𝒪 T E w hl v t X' c' C' δ' hv ht (fun a h => ⟨G' a h⟩) hδ0'
  have hV : ∀ a (h : a ∈ jA), v (algebraMap T 𝒪 (δ a)) =
      v (algebraMap T 𝒪 ((FX 0 m0).mat (G a h) w (C.y a).f).det) ∧
      algebraMap T 𝒪 ((FX 0 m0).mat (G a h) w (C.y a).f).det ≠ 0 := by
    intro a h
    have hA := (((hF _ _ L g T E w).1 X _ (FX 0 m0) (G a h) (C.y a).f).2.2
      (chain_map_isQ C (by have := Finset.mem_range.1 h; omega)).1).2.2 (δ a) _ ⟨FX a h, G a h, hFG a h⟩ ⟨FX 0 m0, G a h, rfl⟩
    have h1 : algebraMap T 𝒪 (δ a) ≠ 0 := fun h0 => hne a h (hinj (by rw [h0, map_zero]))
    refine ⟨UnitaryVanishing.DeterminantValuationKernel.v_assoc (vax hv) (hA.map (algebraMap T 𝒪)) h1, fun h0 => h1 ?_⟩
    exact (hA.map (algebraMap T 𝒪)).eq_zero_iff.2 h0
  have hV' : ∀ a (h : a ∈ jA), v (algebraMap T 𝒪 (δ' a)) =
      v (algebraMap T 𝒪 ((FX' 0 m0).mat (G' a h) w (C'.y a).f).det) ∧
      algebraMap T 𝒪 ((FX' 0 m0).mat (G' a h) w (C'.y a).f).det ≠ 0 := by
    intro a h
    have hA := (((hF _ _ L g T E w).1 X' _ (FX' 0 m0) (G' a h) (C'.y a).f).2.2
      (chain_map_isQ C' (by have := Finset.mem_range.1 h; omega)).1).2.2 (δ' a) _ ⟨FX' a h, G' a h, hFG' a h⟩
      ⟨FX' 0 m0, G' a h, rfl⟩
    have h1 : algebraMap T 𝒪 (δ' a) ≠ 0 := fun h0 => hne' a h (hinj (by rw [h0, map_zero]))
    refine ⟨UnitaryVanishing.DeterminantValuationKernel.v_assoc (vax hv) (hA.map (algebraMap T 𝒪)) h1, fun h0 => h1 ?_⟩
    exact (hA.map (algebraMap T 𝒪)).eq_zero_iff.2 h0
  have hj := hU.le
  have Dmono : ∀ a < j, v (algebraMap T 𝒪 (δ' a)) - v (algebraMap T 𝒪 (δ a)) ≤
      v (algebraMap T 𝒪 (δ' (a + 1))) - v (algebraMap T 𝒪 (δ (a + 1))) := fun a ha => by
    have := hlo a ha; linarith
  have Dnn : ∀ a, a ≤ j → 0 ≤ v (algebraMap T 𝒪 (δ' a)) - v (algebraMap T 𝒪 (δ a)) := by
    intro a
    induction a with
    | zero => intro; rw [h0, h0']; simp
    | succ a ih => intro ha; linarith [ih (by omega), Dmono a (by omega)]
  have Dle : ∀ k a, a + k = j → v (algebraMap T 𝒪 (δ' a)) - v (algebraMap T 𝒪 (δ a)) ≤ 0 := by
    intro k
    induction k with
    | zero => intro a ha; rw [add_zero] at ha; subst ha; rw [heq]; simp
    | succ k ih => intro a ha; linarith [Dmono a (by omega), ih (a + 1) (by omega)]
  have hst : ∀ a (ha : a < j), v (algebraMap T 𝒪 ((FX 0 m0).mat (G (a + 1) (mem_allVertices_of_le (by omega))) w (C.y (a + 1)).f).det) -
      v (algebraMap T 𝒪 ((FX 0 m0).mat (G a (mem_allVertices_of_le (by omega))) w (C.y a).f).det) =
    v (algebraMap T 𝒪 ((FX' 0 m0).mat (G' (a + 1) (mem_allVertices_of_le (by omega))) w (C'.y (a + 1)).f).det) -
      v (algebraMap T 𝒪 ((FX' 0 m0).mat (G' a (mem_allVertices_of_le (by omega))) w (C'.y a).f).det) := by
    intro a ha
    rw [← (hV a _).1, ← (hV (a + 1) _).1, ← (hV' a _).1, ← (hV' (a + 1) _).1]
    have := Dnn a (by omega); have := Dle (j - (a + 1)) (a + 1) (by omega); have := Dmono a ha
    linarith
  have hl𝒪 : (L.l : 𝒪) ≠ 0 := by
    intro h; have := congrArg (algebraMap 𝒪 Ω) h; rw [map_natCast, map_zero] at this
    exact L.prime.ne_zero (Nat.cast_eq_zero.1 this)
  have mj : j ∈ (jA : Finset ℕ) := mem_allVertices_of_le hj
  have hk := ker_inter K hF hG hS hD hI hC O W L g Ω 𝒪 T E w hl v t X X' c c' C C' γ j δ δ' hv ht hU (FX 0 m0)
    (FX' 0 m0) G G' (fun a h => (hV a h).2) (fun a h => (hV' a h).2) (by rw [← (hV 0 m0).1, h0]) hst
  obtain ⟨N, u, hu, hN⟩ := exists_matrix_mul_eq_smul_of_dvd hF E w (FX 0 m0) (G j mj) (chain_map_isQ C hj).1 (C.typ j mj).2.dv
  have bj := bound_T (vax hv) hl𝒪 _ N u hu hN
  obtain ⟨hd1, hd2⟩ := comp_dvd_mul_and_mul_dvd_comp hG C C' γ j hU
  have qf' := chain_map_isQ C' hj
  have hA : (FX 0 m0).mat (G' j mj) w (Hom.comp (C'.y j).f γ) =
      (FX' 0 m0).mat (G' j mj) w (C'.y j).f * (FX 0 m0).mat (FX' 0 m0) w γ :=
    (((hF _ _ L g T E w).1 X X' (FX 0 m0) (FX' 0 m0) γ).2.2 hU.quasiIsogeny.1).2.1 _ (G' j mj) (C'.y j).f
  obtain ⟨N', u', hu', hN'⟩ := exists_matrix_mul_eq_smul_of_dvd hF E w (FX 0 m0) (G' j mj) (UnitaryVanishing.IsogenyChainSteps.lin_comp hU.quasiIsogeny.1 qf'.1) hd1
  rw [hA] at hN'
  have hNγ := hN'
  rw [← Matrix.mul_assoc] at hNγ
  have bγ := bound_T (vax hv) hl𝒪 _ _ u' hu' hNγ
  obtain ⟨b, σ, hb, hσ⟩ := hd2
  have hr := mat_rel hF E w (FX 0 m0) (FX 0 m0) (G' j mj) (IwahoriModel.IsogenyAtPlaceCancellation.mul_lin L X 1) σ _ b hσ
  rw [mul_mat hF E w, hA] at hr
  have hvr := val_r (vax hv) hl𝒪 _ N' _ u' (E.χ w b) hu' (E.un w b hb) hN' hr
  have d := congrArg (fun M => algebraMap T 𝒪 (Matrix.det M)) hN'
  simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, map_mul, map_pow,
    map_natCast] at d
  have hp : algebraMap T 𝒪 N'.det * (algebraMap T 𝒪 ((FX' 0 m0).mat (G' j mj) w (C'.y j).f).det *
      algebraMap T 𝒪 ((FX 0 m0).mat (FX' 0 m0) w γ).det) ≠ 0 := by
    rw [d]; exact pow_ne_zero _ (mul_ne_zero (hu'.map (algebraMap T 𝒪)).ne_zero hl𝒪)
  obtain ⟨-, h2⟩ := mul_ne_zero_iff.1 hp
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h2
  rw [Matrix.det_mul, map_mul, hv.mul _ _ h3 h4] at hvr
  have hpq : LinearMap.ker (((FX 0 m0).mat (G j mj) w (C.y j).f).map (algebraMap T (ResidueField 𝒪))).mulVecLin ⊓
      LinearMap.ker (((FX 0 m0).mat (FX' 0 m0) w γ).map (algebraMap T (ResidueField 𝒪))).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact hk x (by simpa using LinearMap.mem_ker.1 hx.1) (by simpa using LinearMap.mem_ker.1 hx.2)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (((FX 0 m0).mat (G j mj) w (C.y j).f).map (algebraMap T (ResidueField 𝒪))).mulVecLin)
    (LinearMap.ker (((FX 0 m0).mat (FX' 0 m0) w γ).map (algebraMap T (ResidueField 𝒪))).mulVecLin)
  rw [hpq, finrank_bot, add_zero] at hsum
  have hle := Submodule.finrank_le (LinearMap.ker (((FX 0 m0).mat (G j mj) w (C.y j).f).map
    (algebraMap T (ResidueField 𝒪))).mulVecLin ⊔
    LinearMap.ker (((FX 0 m0).mat (FX' 0 m0) w γ).map (algebraMap T (ResidueField 𝒪))).mulVecLin)
  rw [Module.finrank_fin_fun] at hle
  have hdim : (Module.finrank (ResidueField 𝒪) (LinearMap.ker (((FX 0 m0).mat (G j mj) w (C.y j).f).map
      (algebraMap T (ResidueField 𝒪))).mulVecLin) : ℝ) + Module.finrank (ResidueField 𝒪)
      (LinearMap.ker (((FX 0 m0).mat (FX' 0 m0) w γ).map (algebraMap T (ResidueField 𝒪))).mulVecLin) ≤ Rank.r := by
    exact_mod_cast (hsum ▸ hle)
  refine ⟨Module.finrank (ResidueField 𝒪) (LinearMap.ker (((FX 0 m0).mat (G j mj) w (C.y j).f).map
    (algebraMap T (ResidueField 𝒪))).mulVecLin), ?_⟩
  have e1 := (hV j mj).1
  have e2 := (hV' j mj).1
  linarith

end UnitaryVanishing.KernelIntersectionStrictBound
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]

theorem step_degrees_monotone (K : IwahoriModel.LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hD : StepDetEqProdValuations) (hI : StepMapTangentInjective) (hC : FullChainDegrees) : ChainDegreesMonotoneUnderU := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl v t X X' c c' C C' γ j δ δ' hv ht hU hδ hδ'
  exact ⟨UnitaryVanishing.DegreeDifferenceMonotone.mono_le K hF hG hS hD hC O W L g Ω 𝒪 T E w hl v t X X' c c' C C' γ j δ δ' hv ht hU hδ hδ',
    UnitaryVanishing.KernelIntersectionStrictBound.strict K hF hG hS hD hI hC O W L g Ω 𝒪 T E w hl v t X X' c c' C C' γ j δ δ' hv ht hU hδ hδ'⟩

end UnitaryVanishing
end
end
