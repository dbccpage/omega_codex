import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ValuationRing
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.HolomorphicMapLinear

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat)
open SiegelFamily (Frame Frames Pts)
open SiegelFamily.Lift (same_symm same_trans)

namespace LangFrobeniusFixedPoint

theorem factorial_smul_mem {H : Type} [AddCommGroup H] [Finite H] (φ : H →+ H) {k : ℕ} (hk : Nat.card φ.ker ≤ k) (h : H) :
    k.factorial • h ∈ φ.range := by
  have h1 : φ.range.index = Nat.card φ.ker := AddSubgroup.index_range
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.card_pos (α := φ.ker)) hk
  rw [hc, ← h1, mul_comm, mul_smul]
  exact nsmul_mem (φ.range.nsmul_index_mem h) c

section Val
variable {p : ℕ} {v : AbsoluteValue Qbar ℝ}

theorem exists_residues (hv : IsPrimeOver p v) : ∃ (R : Type) (_ : Finite R) (ρ : {a : Qbar // v a ≤ 1 ∧ v (a - a ^ p) < 1} → R),
    ∀ a b, ρ a = ρ b → v (a.1 - b.1) < 1 := by
  obtain ⟨O, h1, h2, -⟩ := VersalFamily.val p v hv
  have hf : {c : IsLocalRing.ResidueField O | (Polynomial.X ^ p - Polynomial.X : Polynomial _).IsRoot c}.Finite :=
    Set.not_infinite.1 fun h => FiniteField.X_pow_card_sub_X_ne_zero _ hv.prime.one_lt (Polynomial.eq_zero_of_infinite_isRoot _ h)
  refine ⟨_, hf.to_subtype, fun a => ⟨IsLocalRing.residue O ⟨a.1, (h1 _).2 a.2.1⟩, ?_⟩, fun a b h => ?_⟩
  · have := (IsLocalRing.residue_eq_zero_iff _).2 ((h2 (⟨a.1, (h1 _).2 a.2.1⟩ - ⟨a.1, (h1 _).2 a.2.1⟩ ^ p)).2 a.2.2)
    rw [map_sub, map_pow, sub_eq_zero] at this
    change Polynomial.eval _ _ = 0
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← this, sub_self]
  · refine (h2 (⟨a.1, (h1 _).2 a.2.1⟩ - ⟨b.1, (h1 _).2 b.2.1⟩)).1 ((IsLocalRing.residue_eq_zero_iff _).1 ?_)
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h

theorem sub_lt (hv : IsNonarchimedean v) {a b : Qbar} (ha : v a < 1) (hb : v b < 1) : v (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact (hv a (-b)).trans_lt (max_lt ha (by rwa [v.map_neg]))

theorem meet (hv : IsNonarchimedean v) {ι : Type} {P Q : ι → Qbar} {i : ι} (hP : P i = 1) (hQ : Q i = 1) (h : ∀ j, v (P j) ≤ 1)
    (h' : ∀ j, v (P j - Q j) < 1) : HaveSameReduction v P Q := by
  refine ⟨i, i, fun a b => ?_⟩
  have key (a b) : v (P a * (P b - Q b)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (h a)).trans_lt (h' b)
  rw [hP, hQ, map_one, mul_one, show P a * Q b - P b * Q a = P b * (P a - Q a) - P a * (P b - Q b) by ring]
  exact sub_lt hv (key _ _) (key _ _)

variable (v) in
theorem normalise {n : ℕ} {e : Qbar →+* ℂ} {R : Fin (n + 1) → ℂ} (h : ∃ P, Same (e ∘ P) R) :
    ∃ P : Fin (n + 1) → Qbar, Same (e ∘ P) R ∧ (∃ i, P i = 1) ∧ ∀ i, v (P i) ≤ 1 := by
  obtain ⟨P, h⟩ := h
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => v (P i)
  have h0 : P i ≠ 0 := fun h0 => h.1 (funext fun j => by
    have := hi j
    rw [h0, map_zero] at this
    simp [v.eq_zero.1 (le_antisymm this (v.nonneg _))])
  refine ⟨fun j => P j / P i, same_trans (same_symm ⟨h.1, e (P i), funext fun j => ?_⟩) h, ⟨i, div_self h0⟩, fun j => ?_⟩
  · change e (P j) = e (P i) * e (P j / P i)
    rw [← map_mul, mul_div_cancel₀ _ h0]
  · rw [map_div₀]
    exact div_le_one_of_le₀ (hi j) (v.nonneg _)

end Val

theorem same_map {ι : Type} (τ : ℂ ≃+* ℂ) {P Q : ι → ℂ} (h : Same P Q) : Same (τ ∘ P) (τ ∘ Q) := by
  obtain ⟨h0, c, hc⟩ := h
  exact ⟨fun h => h0 (funext fun i => τ.map_eq_zero_iff.1 (congrFun h i)), τ c, funext fun i => by simp [hc]⟩

theorem eq_of_same {ι : Type} {e : Qbar →+* ℂ} {P Q : ι → Qbar} {i : ι} (hP : P i = 1) (hQ : Q i = 1) (h : Same (e ∘ P) (e ∘ Q)) :
    P = Q := by
  obtain ⟨-, c, hc⟩ := h
  have h1 : c = 1 := by simpa [hP, hQ] using (congrFun hc i).symm
  rw [h1, one_smul] at hc
  exact funext fun j => e.injective (congrFun hc j)

variable {g n d : ℕ}

def divHom (Ω : Period g) (N : ℕ) : (HomologyBasisIndex g → ℤ) →+ E g :=
  .mk' (fun a => rat Ω fun i => a i / N) fun a b => by
    rw [rat, rat, rat, ← map_add]
    congr 1
    funext i
    simp [add_div]

theorem divHom_one (Ω : Period g) (a) : divHom Ω 1 a = lat Ω a := by
  change Ω _ = Ω _
  simp

theorem smul_divHom (Ω : Period g) {N : ℕ} (hN : N ≠ 0) (a) : N • divHom Ω N a = lat Ω a := by
  change N • Ω _ = Ω _
  rw [← map_nsmul]
  congr 1
  funext i
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp [mul_div_cancel₀ _ this]

abbrev Torus (Ω : Period g) := E g ⧸ (divHom Ω 1).range

def pr (Ω : Period g) : E g →+ Torus Ω := QuotientAddGroup.mk' _

theorem pr_eq_zero_iff_mem_lattice {Ω : Period g} {w : E g} : pr Ω w = 0 ↔ ∃ a, lat Ω a = w :=
  (QuotientAddGroup.eq_zero_iff w).trans (exists_congr fun a => by rw [divHom_one])

theorem pr_lattice_eq_zero (Ω : Period g) (a) : pr Ω (lat Ω a) = 0 := pr_eq_zero_iff_mem_lattice.2 ⟨a, rfl⟩

theorem same_iff (F : Frame g n d) (v w : E g) : Same (F.θ v) (F.θ w) ↔ pr F.Ω v = pr F.Ω w := by
  rw [SiegelFamily.Lift.same_iff, ← sub_eq_zero, ← map_sub, pr_eq_zero_iff_mem_lattice]
  constructor
  · intro h
    choose k hk using h
    exact ⟨k, by rw [lat, ← funext hk, LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨a, ha⟩ i
    exact ⟨a i, by rw [← ha, lat, LinearEquiv.symm_apply_apply]⟩

def torsion (Ω : Period g) (N : ℕ) : AddSubgroup (Torus Ω) := ((pr Ω).comp (divHom Ω N)).range

theorem mem_torsion {Ω : Period g} {N : ℕ} (hN : N ≠ 0) {q : Torus Ω} : q ∈ torsion Ω N ↔ N • q = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [AddMonoidHom.comp_apply, ← map_nsmul, smul_divHom Ω hN, pr_lattice_eq_zero]
  · intro h
    obtain ⟨w, rfl⟩ : ∃ w, pr Ω w = q := QuotientAddGroup.mk'_surjective _ q
    rw [← map_nsmul, pr_eq_zero_iff_mem_lattice] at h
    obtain ⟨a, ha⟩ := h
    rw [← smul_divHom Ω hN, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at ha
    exact ⟨a, congrArg (pr Ω) (smul_right_injective _ (Nat.cast_ne_zero.2 hN) ha)⟩

theorem finite_torsion (Ω : Period g) {N : ℕ} (hN : N ≠ 0) : Finite (torsion Ω N) := by
  have : AddGroup.FG (HomologyBasisIndex g → ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  have : AddGroup.FG (torsion Ω N) := AddGroup.fg_range _
  exact AddCommGroup.finite_of_fg_isAddTorsion _ fun q =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero hN, Subtype.ext ((mem_torsion hN).1 q.2)⟩

theorem exists_smul {Ω : Period g} {m : ℕ} (hm : m ≠ 0) (q : Torus Ω) : ∃ r, m • r = q := by
  obtain ⟨w, rfl⟩ : ∃ w, pr Ω w = q := QuotientAddGroup.mk'_surjective _ q
  refine ⟨pr Ω ((m : ℂ)⁻¹ • w), ?_⟩
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]

theorem lang {Ω : Period g} (φ : Torus Ω →+ Torus Ω) {p D : ℕ} (hp : p.Prime) (hD : ¬ p ∣ D) (R : Type) [Finite R]
    (h : ∀ N, ¬ p ∣ N → ∃ ρ : {q // N • q = 0 ∧ φ q = 0} → R, Function.Injective ρ) {s : Torus Ω} (hs : D • s = 0) :
    ∃ N r, ¬ p ∣ N ∧ D ∣ N ∧ N • r = 0 ∧ φ r = s := by
  obtain ⟨α, m, hm, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card R).factorial_ne_zero p hp.ne_one
  have hN : ¬ p ∣ D * m := fun h => (hp.dvd_mul.1 h).elim hD hm
  have h0 : D * m ≠ 0 := fun h => hN (h ▸ dvd_zero p)
  have := finite_torsion Ω h0
  obtain ⟨ρ, hρ⟩ := h _ hN
  let ψ : torsion Ω (D * m) →+ torsion Ω (D * m) := (φ.comp (torsion Ω (D * m)).subtype).codRestrict _ fun q =>
    (mem_torsion h0).2 (by rw [AddMonoidHom.comp_apply, ← map_nsmul, AddSubgroup.subtype_apply, (mem_torsion h0).1 q.2, map_zero])
  have hc : Nat.card ψ.ker ≤ Nat.card R := Nat.card_le_card_of_injective
    (fun q => ρ ⟨q.1.1, (mem_torsion h0).1 q.1.2, congrArg Subtype.val q.2⟩)
    fun q q' hq => Subtype.ext (Subtype.ext (Subtype.mk.inj (hρ hq)))
  obtain ⟨r₀, hr₀⟩ := exists_smul (right_ne_zero_of_mul h0) s
  obtain ⟨r, hr⟩ := factorial_smul_mem ψ hc ⟨r₀, (mem_torsion h0).2 (by rw [mul_smul, hr₀, hs])⟩
  have hr' : φ r = (Nat.card R).factorial • r₀ := congrArg Subtype.val hr
  rw [hk, mul_smul, hr₀] at hr'
  obtain ⟨u, w, huw⟩ : IsCoprime ((p ^ α : ℕ) : ℤ) D := Nat.isCoprime_iff_coprime.2 ((hp.coprime_iff_not_dvd.2 hD).pow_left α)
  refine ⟨D * m, u • r.1, hN, dvd_mul_right _ _, by rw [smul_comm, (mem_torsion h0).1 r.2, smul_zero], ?_⟩
  have h1 := congrArg (· • s) huw
  simp only [add_smul, mul_smul, natCast_zsmul, hs, smul_zero, add_zero, one_smul] at h1
  rw [map_zsmul, hr', h1]

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} {Φ : Frames X d}

theorem exists_action (hS : SymmetricTranslateExistence) (hC : ComplexAutomorphismExtension) (hA : Act Φ) {x : Fin X.m → Qbar} {e : Qbar →+* ℂ} {z : Pts X} (hz : z.1 = e ∘ x)
    (σ : GalQ) (hσ : σ ∘ x = x) : ∃ T : Torus (Φ.fr z).Ω →+ Torus (Φ.fr z).Ω,
      (∀ (P : Fin (X.n + 1) → Qbar) w w', Same (e ∘ P) ((Φ.fr z).θ w) → pr _ w' = T (pr _ w) → Same (e ∘ σ ∘ P) ((Φ.fr z).θ w')) ∧
      ∀ y, Sym (Φ.fr z) y → (2 * d) • (T (pr _ y) - pr _ y) = 0 := by
  obtain ⟨τ, hτ⟩ := hC.1 e (e.comp σ.toRingEquiv.toRingHom)
  obtain ⟨t, h1, h2, -, h3⟩ := hA.1 τ z z (by
    rw [hz]
    exact funext fun i => (congrArg e (congrFun hσ i)).symm.trans (hτ (x i)).symm)
  let t' : E g →+ Torus (Φ.fr z).Ω := .mk' (fun w => pr _ (t w)) fun a b => by
    obtain ⟨c, hc⟩ := h2 a b
    rw [hc, map_add, map_add, pr_lattice_eq_zero, add_zero]
  refine ⟨QuotientAddGroup.lift _ t' fun w hw => ?_, fun P w w' hP hw => ?_, fun y hy => ?_⟩
  · have h4 : pr (Φ.fr z).Ω w = pr _ 0 := ((QuotientAddGroup.eq_zero_iff w).2 hw).trans (map_zero _).symm
    have h5 : t' w = t' 0 :=
      (same_iff _ _ _).1 (same_trans (same_symm (h1 w)) (same_trans (same_map τ ((same_iff _ _ _).2 h4)) (h1 0)))
    exact h5.trans (map_zero _)
  · have h4 : e ∘ σ ∘ P = τ ∘ e ∘ P := funext fun i => (hτ (P i)).symm
    rw [h4]
    exact same_trans (same_map τ hP) (same_trans (h1 w) ((same_iff _ _ _).2 hw.symm))
  · obtain ⟨a, ha⟩ := ((hS _ _ _ _ (lt_of_lt_of_le two_pos Φ.two) Φ.card).2 _ (h3 y hy)).1 y hy
    change (2 * d) • (pr _ (t y) - pr _ y) = 0
    rw [← map_sub, ← map_nsmul, ha, pr_lattice_eq_zero]

theorem separate (hS : Sep Φ) {p v} {x : Fin X.m → Qbar} {e : Qbar →+* ℂ} {z : Pts X} (A : At (d := d) p v x e z) {w w' P P'} {N : ℕ}
    (hN : ¬ p ∣ N) (hP : Same (e ∘ P) ((Φ.fr z).θ w)) (hP' : Same (e ∘ P') ((Φ.fr z).θ w'))
    (h : N • (pr (Φ.fr z).Ω w' - pr _ w) = 0) (hm : HaveSameReduction v P P') : pr (Φ.fr z).Ω w' = pr _ w := by
  have h0 : N ≠ 0 := fun h => hN (h ▸ dvd_zero p)
  obtain ⟨a, ha⟩ := (mem_torsion h0).2 h
  rw [AddMonoidHom.comp_apply] at ha
  have h1 : pr (Φ.fr z).Ω w' = pr _ (w + divHom (Φ.fr z).Ω N a) := by rw [map_add, ha, add_sub_cancel]
  obtain ⟨s, rfl⟩ := hS p v x e z w P P' N a A.prime A.eq A.integral hN hP (same_trans hP' ((same_iff _ _ _).2 h1)) hm
  rw [h1, map_nsmul, smul_divHom _ h0, map_add, pr_lattice_eq_zero, add_zero]

end LangFrobeniusFixedPoint

open LangFrobeniusFixedPoint in
theorem lFix (hS : SymmetricTranslateExistence) (hC : ComplexAutomorphismExtension) : FixOfActionOfSeparation := by
  intro ℓ _ g d X Φ hA hsep p v x e z A
  obtain ⟨⟨y₀, hy₀⟩, hsym⟩ := hS _ _ _ (Φ.fr z) (lt_of_lt_of_le two_pos Φ.two) Φ.card
  by_cases hσ : ∃ σ, IsFrob v p σ
  swap
  · obtain ⟨P, h1, h2, h3⟩ := normalise v (hA.2 x e z y₀ 0 A.eq (.inr hy₀))
    exact ⟨_, P, (hsym y₀ hy₀).2 0, h1, h2, h3, fun σ h => absurd ⟨σ, h⟩ hσ⟩
  obtain ⟨σ, hσ⟩ := hσ
  obtain ⟨T, hT, hTy⟩ := exists_action hS hC hA A.eq σ (A.fixed σ hσ)
  have one (σ : GalQ) {P : Fin (X.n + 1) → Qbar} {i} (h : P i = 1) : (σ ∘ P) i = 1 := by rw [Function.comp, h, map_one]
  have fixed {P : Fin (X.n + 1) → Qbar} {w i} (hi : P i = 1) (hP : Same (e ∘ P) ((Φ.fr z).θ w)) (hw : pr _ w = T (pr _ w))
      (hv : ∀ j, v (P j) ≤ 1) (j) : v (P j - P j ^ p) < 1 := by
    have h1 := congrFun (eq_of_same (one σ hi) hi (same_trans (hT P w w hP hw) (same_symm hP))) j
    have h2 := hσ _ (hv j)
    rwa [show σ (P j) = P j from h1] at h2
  obtain ⟨R, _, ρ, hρ⟩ := exists_residues A.prime
  obtain ⟨N, r, hN, ⟨m, hm⟩, hr, hTr⟩ := lang (T - .id _) A.prime.prime A.coprime (Fin (X.n + 1) × (Fin (X.n + 1) → R)) (fun N hN => by
    have h0 : N ≠ 0 := fun h => hN (h ▸ dvd_zero p)
    have key (q : {q // N • q = 0 ∧ (T - AddMonoidHom.id _ : _ →+ _) q = 0}) : ∃ (w : E g) (P : Fin (X.n + 1) → Qbar) (i : _), pr _ w = q.1 ∧
        Same (e ∘ P) ((Φ.fr z).θ w) ∧ P i = 1 ∧ ∀ j, v (P j) ≤ 1 ∧ v (P j - P j ^ p) < 1 := by
      obtain ⟨a, ha⟩ := (mem_torsion h0).2 q.2.1
      rw [AddMonoidHom.comp_apply] at ha
      obtain ⟨P, h1, ⟨i, h2⟩, h3⟩ := normalise v (hA.2 x e z 0 (fun i => a i / N) A.eq (.inl rfl))
      rw [zero_add] at h1
      exact ⟨_, P, i, ha, h1, h2, fun j => ⟨h3 j, fixed (w := divHom _ N a) h2 h1 (by rw [ha]; exact (sub_eq_zero.1 q.2.2).symm) h3 j⟩⟩
    choose w P i h1 h2 h3 h4 using key
    refine ⟨fun q => (i q, fun j => ρ ⟨P q j, h4 q j⟩), fun q q' h => Subtype.ext ?_⟩
    obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h
    rw [← h1, ← h1]
    refine (separate hsep A hN (h2 q) (h2 q') (by rw [h1, h1, smul_sub, q.2.1, q'.2.1, sub_zero])
      (meet A.prime.ultra (h3 q) ((show i q = i q' from h5) ▸ h3 q') (fun j => (h4 q j).1) fun j => hρ _ _ (congrFun h6 j))).symm)
    (hTy y₀ hy₀)
  have h0 : N ≠ 0 := fun h => hN (h ▸ dvd_zero p)
  obtain ⟨a, ha⟩ := (mem_torsion h0).2 (show N • (-r) = 0 by rw [smul_neg, hr, neg_zero])
  rw [AddMonoidHom.comp_apply] at ha
  obtain ⟨P, h1, ⟨i, h2⟩, h3⟩ := normalise v (hA.2 x e z y₀ (fun i => a i / N) A.eq (.inr hy₀))
  refine ⟨_, P, (hsym y₀ hy₀).2 _, h1, ⟨i, h2⟩, h3, fun σ' hσ' => ?_⟩
  have hy : pr (Φ.fr z).Ω (y₀ + rat (Φ.fr z).Ω fun i => a i / N) = pr _ y₀ - r := by
    rw [map_add, sub_eq_add_neg, ← ha]
    rfl
  have h4 := fixed h2 h1 (by
    have : T r - r = _ := hTr
    rw [hy, map_sub, sub_eq_iff_eq_add.1 this]
    abel) h3
  obtain ⟨T', hT', hTy'⟩ := exists_action hS hC hA A.eq σ' (A.fixed σ' hσ')
  obtain ⟨w, hw⟩ : ∃ w, pr _ w = T' (pr _ (y₀ + rat (Φ.fr z).Ω fun i => a i / N)) := QuotientAddGroup.mk'_surjective _ _
  have h5 := hT' P _ w h1 hw
  have h6 := separate hsep A hN h1 h5 (by
    have h7 : N • (T' (pr _ y₀) - pr _ y₀) = 0 := by rw [hm, mul_comm, mul_smul, hTy' y₀ hy₀, smul_zero]
    rw [hw, hy, map_sub, sub_sub_sub_comm, smul_sub, h7, smul_sub, ← map_nsmul, hr, map_zero, sub_zero, sub_zero])
    (meet A.prime.ultra h2 (one σ' h2) h3 fun j => by
      have := sub_lt A.prime.ultra (h4 j) (hσ' _ (h3 j))
      rwa [sub_sub_sub_cancel_right] at this)
  exact eq_of_same (one σ' h2) h2 (same_trans h5 (same_trans ((same_iff _ _ _).2 h6) (same_symm h1)))

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
