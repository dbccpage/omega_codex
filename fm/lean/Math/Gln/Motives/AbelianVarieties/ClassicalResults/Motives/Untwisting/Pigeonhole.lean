import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.WeilNumbers

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Twist Matrix Filter Topology

variable {ℓ : ℕ} [Fact ℓ.Prime] {m : ℕ}

namespace Pigeon
variable {Q Q' : ℕ → AbsoluteValue Qbar ℝ → GalQ → Prop}

theorem atSplit_mono (h : AtSplit Q) (k : ∀ p v σ, IsPrimeOver p v → Q p v σ → Q' p v σ) : AtSplit Q' :=
  h.imp fun _ h => h.mono fun σ h p v a b c => k p v σ a (h p v a b c)

theorem atSplit_and (h : AtSplit Q) (k : AtSplit Q') : AtSplit fun p v σ => Q p v σ ∧ Q' p v σ := by
  obtain ⟨p₀, h⟩ := h
  obtain ⟨p₁, k⟩ := k
  exact ⟨p₀ + p₁, (h.and k).mono fun σ h p v a b c => ⟨h.1 p v a (by omega) c, h.2 p v a (by omega) c⟩⟩

theorem atSplit_all {I : Type} [Finite I] {Q : I → ℕ → AbsoluteValue Qbar ℝ → GalQ → Prop} (h : ∀ i, AtSplit (Q i)) :
    AtSplit fun p v σ => ∀ i, Q i p v σ := by
  choose p₀ h using h
  obtain ⟨b, hb⟩ := (Set.finite_range p₀).bddAbove
  exact ⟨b, (eventually_all.2 h).mono fun σ h p v x y z i => h i p v x ((hb ⟨i, rfl⟩).trans y) z⟩

theorem exists_open {U : Set GalQ} (h : U ∈ 𝓝 1) : ∃ H : Subgroup GalQ, IsOpen (H : Set GalQ) ∧ ∀ σ ∈ H, σ ∈ U := by
  obtain ⟨F, _, le⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  exact ⟨_, F.fixingSubgroup_isOpen, le⟩

theorem dense_frob [ShtukaTheory.Chebotarev] (p₀ : ℕ) :
    Dense {σ : GalQ | ∃ p v, IsPrimeOver p v ∧ p₀ ≤ p ∧ IsFrob v p σ} := fun g => mem_closure_iff_nhds.2 fun U hU => by
  obtain ⟨H, o, le⟩ := exists_open (U := (g * ·) ⁻¹' U) ((continuous_const_mul g).continuousAt (by simpa))
  obtain ⟨C, -, k⟩ := ShtukaTheory.Galois.exists_frob_coset
  obtain ⟨S, u⟩ := ShtukaTheory.Galois.exists_unram o
  obtain ⟨σ, ⟨v, w, f⟩, m⟩ := k _ S _ o u (le_max_left _ (p₀ : ℝ)) g
  exact ⟨σ, by simpa using le _ m, v.p, v.abs, v.isPrimeOver f.1,
    Nat.cast_le.1 (max_le_iff.1 (ShtukaTheory.Galois.mem_window.1 w).2.2.1).2, f.toAbs⟩

structure Piece (H : Subgroup GalQ) (X : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) : Prop where
  one : X 1 = 1
  mul {σ τ} : σ ∈ H → τ ∈ H → X (σ * τ) = X σ * X τ
  continuous : ContinuousOn X H

variable {H H' : Subgroup GalQ} {X Y β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)}

theorem Piece.mono (h : Piece H X) (le : H' ≤ H) : Piece H' X :=
  ⟨h.one, fun a b => h.mul (le a) (le b), h.continuous.mono le⟩

theorem Piece.mul_inv (h : Piece H X) {σ} (k : σ ∈ H) : X σ * X σ⁻¹ = 1 := by
  rw [← h.mul k (inv_mem k), mul_inv_cancel, h.one]

theorem Piece.ne_zero [NeZero m] (h : Piece H X) {σ} (k : σ ∈ H) : X σ ≠ 0 :=
  left_ne_zero_of_mul_eq_one (h.mul_inv k)

theorem of_summand {n : ℕ} {S : Finset ℕ} {T : GalQ → Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : IsRep H S T) {i q}
    (s : ∀ᶠ σ in 𝓝 1, Summand ((T σ).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) (X σ) i q) :
    (∃ H : Subgroup GalQ, IsOpen (H : Set GalQ) ∧ Piece H X) ∧ AtSplit fun p _ σ => ∃ D, IsWeil D p (X σ) := by
  have near := s.and (h.isOpen.mem_nhds H.one_mem)
  refine ⟨?_, S.sup id + 1, near.mono fun σ k p v hv le f => ⟨_, ((h.isWeil hv (fun x =>
    Nat.not_succ_le_self _ (le.trans (Finset.le_sup (f := id) x))) k.2 f).map _).summand k.1⟩⟩
  obtain ⟨K, o, le⟩ := exists_open near
  refine ⟨K, o, ?_, fun {σ τ} a b => ?_, ?_⟩
  · rw [← (le 1 K.one_mem).1.eq, h.one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, (le 1 K.one_mem).1.one]
  · rw [← (le _ (mul_mem a b)).1.eq, h.mul (le σ a).2 (le τ b).2, Matrix.map_mul, ((le σ a).1.mul (le τ b).1).eq]
  · have c : Continuous fun A : Matrix (Fin n) (Fin n) ℚ_[ℓ] => q * A.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * i :=
      (continuous_const.matrix_mul (continuous_id.matrix_map (continuous_algebraMap _ _))).matrix_mul continuous_const
    exact (c.comp_continuousOn (h.continuous.mono fun σ k => (le σ k).2)).congr fun σ k => (le σ k).1.eq.symm

theorem of_inVariety (u : U8 ℓ) (pub : NumberFieldAbelianVarietyTheorems) (h : InVariety X) :
    (∃ H : Subgroup GalQ, IsOpen (H : Set GalQ) ∧ Piece H X) ∧ AtSplit fun p _ σ => ∃ D, IsWeil D p (X σ) := by
  obtain ⟨K, _, S, n, T, τ, i, q, -, -, r, s⟩ := u pub m X h
  exact of_summand r (mem_of_superset (r.isOpen.mem_nhds (one_mem _)) s)

theorem exists_character [NeZero m] {ϑ ψ : GalQ → PadicAlgCl ℓ} (h : Piece H fun σ => ϑ σ • β σ)
    (k : Piece H fun σ => ψ σ • β σ) :
    ∃ η : H →* PadicAlgCl ℓ, Continuous η ∧ ∀ σ : H, ψ σ ≠ 0 ∧ η σ = ϑ σ / ψ σ := by
  have ne {σ} (a : σ ∈ H) : ψ σ ≠ 0 := left_ne_zero_of_smul (k.ne_zero a)
  have e {σ} (a : σ ∈ H) : ϑ σ • β σ = (ϑ σ / ψ σ) • ψ σ • β σ := by rw [smul_smul, div_mul_cancel₀ _ (ne a)]
  refine ⟨⟨⟨fun σ => ϑ σ / ψ σ, ?_⟩, fun σ τ => ?_⟩, ?_, fun σ => ⟨ne σ.2, rfl⟩⟩
  · refine smul_left_injective _ (k.ne_zero H.one_mem) ((e H.one_mem).symm.trans ?_)
    exact (h.one.trans k.one.symm).trans (one_smul _ _).symm
  · refine smul_left_injective _ (k.ne_zero (mul_mem σ.2 τ.2)) ((e (mul_mem σ.2 τ.2)).symm.trans ?_)
    have a := h.mul σ.2 τ.2
    have b := k.mul σ.2 τ.2
    simp only at a b ⊢
    rw [a, b, e σ.2, e τ.2, smul_mul_smul_comm]
  · refine ((h.continuous.domRestrict.matrix_mul (k.continuous.domRestrict.comp
      (continuous_inv (G := H)))).matrix_elem 0 0).congr fun σ => ?_
    have := k.mul_inv σ.2
    change (ϑ σ • β σ * ψ σ.1⁻¹ • β σ.1⁻¹) 0 0 = ϑ σ / ψ σ
    rw [e σ.2, smul_mul_assoc, this]
    simp

def Shift (m : ℕ) (N : IntermediateField ℚ Qbar) (r : GalQ → ℤ) : Type :=
  {k : GalQ → ℤ // (∀ c, ∀ g ∈ N.fixingSubgroup, k (c * g) = k c) ∧ (∀ c, k c ∈ Set.Icc (-1 : ℤ) 1) ∧ Odd k ∧
    ∀ c, 0 ≤ r c + m * k c ∧ r c + m * k c ≤ m}

instance (N : IntermediateField ℚ Qbar) [FiniteDimensional ℚ N] (r : GalQ → ℤ) : Finite (Shift m N r) := by
  have := N.fixingSubgroup.quotient_finite_of_isOpen N.fixingSubgroup_isOpen
  refine Finite.of_injective (β := GalQ ⧸ N.fixingSubgroup → Set.Icc (-1 : ℤ) 1) (fun k x => ⟨k.1 x.out, k.2.2.1 _⟩)
    fun k l e => Subtype.ext (funext fun c => ?_)
  obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul N.fixingSubgroup c
  have : k.1 _ = l.1 _ := congrArg Subtype.val (congrFun e c)
  rwa [hg, k.2.1 c g g.2, l.2.1 c g g.2] at this

theorem exists_shift [NeZero m] {N : IntermediateField ℚ Qbar} [FiniteDimensional ℚ N] {r k : GalQ → ℤ} {p : ℕ}
    {v : AbsoluteValue Qbar ℝ} (hv : IsPrimeOver p v) {a δ : Qbar} (ha : a ∈ N) (hδ : WeilNumber ((p : ℝ) ^ m) δ)
    (w : WeilNumber ((p : ℝ) ^ m) (a ^ m * δ)) (hr : ∀ c : GalQ, v (c δ) = (p : ℝ) ^ (-r c))
    (hk : ∀ c : GalQ, v (c a) = (p : ℝ) ^ (-k c)) :
    ∃ i : Shift m N r, ∀ c : GalQ, v (c (a ^ m * δ)) = (p : ℝ) ^ (-(r c + m * i.1 c)) := by
  have lt : (1 : ℝ) < p := mod_cast hv.prime.one_lt
  have inj {s t : ℤ} (e : (p : ℝ) ^ s = p ^ t) : s = t := zpow_right_injective₀ (by positivity) lt.ne' e
  have val (c : GalQ) : v (c (a ^ m * δ)) = (p : ℝ) ^ (-(r c + m * k c)) := by
    rw [map_mul, map_mul, map_pow, map_pow, hr, hk, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (by positivity)]
    congr 1; ring
  have fix (c) (g) (h : g ∈ N.fixingSubgroup) : k (c * g) = k c := neg_injective <| inj <| by
    rw [← hk, ← hk, AlgEquiv.mul_apply, show g a = a from h ⟨a, ha⟩]
  have bd (c) := (w.gal c).slope hv (val c)
  refine ⟨⟨k, fix, fun c => ?_, ⟨mem_of_superset (N.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun g h c => fix c g h,
    fun e ι c h => ?_⟩, bd⟩, val⟩
  · have := (hδ.gal c).slope hv (hr c)
    have := bd c
    have : (0 : ℤ) < m := mod_cast NeZero.pos m
    constructor <;> nlinarith
  · have n := w.2 e
    rw [map_mul, norm_mul, mul_pow, hδ.2, mul_eq_right₀ (by positivity), map_pow, norm_pow, ← pow_mul,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero (NeZero.ne m) two_ne_zero)] at n
    have : ι a = a⁻¹ := e.injective (by rw [h, map_inv₀, Complex.inv_eq_conj n])
    refine neg_injective (inj ?_)
    rw [← hk, AlgEquiv.mul_apply, this, map_inv₀, map_inv₀, hk, ← _root_.zpow_neg]

end Pigeon

open Pigeon in
theorem untwist_of_halfTwist_slopes [ShtukaTheory.Chebotarev] (u4 : U4 ℓ) (u5 : U5 ℓ) (u6 : U6 ℓ) (u8 : U8 ℓ) : U7 ℓ := by
  intro pub flip V m _ β ϑ con iv sp tw
  obtain ⟨j⟩ := nonempty_emb (PadicAlgCl ℓ)
  obtain ⟨r, sl⟩ := u5 pub m j β iv sp
  obtain ⟨N₁, _, h₁⟩ := u4 pub V m j β ϑ con iv sp tw
  choose ψ ivψ N fin h₃ using fun i : Shift m N₁ r => flip m j β r i.1 iv sp sl i.2.2.2.1 i.2.2.2.2
  obtain ⟨N₂, _, h₂⟩ := sl
  obtain ⟨s, q, tw⟩ := tw
  obtain ⟨⟨H₁, o₁, pc₁⟩, w₁⟩ := of_summand (isRep_rep V) tw
  have w₂ := (of_inVariety u8 pub iv).2
  have w₃ (i) := (of_inVariety u8 pub (ivψ i)).2
  choose H₃ o₃ pc₃ using fun i => (of_inVariety u8 pub (ivψ i)).1
  obtain ⟨T, T0, hT⟩ := exists_exponent (N₁ ⊔ N₂ ⊔ ⨆ i, N i)
  have int : AtSplit fun p v _ => ∀ a ∈ N₁, a ≠ 0 → ∃ k : GalQ → ℤ, ∀ c : GalQ, v (c a) = (p : ℝ) ^ (-k c) :=
    (exists_zpow N₁).imp fun _ h => .of_forall fun _ p v a b _ => h p v a b
  obtain ⟨p₀, key⟩ : AtSplit fun _ _ σ => ∃ i, (ϑ σ / ψ i σ) ^ (m * T) = 1 := by
    refine atSplit_mono (atSplit_and (atSplit_and (atSplit_and h₁ w₁) (atSplit_and h₂ w₂))
      (atSplit_and int (atSplit_all fun i => atSplit_and (h₃ i) (w₃ i)))) ?_
    rintro p v σ hv ⟨⟨⟨⟨a, ha, ea⟩, _, w₁⟩, ⟨δ, hδ, eδ, vδ⟩, _, w₂⟩, int, all⟩
    have pos : (0 : ℝ) < p := mod_cast hv.prime.pos
    have x₁ := weilNumber_det j w₁ (a := a ^ m * δ) (by simp [ea, eδ])
    have x₂ := weilNumber_det j w₂ eδ
    rw [Fintype.card_fin] at x₁ x₂
    obtain ⟨k, hk⟩ := int a ha (fun z => x₁.ne_zero (by positivity) (by simp [z, NeZero.ne m]))
    obtain ⟨i, hi⟩ := exists_shift hv ha x₂ x₁ vδ hk
    obtain ⟨⟨b, hb, eb, vb⟩, _, w₃⟩ := all i
    have x₃ := weilNumber_det j w₃ eb
    rw [Fintype.card_fin] at x₃
    have := congrArg j (hT _ (div_mem (mul_mem (pow_mem ((le_sup_left.trans le_sup_left : N₁ ≤ _) ha) m)
      ((le_sup_right.trans le_sup_left : N₂ ≤ _) hδ)) (((le_iSup N i).trans le_sup_right : N i ≤ _) hb))
      (x₁.div_of_eq x₃ hv fun c => (hi c).trans (vb c).symm))
    refine ⟨i, ?_⟩
    rwa [map_one, map_pow, map_div₀, map_mul, map_pow, ea, eb, det_smul, Fintype.card_fin, ← eδ,
      mul_div_mul_right _ _ ((map_ne_zero j).2 (x₂.ne_zero (by positivity))), ← div_pow, ← pow_mul] at this
  obtain ⟨H, o, le⟩ := exists_open (key.and ((o₁.eventually_mem H₁.one_mem).and
    (eventually_all.2 fun i => (o₃ i).eventually_mem (H₃ i).one_mem)))
  choose η cη hη using fun i => exists_character (H := H) (pc₁.mono fun σ h => (le σ h).2.1)
    ((pc₃ i).mono fun σ h => (le σ h).2.2 i)
  obtain ⟨i, hi⟩ := u6 H _ η (m * T) _ cη (mul_ne_zero (NeZero.ne m) T0)
    ((dense_frob p₀).preimage o.isOpenMap_subtype_val) fun σ ⟨p, v, a, b, c⟩ =>
      ((le σ σ.2).1 p v a b c).imp fun i h => by rw [(hη i σ).2, h]
  refine (ivψ i).congr ?_
  have : ∀ᶠ σ : H in 𝓝 1, ψ i σ = ϑ σ := hi.mono fun σ h =>
    ((div_eq_one_iff_eq (hη i σ).1).1 ((hη i σ).2.symm.trans h)).symm
  refine mem_of_superset (o.isOpenMap_subtype_val.image_mem_nhds this) ?_
  rintro _ ⟨σ, h, rfl⟩
  exact congrArg (· • β σ) h

end AbelianMotives.ClassicalResults₂.Hodge
