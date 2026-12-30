import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference
open IsLocalRing
variable {v : AlgebraicPrime} {σ τ : GalQ} {a : Qbar}

namespace Residue
variable (hp : v.p.Prime)

theorem eq_zero_iff (x : v.valuationRingAtPrime hp) : residue _ x = 0 ↔ v.abs x < 1 := by
  rw [residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  by_cases h : (x : Qbar) = 0
  · simp only [h, true_or, map_zero, zero_lt_one]
  · rw [or_iff_right h, AlgebraicPrime.mem_valuationRingAtPrime, map_inv₀, not_le, one_lt_inv₀ (v.abs.pos h)]

theorem eq_iff (x y : v.valuationRingAtPrime hp) : residue _ x = residue _ y ↔ v.abs (x - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, eq_zero_iff]; rfl

instance : CharP (ResidueField (v.valuationRingAtPrime hp)) v.p := by
  rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (residue _), eq_zero_iff]
  exact (AlgebraicPrime.abs_p hp).trans_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt))

include hp in
theorem exists_pow (hτ : ∀ x, v.abs (τ x) = v.abs x) (s : Finset {x : Qbar // IsIntegral ℤ x}) :
    ∃ n : ℕ, ∀ x ∈ s, v.abs (τ x - x.1 ^ v.p ^ n) < 1 := by
  have := Fact.mk hp
  let k := ResidueField (v.valuationRingAtPrime hp)
  let _ : Algebra (ZMod v.p) k := ZMod.algebra _ _
  let t : v.valuationRingAtPrime hp →+* v.valuationRingAtPrime hp := (τ : Qbar →+* Qbar).restrict _ _ fun x hx => (hτ x).trans_le hx
  have : IsLocalHom t := ⟨fun x h => by
    rw [← residue_ne_zero_iff_isUnit, Ne, eq_zero_iff] at h ⊢
    rwa [← hτ]⟩
  let T : k →ₐ[ZMod v.p] k := ⟨ResidueField.map t,
    RingHom.congr_fun (Subsingleton.elim ((ResidueField.map t).comp (algebraMap (ZMod v.p) k)) _)⟩
  let i (x : {x : Qbar // IsIntegral ℤ x}) : v.valuationRingAtPrime hp := ⟨x, AlgebraicPrime.abs_le_one hp x.2⟩
  let F := IntermediateField.adjoin (ZMod v.p) (Set.range fun x : s => (residue _ (i x) : k))
  have : FiniteDimensional (ZMod v.p) F := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨x, rfl⟩
    exact (map_isIntegral_int (residue _) ((isIntegral_algHom_iff (v.valuationRingAtPrime hp).subtype.toIntAlgHom
      Subtype.val_injective (x := i x)).1 x.1.2)).tower_top
  have : Finite F := Module.finite_of_finite (ZMod v.p)
  obtain ⟨n, hn⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod v.p) v.p F (T.restrictNormal' F)
  refine ⟨n, fun x hx => (eq_iff hp (t (i x)) (i x ^ v.p ^ n)).1 ?_⟩
  let y : F := ⟨residue _ (i x), IntermediateField.subset_adjoin _ _ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [Nat.card_zmod] at hn
  exact (T.restrictNormal_commutes F y).symm.trans (congrArg Subtype.val (hn y))

theorem frob_pow (h : v.IsFrob σ) (n : ℕ) {x : Qbar} (hx : IsIntegral ℤ x) : v.abs ((σ ^ n) x - x ^ v.p ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ, pow_mul, AlgEquiv.mul_apply]
    exact AlgebraicPrime.abs_sub_lt_trans h.1 (by rwa [← map_sub σ, h.abs_apply]) (h.2 _ (hx.pow _))

include hp in
theorem fixed (h : ∀ σ, v.IsFrob σ → σ a = a) (hτ : ∀ x, v.abs (τ x) = v.abs x) : τ a = a := by
  have F := AlgebraicPrime.isFrob_frob hp
  have closed (x : Qbar) (P : Qbar → Prop) : IsClosed {γ : GalQ | P (γ x)} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    refine fun γ hγ => ⟨(γ⁻¹ * ·) ⁻¹' MulAction.stabilizer GalQ x, fun δ hδ => ?_,
      (stabilizer_isOpen_of_isIntegral x).preimage (by fun_prop), by simp⟩
    have : δ x = γ x := γ.symm_apply_eq.1 hδ
    simpa [this] using hγ
  obtain ⟨γ, e, hγ⟩ := (closed a (· = a)).isCompact.inter_iInter_nonempty
    (fun x : {x : Qbar // IsIntegral ℤ x} => {γ | v.abs (τ x - γ x) < 1})
    (fun x => closed x fun y => v.abs (τ x - y) < 1) fun s => by
      obtain ⟨n, hn⟩ := exists_pow hp hτ s
      exact ⟨v.frob ^ n, (MulAction.stabilizer GalQ a).pow_mem (h _ F) n, Set.mem_iInter₂.2 fun x hx =>
        AlgebraicPrime.abs_sub_lt_trans hp (hn x hx) (by rw [v.abs.map_sub]; exact frob_pow F n x.2)⟩
  have I : v.IsInertia (τ * γ⁻¹) := ⟨hp, fun x hx => by
    simpa using Set.mem_iInter.1 hγ ⟨_, isIntegral_gal γ⁻¹ hx⟩⟩
  have e : γ.symm a = a := γ.symm_apply_eq.2 (Eq.symm e)
  simpa [h _ F, e] using h _ (I.mul_isFrob F)

end Residue

theorem exists_int_near (h : v.IsFrob σ) (e : σ a = a) (ha : v.abs a ≤ 1) : ∃ n : ℤ, v.abs (a - n) < 1 := by
  have := Fact.mk h.1
  let x : v.valuationRingAtPrime h.1 := ⟨a, ha⟩
  have k : residue _ x = residue _ (x ^ v.p) := (Residue.eq_iff ..).2 (by simpa [e, x] using h.abs_lt ha)
  obtain ⟨n, hn⟩ := (mem_bot_iff_intCast v.p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ v.p).2 (k.trans (map_pow ..)).symm)
  exact ⟨n, (Residue.eq_iff h.1 x n).1 (by rw [map_intCast, hn])⟩

theorem abs_le_inv_of_fixed (hp : v.p.Prime) (h : ∀ σ, v.IsFrob σ → σ a = a) (ha : v.abs a < 1) :
    v.abs a ≤ (v.p : ℝ)⁻¹ := by
  have := Fact.mk hp
  obtain ⟨ι, hι⟩ : ∃ ι : Qbar →+* PadicAlgCl v.p, ∀ x, v.abs x = ‖ι x‖ := by
    obtain ⟨e, he⟩ := AlgebraicPrime.exists_padic (v := v) rfl
    let i : Qbar →ₐ[ℚ] PadicAlgCl v.p := IsAlgClosed.lift
    obtain ⟨g, hg⟩ := exists_gal_comp ((algebraMap _ ℂ_[v.p]).comp i.toRingHom) e
    exact ⟨i.toRingHom.comp g, fun x => by rw [he, ← hg]; exact PadicComplex.norm_extends ..⟩
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[v.p]) (ι a)).2 fun γ => by
    obtain ⟨τ, hτ⟩ := exists_gal_comp ι ((γ : _ →+* _).comp ι)
    refine (hτ a).symm.trans (congrArg ι (Residue.fixed hp h fun x => ?_))
    rw [hι, hι, hτ]
    exact (spectralNorm_eq_of_equiv γ _).symm
  rw [hι, ← hb, norm_algebraMap'] at ha ⊢
  simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one b (-1)).2 (by simpa)

end ShtukaTheory.Abelian.Reference
