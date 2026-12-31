import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.PrincipleBLemmas

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Filter Topology

namespace PrincipleBLemmas
variable {g : ℕ}

theorem int_iff {v : HomologyBasisIndex g → ℚ_[2]} : ‖v‖ ≤ 1 ↔ ∀ i, v i ∈ PadicInt.subring 2 := pi_norm_le_iff_of_nonneg zero_le_one

theorem int_add {v w : HomologyBasisIndex g → ℚ_[2]} (h : ‖v‖ ≤ 1) (h' : ‖w‖ ≤ 1) : ‖v + w‖ ≤ 1 :=
  int_iff.2 fun i => add_mem (int_iff.1 h i) (int_iff.1 h' i)

theorem int_sub {v w : HomologyBasisIndex g → ℚ_[2]} (h : ‖v‖ ≤ 1) (h' : ‖w‖ ≤ 1) : ‖v - w‖ ≤ 1 :=
  int_iff.2 fun i => sub_mem (int_iff.1 h i) (int_iff.1 h' i)

theorem int_mulVec (u : GL (HomologyBasisIndex g) ℤ_[2]) {v : HomologyBasisIndex g → ℚ_[2]} (h : ‖v‖ ≤ 1) : ‖up u *ᵥ v‖ ≤ 1 :=
  int_iff.2 fun i => show ∑ k, (u.1 i k : ℚ_[2]) * v k ∈ PadicInt.subring 2 from sum_mem fun k _ => mul_mem (u.1 i k).2 (int_iff.1 h k)

theorem approx (u : GL (HomologyBasisIndex g) ℤ_[2]) (a : DyadicVector g) : ∃ b, ‖up u *ᵥ vec ℚ_[2] a - vec ℚ_[2] b‖ ≤ 1 := by
  refine ⟨(a.1, fun i => (PadicInt.appr (∑ k, u.1 i k * (a.2 k : ℤ_[2])) a.1 : ℕ)), int_iff.2 fun i => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec a.1 (∑ k, u.1 i k * (a.2 k : ℤ_[2])))
  have h := congrArg PadicInt.Coe.ringHom hc
  simp only [map_sub, map_sum, map_mul, map_pow, map_natCast, map_intCast] at h
  have e : (up u *ᵥ vec ℚ_[2] a - vec ℚ_[2] (a.1, fun i => (PadicInt.appr (∑ k, u.1 i k * (a.2 k : ℤ_[2])) a.1 : ℕ))) i = c := by
    simp only [Pi.sub_apply, mulVec, dotProduct, vec, map_apply, ← mul_div_assoc, ← Finset.sum_div, ← sub_div, Int.cast_natCast]
    rw [div_eq_iff (by simp), mul_comm]
    exact h
  rw [e]; exact c.2

theorem dyadic (n : ℤ) (m : ℕ) : (∃ k : ℤ, (n : ℚ) / 2 ^ m = k) ↔ ‖(n : ℚ_[2]) / 2 ^ m‖ ≤ 1 := by
  have e : ‖(2 : ℚ_[2]) ^ m‖ = ((2 : ℕ) : ℝ) ^ (-m : ℤ) := Padic.norm_p_pow (p := 2) m
  rw [norm_div, div_le_one (by simp), e, Padic.norm_int_le_pow_iff_dvd]
  refine exists_congr fun k => ?_
  rw [div_eq_iff (by simp), mul_comm]
  norm_cast

theorem vec_sub (R : Type) [Field R] [CharZero R] (a b : DyadicVector g) (i : HomologyBasisIndex g) :
    vec R a i - vec R b i = (a.2 i * 2 ^ b.1 - b.2 i * 2 ^ a.1 : ℤ) / 2 ^ (a.1 + b.1) := by
  simp only [vec]; push_cast; field_simp; ring

variable {Ω ι : Type} [Field Ω] {Q : DyadicVector g → ι → Ω}

theorem sharp_iff (h : Sharp Q) (a b : DyadicVector g) : Same (Q a) (Q b) ↔ ‖vec ℚ_[2] a - vec ℚ_[2] b‖ ≤ 1 := by
  rw [h, pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply, vec_sub, vec_sub, dyadic]

theorem acts_iff (h : Sharp Q) {σ : RingAut Ω} {u : GL (HomologyBasisIndex g) ℤ_[2]} (hu : Acts Q σ u) {a b : DyadicVector g} (hs : Same (σ ∘ Q a) (Q b)) :
    ‖up u *ᵥ vec ℚ_[2] a - vec ℚ_[2] b‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := approx u a
  simpa using int_add hc ((sharp_iff h c b).1 (trans (symm (hu a c hc)) hs))

theorem tendsto_of_le {M : ℕ → Mx g ℚ_[2]} {u : Mx g ℚ_[2]}
    (h : ∀ j k, ‖(u - M j) *ᵥ vec ℚ_[2] (j, Pi.single k 1)‖ ≤ 1) : Tendsto M atTop (𝓝 u) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h2 : ‖(2 : ℚ_[2])‖ < 1 := Padic.norm_p_lt_one (p := 2)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h2)
  have h1 := (pi_norm_le_iff_of_nonneg zero_le_one).1 (h j k) i
  have e : ((u - M j) *ᵥ vec ℚ_[2] (j, Pi.single k 1)) i = (u i k - M j i k) / 2 ^ j := by
    simp only [mulVec, dotProduct, vec]
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
    simp [div_eq_mul_inv]
  rwa [e, norm_div, div_le_one (by simp), norm_sub_rev, norm_pow] at h1

theorem intMat_vec (γ : Mx g ℤ) (j : ℕ) (a : HomologyBasisIndex g → ℤ) : intMat ℚ_[2] γ *ᵥ vec ℚ_[2] (j, a) = vec ℚ_[2] (j, γ *ᵥ a) := by
  funext i
  simp only [mulVec, dotProduct, vec, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]

theorem acts_unique (h : Sharp Q) {σ : RingAut Ω} {u v : GL (HomologyBasisIndex g) ℤ_[2]} (hu : Acts Q σ u) (hv : Acts Q σ v) : u = v := by
  have : Tendsto (fun _ : ℕ => up v) atTop (𝓝 (up u)) := tendsto_of_le fun j k => by
    obtain ⟨b, hb⟩ := approx v (j, Pi.single k 1)
    simpa [sub_mulVec] using int_sub (acts_iff h hu (hv _ _ hb)) hb
  have e := tendsto_nhds_unique this tendsto_const_nhds
  ext i k
  exact Subtype.ext (congrFun (congrFun e i) k)

theorem acts_one (h : Sharp Q) : Acts Q 1 1 := fun a b hab => by
  rw [up_one, one_mulVec] at hab
  exact (sharp_iff h a b).2 hab

theorem acts_mul {σ σ' : RingAut Ω} {u v : GL (HomologyBasisIndex g) ℤ_[2]} (hu : Acts Q σ u) (hv : Acts Q σ' v) : Acts Q (σ * σ') (u * v) := by
  intro a b hab
  obtain ⟨c, hc⟩ := approx v a
  refine trans (map σ.toRingHom (hv a c hc)) (hu c b ?_)
  have := int_sub hab (int_mulVec u hc)
  rwa [up_mul, mulVec_sub, mulVec_mulVec, sub_sub_sub_cancel_left] at this

theorem acts_inv {σ : RingAut Ω} {u : GL (HomologyBasisIndex g) ℤ_[2]} (hu : Acts Q σ u) : Acts Q σ⁻¹ u⁻¹ := by
  intro a b hab
  have := int_mulVec u hab
  rw [mulVec_sub, mulVec_mulVec, ← up_mul, mul_inv_cancel, up_one, one_mulVec, norm_sub_rev] at this
  refine (map_iff σ).1 ?_
  have e : σ ∘ (σ⁻¹ : RingAut Ω) ∘ Q a = Q a := funext fun i => σ.apply_symm_apply _
  rw [e]
  exact symm (hu b a this)

end PrincipleBLemmas
open PrincipleBLemmas

theorem stActs : StActs := by
  intro g Ω ι _ Q h
  refine ⟨?_, fun σ γ hγ => ?_, fun σ u f hu hf => ?_⟩
  · let G : Subgroup (RingAut Ω) :=
      { carrier := {σ | ∃ u, Acts Q σ u}
        one_mem' := ⟨1, acts_one h⟩
        mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, acts_mul a b⟩
        inv_mem' := fun ⟨_, a⟩ => ⟨_, acts_inv a⟩ }
    choose ρ hρ using fun σ : G => show ∃ u, Acts Q σ.1 u from σ.2
    refine ⟨G, MonoidHom.mk' ρ fun a b => acts_unique h (hρ _) (acts_mul (hρ a) (hρ b)), fun σ u => ⟨fun hu => ?_, ?_⟩⟩
    · exact ⟨⟨u, hu⟩, acts_unique h (hρ _) hu⟩
    · rintro ⟨hσ, rfl⟩
      exact hρ ⟨σ, hσ⟩
  · let u : GL (HomologyBasisIndex g) ℤ_[2] := Units.map (Int.castRingHom ℤ_[2]).mapMatrix.toMonoidHom
      ⟨γ.1, (γ⁻¹).1, congrArg Subtype.val (mul_inv_cancel γ), congrArg Subtype.val (inv_mul_cancel γ)⟩
    have e : up u = intMat ℚ_[2] γ.1 := by
      ext i k
      exact PadicInt.coe_intCast _
    refine ⟨u, fun ⟨j, a⟩ b hab => ?_, e⟩
    rw [e, intMat_vec] at hab
    exact trans (hγ j a) ((sharp_iff h _ _).2 hab)
  · classical
    choose γ h1 h2 using fun j => hf j (Finset.univ.image fun k => Pi.single k 1)
    have lim : Tendsto (fun j => intMat ℚ_[2] (γ j)) atTop (𝓝 (up u)) := tendsto_of_le fun j k => by
      rw [sub_mulVec, intMat_vec]
      exact acts_iff h hu (h2 j _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    have cl : IsClosed {m : Mx g ℚ_[2] | m * rat ℚ_[2] f = rat ℚ_[2] f * m} := isClosed_eq (by fun_prop) (by fun_prop)
    refine cl.mem_of_tendsto lim (.of_forall fun j => ?_)
    have := (h1 j).map (Rat.castHom ℚ_[2]).mapMatrix
    have e : (Rat.castHom ℚ_[2]).mapMatrix (intMat ℚ (γ j)) = intMat ℚ_[2] (γ j) := by
      ext i k; simp
    rw [e] at this
    exact this

end AbelianMotives.ClassicalResults₂.HalfTwist₂
