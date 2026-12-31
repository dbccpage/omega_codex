import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.PrincipalUnitRoots

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

namespace CocycleAux

open IsUltrametricDist

theorem add_le {A : Type} [NormedCommRing A] [IsUltrametricDist A] {x y : A} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖x + y‖ ≤ M :=
  (norm_add_le_max x y).trans (max_le hx hy)

theorem mul_le {A : Type} [NormedCommRing A] {x y : A} {M M' : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M') : ‖x * y‖ ≤ M * M' :=
  (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem norm_p : ‖(p : ℂ_[p])‖ = 𝐪 := by
  rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
  exact (PadicAlgCl.norm_extends p (p : ℚ_[p])).trans Padic.norm_p

omit [IsDomain A] in
theorem norm_val_add (x y : ZMod p) : ‖((x + y).val : A) - (x.val : A) - (y.val : A)‖ ≤ ‖piC p‖ := by
  have e : (x.val : A) + (y.val : A) = ((x + y).val : A) + (p : A) * (((x.val + y.val) / p : ℕ) : A) := by
    rw [ZMod.val_add, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Nat.mod_add_div]
  have e' : ((x + y).val : A) - (x.val : A) - (y.val : A) = -((p : A) * (((x.val + y.val) / p : ℕ) : A)) := by
    linear_combination -e
  have hp : ‖(p : A)‖ ≤ ‖piC p‖ := by
    rw [← map_natCast (algebraMap ℂ_[p] A) p, norm_algebraMap', norm_p]
    exact le_norm_padicPi
  rw [e', norm_neg]
  simpa using mul_le hp (norm_natCast_le_one A _)

variable {Γ : Type} [Group Γ] {N : Subgroup Γ}

theorem exists_extension (ν : N →* Multiplicative (ZMod p)) : ∃ j : Γ → ZMod p, ∀ (σ : Γ) (n : N), j (σ * n) = j σ + (ν n).toAdd := by
  have mem (σ : Γ) : (σ : Γ ⧸ N).out⁻¹ * σ ∈ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  refine ⟨fun σ => (ν ⟨_, mem σ⟩).toAdd, fun σ n => ?_⟩
  rw [← toAdd_mul, ← map_mul]
  refine congrArg (fun m => (ν m).toAdd) (Subtype.ext ?_)
  simp [mul_assoc]

theorem exists_out_smul (σ : Γ) (θ : Γ ⧸ N) : ∃ n : N, (σ • θ).out = σ * θ.out * n := by
  rw [← MulAction.Quotient.mk_smul_out]
  exact QuotientGroup.mk_out_eq_mul N _

theorem norm_wp_step {w x y : A} {s : ℝ} (k : ℕ) (one : 1 ≤ s) (hw : ‖w‖ ≤ s) (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s)
    (h : ‖w - (x + y + k)‖ ≤ ‖piC p‖ * s) : ‖wp p w - wp p x - wp p y‖ ≤ ‖piC p‖ * s ^ p := by
  have hk : ‖(k : A)‖ ≤ s := (norm_natCast_le_one A k).trans one
  have hxy := add_le hx hy
  have s0 : 0 ≤ s := zero_le_one.trans one
  have h1 : ‖wp p w - wp p (x + y + k)‖ ≤ ‖piC p‖ * s ^ p := by
    refine (norm_wp_sub_wp one hw (add_le hxy hk)).trans ((mul_le_mul_of_nonneg_left h (pow_nonneg s0 _)).trans_eq ?_)
    rw [mul_left_comm, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have h2 := norm_wp_add (p := p) one hxy hk
  have h3 := norm_wp_add (p := p) one hx hy
  have h4 : ‖wp p (k : A)‖ ≤ ‖piC p‖ * s ^ p := by
    have := norm_wp_intCast (p := p) (A := A) (k : ℤ)
    rw [Int.cast_natCast] at this
    exact this.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ one))
  have := add_le (add_le h1 h2) (add_le h3 h4)
  convert this using 2
  ring

end CocycleAux

namespace Cover

theorem IsLevel.exists_central {𝒞 : Cover p A G} {N : Subgroup 𝒞.H} (h : 𝒞.IsLevel N) (ne : N ≠ ⊤) :
    ∃ (N' : Subgroup 𝒞.H) (ν : N' →* Multiplicative (ZMod p)), N'.Normal ∧ N ≤ N' ∧ N'.index < N.index ∧ Function.Surjective ν ∧
      (∀ n : N', ν n = 1 ↔ (n : 𝒞.H) ∈ N) ∧ ∀ (σ : 𝒞.H) (n n' : N'), (n' : 𝒞.H) = σ * n * σ⁻¹ → ν n' = ν n := by
  have := h.normal
  have := h.finite
  have pg : IsPGroup p (𝒞.H ⧸ N) := fun q => by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := h.pow σ
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
  have : Nontrivial (𝒞.H ⧸ N) := QuotientGroup.nontrivial_iff.2 ne
  obtain ⟨k, k0, hk⟩ := (pg.to_subgroup (Subgroup.center _)).nontrivial_iff_card.1 pg.center_nontrivial
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center (𝒞.H ⧸ N)) p (hk ▸ dvd_pow_self p k0.ne')
  have le : Subgroup.zpowers (z : 𝒞.H ⧸ N) ≤ Subgroup.center _ := Subgroup.zpowers_le.2 z.2
  have card : Nat.card (Subgroup.zpowers (z : 𝒞.H ⧸ N)) = p := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]
  let e : Subgroup.zpowers (z : 𝒞.H ⧸ N) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq card (by simp)
  have conj (σ : 𝒞.H ⧸ N) (n : 𝒞.H ⧸ N) (hn : n ∈ Subgroup.zpowers (z : 𝒞.H ⧸ N)) : σ * n * σ⁻¹ = n := by
    rw [Subgroup.mem_center_iff.1 (le hn) σ, mul_inv_cancel_right]
  have normal : (Subgroup.zpowers (z : 𝒞.H ⧸ N)).Normal := ⟨fun n hn σ => by rw [conj σ n hn]; exact hn⟩
  have sub : N ≤ (Subgroup.zpowers (z : 𝒞.H ⧸ N)).comap (QuotientGroup.mk' N) := fun n hn => by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).2 hn]
    exact one_mem _
  refine ⟨(Subgroup.zpowers (z : 𝒞.H ⧸ N)).comap (QuotientGroup.mk' N),
    e.toMonoidHom.comp ((QuotientGroup.mk' N).subgroupComap _), normal.comap _, sub, Subgroup.index_strictAnti (lt_of_le_of_ne sub fun eq => ?_),
    e.surjective.comp (MonoidHom.subgroupComap_surjective_of_surjective _ _ (QuotientGroup.mk'_surjective N)), fun n => ?_, fun σ n n' hn => ?_⟩
  · obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (z : 𝒞.H ⧸ N)
    have mem : σ ∈ (Subgroup.zpowers (z : 𝒞.H ⧸ N)).comap (QuotientGroup.mk' N) := by
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, hσ]
      exact Subgroup.mem_zpowers _
    have one : z = 1 := Subtype.ext (hσ.symm.trans ((QuotientGroup.eq_one_iff σ).2 (eq.ge mem)))
    rw [one, orderOf_one] at hz
    exact (Fact.out : p.Prime).one_lt.ne hz
  · exact (map_eq_one_iff e e.injective).trans (Subtype.ext_iff.trans (QuotientGroup.eq_one_iff _))
  · refine congrArg e (Subtype.ext ?_)
    change QuotientGroup.mk' N n' = QuotientGroup.mk' N n
    rw [hn, map_mul, map_mul, map_inv]
    exact conj _ _ n.2

theorem exists_cocycle {N' : Subgroup 𝒞.H} (level : 𝒞.IsLevel N') (ν : N' →* Multiplicative (ZMod p))
    (central : ∀ (σ : 𝒞.H) (n n' : N'), (n' : 𝒞.H) = σ * n * σ⁻¹ → ν n' = ν n) {a : A} {s : ℝ} (one : 1 ≤ s) (le : ‖a‖ ≤ s)
    (fixed : ∀ n ∈ N', n • a = a) (trace : ∑ᶠ θ : 𝒞.H ⧸ N', θ.out • a = 1) :
    ∃ (b : 𝒞.H → A) (f : A), (∀ σ, ‖b σ‖ ≤ s) ∧ (∀ σ σ', ‖b (σ * σ') - b σ - σ • b σ'‖ ≤ ‖piC p‖ * s) ∧
      (∀ n : N', ‖b n - ((ν n).toAdd.val : A)‖ ≤ ‖piC p‖ * s) ∧ ‖f‖ ≤ s ^ (p + 1) ∧ (∀ n ∈ N', n • f = f) ∧
      ∀ σ : 𝒞.H, ‖σ • f - f - wp p (b σ)‖ ≤ ‖piC p‖ * s ^ (p + 1) := by
  have normal := level.normal
  have := level.finite
  have := Fintype.ofFinite (𝒞.H ⧸ N')
  have s0 : 0 ≤ s := zero_le_one.trans one
  have π0 : 0 ≤ ‖piC p‖ := norm_nonneg _
  rw [finsum_eq_sum_of_fintype] at trace
  obtain ⟨j, hj⟩ := CocycleAux.exists_extension ν
  have nrm (σ : 𝒞.H) (x : A) : ‖σ • x‖ = ‖x‖ := 𝒞.norm_smul σ x
  have nat (σ : 𝒞.H) (k : ℕ) : σ • (k : A) = k := map_natCast (MulSemiringAction.toRingHom 𝒞.H A σ) k
  have wp_smul (σ : 𝒞.H) (x : A) : σ • wp p x = wp p (σ • x) := 𝒞.smul_wp σ.2.1 x
  have fix (n : 𝒞.H) (hn : n ∈ N') (σ : 𝒞.H) : n • σ • a = σ • a := by
    conv_rhs => rw [← fixed _ (normal.conj_mem' n hn σ)]
    simp [smul_smul, mul_assoc]
  have out (σ : 𝒞.H) (θ : 𝒞.H ⧸ N') : (σ • θ).out • a = σ • θ.out • a := by
    obtain ⟨n, hn⟩ := CocycleAux.exists_out_smul σ θ
    rw [hn, mul_smul, mul_smul, fixed _ n.2]
  obtain ⟨b, hb⟩ : ∃ b : 𝒞.H → A, ∀ σ, b σ = ∑ θ : 𝒞.H ⧸ N', ((j (σ * θ.out) - j θ.out).val : A) * σ • θ.out • a := ⟨_, fun _ => rfl⟩
  have na (σ τ : 𝒞.H) : ‖σ • τ • a‖ ≤ s := by rw [nrm, nrm]; exact le
  have nb (σ : 𝒞.H) : ‖b σ‖ ≤ s := by
    rw [hb]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg s0 fun θ _ => ?_
    exact (CocycleAux.mul_le (IsUltrametricDist.norm_natCast_le_one A _) (na σ θ.out)).trans_eq (one_mul s)
  have cocycle (σ σ' : 𝒞.H) : ‖b (σ * σ') - b σ - σ • b σ'‖ ≤ ‖piC p‖ * s := by
    rw [hb σ, ← Equiv.sum_comp (MulAction.toPerm σ' : Equiv.Perm (𝒞.H ⧸ N')), hb, hb, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg π0 s0) fun θ _ => ?_
    obtain ⟨n, hn⟩ := CocycleAux.exists_out_smul σ' θ
    have e : j (σ * σ' * θ.out) - j θ.out = (j (σ * (σ' • θ).out) - j (σ' • θ).out) + (j (σ' * θ.out) - j θ.out) := by
      rw [hn, ← mul_assoc, ← mul_assoc, hj, hj]
      ring
    rw [MulAction.toPerm_apply, out, smul_mul', nat, mul_smul, ← sub_mul, ← sub_mul, e]
    exact CocycleAux.mul_le (CocycleAux.norm_val_add _ _) ((nrm _ _).trans_le (na _ _))
  have onN (n : N') : b n = ((ν n).toAdd.val : A) := by
    rw [hb, ← mul_one ((ν n).toAdd.val : A), ← trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    have e := hj θ.out ⟨_, normal.conj_mem' n n.2 θ.out⟩
    rw [central θ.out⁻¹ n _ (by simp)] at e
    simp only [← mul_assoc, mul_inv_cancel, one_mul] at e
    rw [e, add_sub_cancel_left, fix _ n.2]
  have fixb (n : 𝒞.H) (hn : n ∈ N') (σ : 𝒞.H) : n • b σ = b σ := by
    rw [hb, Finset.smul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [smul_mul', nat, ← mul_smul σ, fix n hn]
  refine ⟨b, -∑ θ : 𝒞.H ⧸ N', wp p (b θ.out) * θ.out • a, nb, cocycle, fun n => ?_, ?_, fun n hn => ?_, fun σ => ?_⟩
  · rw [onN, sub_self, norm_zero]
    exact mul_nonneg π0 s0
  · rw [norm_neg, pow_succ]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (pow_nonneg s0 _) s0) fun θ _ =>
      CocycleAux.mul_le (norm_wp_le one (nb _)) ((nrm _ _).trans_le le)
  · rw [smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [smul_mul', wp_smul, fixb n hn, fix n hn]
  · have tr : wp p (b σ) = ∑ θ : 𝒞.H ⧸ N', wp p (b σ) * σ • θ.out • a := by
      rw [← Finset.mul_sum, ← Finset.smul_sum, trace, smul_one, mul_one]
    have re : ∑ θ : 𝒞.H ⧸ N', wp p (b θ.out) * θ.out • a = ∑ θ : 𝒞.H ⧸ N', wp p (b (σ • θ).out) * σ • θ.out • a := by
      rw [← Equiv.sum_comp (MulAction.toPerm σ : Equiv.Perm (𝒞.H ⧸ N'))]
      exact Finset.sum_congr rfl fun θ _ => by rw [MulAction.toPerm_apply, out]
    rw [smul_neg, Finset.smul_sum, re, tr, sub_neg_eq_add, neg_add_eq_sub, sub_right_comm, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, pow_succ, ← mul_assoc]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (mul_nonneg π0 (pow_nonneg s0 _)) s0) fun θ _ => ?_
    rw [smul_mul', wp_smul, ← sub_mul, ← sub_mul]
    refine CocycleAux.mul_le ?_ (na _ _)
    obtain ⟨n, hn⟩ := CocycleAux.exists_out_smul σ θ
    refine CocycleAux.norm_wp_step (ν n).toAdd.val one (nb _) (nb _) ((nrm _ _).trans_le (nb _)) ?_
    have h1 := cocycle (σ * θ.out) n
    rw [onN, nat, ← hn] at h1
    have := CocycleAux.add_le h1 (cocycle σ θ.out)
    convert this using 2
    ring

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
