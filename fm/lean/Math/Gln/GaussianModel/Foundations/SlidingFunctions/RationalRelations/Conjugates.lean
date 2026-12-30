import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.RationalCentralElements
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Systems Filter Topology Matrix Function Set

theorem mem_bot_of_fixed {z : ℂ} (i : IsIntegral ℚ z) (h : ∀ τ : ℂ ≃+* ℂ, τ z = z) : z ∈ (⊥ : IntermediateField ℚ ℂ) := by
  by_contra n
  obtain ⟨y, ne, c⟩ := (notMem_iff_exists_ne_and_isConjRoot (minpoly.irreducible i).separable (IsAlgClosed.splits _)).1 n
  obtain ⟨τ, e⟩ := exists_automorphism_root ((isConjRoot_iff_mem_minpoly_aroots i).1 c)
  exact ne (h τ ▸ e)

theorem fixed_of_mem_bot {z : ℂ} (h : z ∈ (⊥ : IntermediateField ℚ ℂ)) (τ : ℂ ≃+* ℂ) : τ z = z := by obtain ⟨q, rfl⟩ := h; exact map_ratCast τ q

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {M : Coefs ℓ} {τ τ' : ℂ ≃+* ℂ}
  {u v w : MotiveIndex S ι}

theorem conjugates_iff : S.Conjugates ι τ u v ↔ ∀ σ, S.FrobPow σ → τ (tr S ι σ u) = tr S ι σ v := by
  simp only [tr, map_mul, map_natCast]; exact ⟨fun h _ => h.2, fun h => ⟨v.mem, h _⟩⟩

theorem conjugates_refl (u : MotiveIndex S ι) : S.Conjugates ι 1 u u := conjugates_iff.2 fun _ _ => rfl

theorem conjugates_symm (h : S.Conjugates ι τ u v) : S.Conjugates ι τ.symm v u :=
  conjugates_iff.2 fun σ f => by simp [← conjugates_iff.1 h σ f]

theorem conjugates_trans (h : S.Conjugates ι τ u v) (h' : S.Conjugates ι τ' v w) : S.Conjugates ι (τ.trans τ') u w :=
  conjugates_iff.2 fun σ f => by simp [conjugates_iff.1 h σ f, conjugates_iff.1 h' σ f]

def idem (u : MotiveIndex S ι) : MotiveIndex S ι → ℂ := indicator {v | ∃ τ, S.Conjugates ι τ u v.1} 1

theorem isIntegral_idem (u v : MotiveIndex S ι) : IsIntegral ℤ (idem u v) := by
  classical
  rw [idem, indicator_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]

variable [Calculus]

theorem eq_of_proportional {z : ℂ} (h : ∀ p σ, S.Good p → IsFrobMod p σ → tr S ι σ u = z * tr S ι σ v) : u = v := by
  classical
  by_contra n
  simpa [n] using congrFun (ext_tr (a := Pi.single u 1) (a' := Pi.single v z) (by simpa)) u

variable [IntegerFacts] [Rationality ℓ]

variable (S ι) in
theorem exists_perm (τ : ℂ ≃+* ℂ) : ∃ π : Equiv.Perm (MotiveIndex S ι), ∀ u : MotiveIndex S ι, S.Conjugates ι τ u (π u) := by
  have (u : MotiveIndex S ι) : ∃ v, ∀ a ∈ rat S ι, a v = τ (a u) := by
    let ψ := (basis S ι).constr ℂ fun j => τ (basis S ι j u)
    have e {a} (h : a ∈ rat S ι) : ψ a = τ (a u) := by
      conv_rhs => rw [← (basis S ι).sum_repr a, Finset.sum_apply, map_sum]
      simp [ψ, fixed_of_mem_bot (repr_mem h _)]
    obtain ⟨v, h⟩ := (AlgHom.ofLinearMap ψ ((e one_mem_rat).trans τ.map_one) ((LinearMap.map_mul_iff ψ).2 (LinearMap.ext_basis (basis S ι) (basis S ι)
      fun i j => by simp [e (basis_mem _), e (mul_mem_rat (basis_mem i) (basis_mem j))]))).eq_piEvalAlgHom
    exact ⟨v, fun a m => congr($h a).symm.trans (e m)⟩
  choose π h using this
  classical
  have inj : Injective π := fun u v e => by
    have := (basis S ι).ext (f₁ := .proj (R := ℂ) u) (f₂ := .proj v) fun j => τ.injective (by simp [← h _ _ (basis_mem j), e])
    by_contra n
    simpa [n] using congr($this (Pi.single v 1))
  refine ⟨.ofBijective π inj.bijective_of_finite, fun u => conjugates_iff.2 fun σ f => ?_⟩
  have := (basis S ι).ext (f₁ := ∑ u, τ (tr S ι σ u) • LinearMap.proj (R := ℂ) (π u)) (f₂ := (dotProductBilin ℂ ℂ).flip (tr S ι σ)) fun j =>
    .trans (by simp [dotProduct, h _ _ (basis_mem j), mul_comm]) (fixed_of_mem_bot (basis_mem j σ f) τ)
  have := congr($this (Pi.single (π u) 1))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_apply, inj.eq_iff] at this
  simpa using this

theorem idem_mem (u : MotiveIndex S ι) : idem u ∈ rat S ι := fun σ f =>
  mem_bot_of_fixed (.sum _ fun v _ => ((isIntegral_idem u v).mul (isIntegral_tr f v)).tower_top) fun τ => by
    classical
    obtain ⟨π, h⟩ := exists_perm S ι τ
    refine (map_sum ..).trans (Fintype.sum_equiv π _ _ fun v => ?_)
    have : (∃ τ, S.Conjugates ι τ u (π v)) ↔ ∃ τ, S.Conjugates ι τ u v :=
      ⟨fun ⟨_, c⟩ => ⟨_, conjugates_trans c (conjugates_symm (h v))⟩, fun ⟨_, c⟩ => ⟨_, conjugates_trans c (h v)⟩⟩
    rw [map_mul, conjugates_iff.1 (h v) σ f]
    simp [idem, indicator_apply, this]

theorem Typed.spans {𝔠 : M.TypeIndex → (GalQ → ℂ) → ℂ} (t : Typed M fun i (u : MotiveIndex S ι) => 𝔠 i u)
    (h : ∀ i, (𝔠 i ·.1) ∈ rat S ι ∧ ∀ u : MotiveIndex S ι, IsIntegral ℤ (𝔠 i u)) (u : MotiveIndex S ι) : S.Spans ι M 𝔠 u := by
  classical
  have (j : MotiveIndex S ι) : ∃ (n : ℕ) (x : Fin M.s → ℤ_[ℓ]), n ≠ 0 ∧ BelongsToCentralElement₂ 0 (x ·) (n • (idem u * basis S ι j)) ∧ M.IntClass S x := by
    have r := mul_mem_rat (idem_mem u) (basis_mem j)
    obtain ⟨d, d0, int⟩ := exists_denominator r
    obtain ⟨y, is⟩ := exists_is t.of (repr_mem (nsmul_mem r d))
    obtain ⟨n, x, n0, e⟩ := exists_multiple y
    replace is := e ▸ is.nsmul n
    exact ⟨n * d, x, mul_ne_zero n0 d0, by rwa [mul_smul], intClass t.of (t.acts is) (fun i => mul_mem_rat (h i).1 (nsmul_mem (nsmul_mem r d) n))
      fun i u => ((h i).2 u).mul ((int u).nsmul n)⟩
  choose n x n0 is int using this
  let e := (Fintype.equivFin (MotiveIndex S ι)).symm
  let a := (basis S ι).repr (Pi.single u (mult k.fixingSubgroup (S.char ι) u : ℂ)⁻¹)
  refine ⟨_, x ∘ e, fun j => a (e j) / n (e j), fun i σ => ?_, fun j => ⟨int _,
    Subtype.val.extend (fun v : MotiveIndex S ι => (n (e j) • (idem u * basis S ι (e j))) v * mult k.fixingSubgroup (S.char ι) v) 0, fun v z => ?_, fun i σ => ?_⟩⟩
  · calc _ = ((𝔠 i ·.1) * idem u * ∑ j, a j • basis S ι j) ⬝ᵥ tr S ι σ := by
          rw [(basis S ι).sum_repr, ← Pi.single_mul_right, single_dotProduct, Pi.mul_apply, idem, indicator_of_mem (by exact ⟨_, conjugates_refl u⟩)]
          simp only [tr, mul_assoc, inv_mul_cancel_left₀ u.mult_ne, Pi.one_apply, mul_one]
      _ = _ := by
          rw [Finset.mul_sum, sum_dotProduct, ← e.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Function.comp, ← fn_coe, t.acts (is _), mul_smul_comm, mul_smul_comm, smul_dotProduct, smul_dotProduct, mul_assoc]
          simp [← mul_assoc, n0]
  · contrapose! z
    rw [extend_def]; split_ifs with m; swap; rfl
    simp only [Pi.smul_apply, Pi.mul_apply, idem]
    rw [indicator_of_notMem (by simpa only [mem_ofPred, m.choose_spec, not_exists] using z), zero_mul, smul_zero, zero_mul]
  · rw [Function.comp, ← fn_coe, t.acts (is _), ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun v _ => by rw [Subtype.val_injective.extend_apply, tr, Pi.mul_apply]; ring

theorem exists_orbit (u : MotiveIndex S ι) : ∃ S' : System k ℓ, (∀ p, S.Good p → S'.Good p) ∧
    ∀ v, v ∈ pieces k.fixingSubgroup (S'.char ι) ↔ ∃ τ, S.Conjugates ι τ u v := by
  classical
  obtain ⟨C, h⟩ := exists_int (idem_mem u) (isIntegral_idem u)
  let P := {v ∈ parts k.fixingSubgroup (S.char ι) | ∃ τ, S.Conjugates ι τ u v}
  have e (σ) : ∑ v ∈ P, mult k.fixingSubgroup (S.char ι) v * v σ = idem u ⬝ᵥ tr S ι σ := by
    rw [Finset.sum_filter, ← Finset.sum_coe_sort]; simp [idem, indicator_apply, dotProduct, tr]
  obtain ⟨S', c⟩ := (Operations.part (S.isSystem ι) P C <| (usual_of_eventually (Links.eventually_good (S := S))).mono fun p g σ f =>
    (h g f.mod 1).imp fun n ⟨a, b⟩ => ⟨by rw [e, ← a, pow_one], mod_cast (b one_pos).trans_eq (pow_one _)⟩).exists_system rfl
  refine ⟨S', fun p g => Links.good_iff.2 ⟨g.inertia_le, g.prime, g.ne, ?_⟩, fun v => ?_⟩
  · rw [← S'.kernel_char ι, show S'.char ι = (idem u ⬝ᵥ tr S ι ·) by ext; simp [c, ← e]]
    exact ((g.isGood ι).of_mem_translates (mem_inf _).1).le
  · rw [c, pieces_part, Multiset.mem_filter, Finset.mem_filter, mem_parts]
    exact ⟨(·.2.2), fun ⟨τ, c⟩ => ⟨c.1, c.1, τ, c⟩⟩

theorem exists_conjugate (τ) {u} (m : u ∈ pieces k.fixingSubgroup (S.char ι)) : ∃ v, S.Conjugates ι τ u v :=
  ⟨_, (exists_perm S ι τ).choose_spec ⟨u, mem_parts.2 m⟩⟩

instance : CanLift (GalQ → ℂ) (MotiveIndex S ι) (↑) (· ∈ pieces k.fixingSubgroup (S.char ι)) := ⟨fun u m => ⟨⟨u, mem_parts.2 m⟩, rfl⟩⟩

variable (S ι) in
theorem hasRelations : S.HasRelations ι where
  frobPow g f := have g := System.goodAt_iff.1 g
    have ⟨τ, s, m⟩ := Ideals.isFrobAt_exists_pow f g.inertia_le
    ⟨_, τ, _, g, s.1.mod, m⟩
  spans o t u m := Typed.spans (typed_one o t) (fun _ => ⟨one_mem_rat, fun _ => isIntegral_one⟩) ⟨u, mem_parts.2 m⟩
  field := by
    classical
    choose p F g f r using basis_spec (S := S) (ι := ι)
    let E := IntermediateField.adjoin ℚ (range fun i : MotiveIndex S ι × MotiveIndex S ι => tr S ι (F i.1) i.2)
    have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (forall_mem_range.2 fun _ => (isIntegral_tr ((g _).frobPow (f _)) _).tower_top)
    refine ⟨E.toSubfield, ({} : NumberField E), fun u m σ h => ?_⟩
    obtain ⟨a, e⟩ := mem_span_parts.1 (Submodule.subset_span (mem_parts.2 m))
    rw [e, ← (basis S ι).sum_repr a, sum_dotProduct]
    refine sum_mem fun j _ => ?_
    rw [smul_dotProduct, r]
    refine E.mul_mem ?_ (bot_le (a := E) (basis_mem j σ h))
    lift u to MotiveIndex S ι using m
    rw [← e, ← inv_mul_cancel_left₀ u.mult_ne (u.1 _)]
    exact mul_mem (inv_mem (natCast_mem ..)) (IntermediateField.subset_adjoin _ _ ⟨(j, u), rfl⟩)
  conjugates τ _ := exists_conjugate τ
  eigen {τ u v σ} z m c f h := by
    have : mult k.fixingSubgroup (S.char ι) v • Systems.eigen v σ = mult k.fixingSubgroup (S.char ι) u • (Systems.eigen u σ).map τ :=
      Arithmetic.eq_of_power_sums fun j => by
        simpa [(isIrr_of_mem m).isChar.apply_pow h, (isIrr_of_mem c.1).isChar.apply_pow h, map_multiset_sum, Multiset.map_nsmul, Multiset.sum_nsmul]
          using (c.2 (f.pow j)).symm
    simpa [(mult_pos.2 m).ne', (mult_pos.2 c.1).ne'] using congr(τ z ∈ $this)
  power {τ u} j m c := by
    lift u to MotiveIndex S ι using m
    let v : MotiveIndex S ι := ⟨_, mem_parts.2 c.1⟩
    refine congrArg Subtype.val (eq_of_proportional (v := v) (z := 1) fun p σ g f => τ.injective ?_)
    rw [(conjugates_iff (v := v)).1 c σ (g.frobPow f)]
    by_cases h : σ ∈ k.fixingSubgroup <;> simp [-IntermediateField.mem_fixingSubgroup_iff, tr, v, h, Operations.cyclo_frob g.prime g.ne f]
  orbit u m := by
    lift u to MotiveIndex S ι using m
    obtain ⟨S', good, mem⟩ := exists_orbit u
    refine ⟨S', good, (mem _).2 ⟨_, conjugates_refl u⟩, mem, fun v m v' m' => ?_⟩
    obtain ⟨τ, c⟩ := (mem v).1 m
    obtain ⟨τ', c'⟩ := (mem v').1 m'
    obtain ⟨w, d⟩ := exists_conjugate (τ.symm.trans τ') m
    lift v to MotiveIndex S ι using c.1
    lift v' to MotiveIndex S ι using c'.1
    lift w to MotiveIndex S ι using ((mem w).1 d.1).choose_spec.1
    suffices v' = w from ⟨_, this ▸ d⟩
    let n (S : System k ℓ) (u) : ℂ := mult k.fixingSubgroup (S.char ι) u
    refine eq_of_proportional (z := n S v * n S' w / (n S' v * n S w)) fun p σ g f => ?_
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.2 (mult_pos.2 m).ne') w.mult_ne), tr, tr,
      ← (conjugates_trans (conjugates_symm c) c').2 (g.frobPow f)]
    linear_combination n S v * n S w * d.2 ((good p g).frobPow f)
  separate o := by
    classical
    obtain ⟨⟨a, r⟩, inj⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i : {i : MotiveIndex S ι × MotiveIndex S ι // i.1 ≠ i.2} =>
      (LinearMap.eqLocus (.proj (R := ℚ) (φ := fun _ => ℂ) i.1.1) (.proj i.1.2)).comap (rat S ι).subtype) fun ⟨⟨u, v⟩, n⟩ e => by
        have := (basis S ι).ext (f₁ := .proj (R := ℂ) u) (f₂ := .proj v) fun j => e.ge (x := ⟨_, basis_mem j⟩) trivial
        simpa [show u ≠ v from n] using congr($this (Pi.single v 1))
    obtain ⟨M, 𝔠, t, s, le, one, h, i, q, rfl⟩ := exists_typed o r
    refine ⟨M, t.of, t.integral, s, le, fun i => Subtype.val.extend (𝔠 i) 1, by simp [one, Function.extend_one], fun u m =>
      Typed.spans (by simpa only [Subtype.val_injective.extend_apply]) (by simpa only [Subtype.val_injective.extend_apply]) ⟨u, mem_parts.2 m⟩,
      i, fun u m v m' e => ?_⟩
    lift u to MotiveIndex S ι using m
    lift v to MotiveIndex S ι using m'
    simp only [Subtype.val_injective.extend_apply] at e
    exact congrArg _ (by_contra fun n => inj ⟨(u, v), n⟩ (congrArg (q • ·) e))

end GaussianFoundations.SlidingFunctions.Relations
