import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.Main

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  (η : Valuation 𝒞 x)

def inertia : Subgroup x.unif.group where
  carrier := {g | (∀ A : 𝓕.Fn.Sub Unit, red (η.embAt g A) = red (η.emb A)) ∧ ∀ X : η.Metric, (g • X).weight = x.unif.scale g * X.weight}
  one_mem' := by simp [η.embAt_apply, Action.one_apply]
  mul_mem' a b := ⟨fun A => by rw [η.embAt_comp, a.1]; exact b.1 A, fun X => by rw [mul_smul, a.2, b.2, map_mul, mul_assoc]⟩
  inv_mem' {g} a := ⟨fun A => by rw [η.embAt_apply, ← a.1, ← η.embAt_comp]; simp [η.embAt_apply, Action.one_apply], fun X => by
    conv_rhs => rw [← smul_inv_smul g X, a.2, ← mul_assoc, ← map_mul, inv_mul_cancel, _root_.map_one, one_mul]⟩

def calculus : Calculus x.unif η.Metric (C := Cone 𝒞.V.Cl) 𝒞.H :=
  { η.calculus with
    Enters δ X Y := ∀ g ∈ inertia η, (g • X).Enters δ (g • Y)
    enters_mono h l g m := (h g m).mono l
    transport a b c d := (η.calculus.transport a b c d).mono fun _ ⟨P, w, p, q, h⟩ => ⟨P, w, p, q, fun i =>
      let ⟨Y, v, y, k⟩ := h i
      ⟨Y, v, y, fun g => ⟨(k g).1, fun V m u _ => by simpa only [η.calculus_enters, mul_smul, smul_pow'] using (k (u * g)).2 V m⟩⟩⟩
    glue {X _ _ _ _ _} h l d := (Valuation.glue_all h.1 l d).mono fun m ⟨Y, e, k⟩ => ⟨Y, by
      show 𝒞.V.cls Y.base.1 = m • 𝒞.V.cls X.base.1
      rw [e, ← Nat.cast_smul_eq_nsmul ℝ]; exact Hodge.Variety.cls_pow X.base.good.finite m, fun g i => by
      constructor <;> intro w V u a <;> have := k (u * g) <;>
        simp only [mul_smul, a.2, ← mul_sub, ← h.2, map_mul, Unif.scale_of_mem i, mul_one, mul_le_mul_iff_right₀ (Unif.scale_pos u), smul_pow', smul_mul',
          mul_pow] at this ⊢
      exacts [this.1 w _, this.2 w _]⟩ }

variable {η}

theorem exists_stable (X : η.Metric) : ∃ Y, ∀ k ∈ x.unif.K, k • (X * Y) = X * Y := by
  classical
  have : CompactSpace x.unif.K := isCompact_iff_compactSpace.1 Unif.isCompact_K
  have := Subgroup.quotient_finite_of_isOpen (MulAction.stabilizer x.unif.K X) (X.isOpen_stabilizer.preimage continuous_subtype_val)
  have := @Fintype.ofFinite _ (.of_equiv _ (MulAction.orbitEquivQuotientStabilizer x.unif.K X).symm)
  obtain ⟨Y, e⟩ := Finset.dvd_prod_of_mem Subtype.val (Finset.mem_univ (⟨X, MulAction.mem_orbit_self X⟩ : MulAction.orbit x.unif.K X))
  refine ⟨Y, fun k m => ?_⟩
  rw [← e, Finset.smul_prod']
  exact Fintype.prod_equiv (MulAction.toPerm (⟨k, m⟩ : x.unif.K)) _ _ fun _ => rfl

theorem mem_inertia {g : x.unif.group} (a : g.1 0 1 = 0) (b : g.1 0 2 = 0) (h : ∀ A : 𝓕.Fn.Sub Unit, red (η.embAt g A) = red (η.emb A)) : g ∈ inertia η :=
  ⟨h, fun X => by simpa using X.isWeight.left g 1 a b⟩

theorem red_congr {g : x.unif.group} (a : g.1 0 1 = 0) (b : g.1 0 2 = 0) (o : x.order g = 0) {A A' : 𝓕.Fn.Sub Unit}
    (h : red (η.emb A) = red (η.emb A')) : red (η.embAt g A) = red (η.embAt g A') := by
  have k (C : 𝓕.Fn.Sub (Unit ⊕ Unit)) : rk ((red ((⊥ : η.Ω.Sub Unit).prod (η.emb (𝓕.act (x.pair g) C)))).map (Mat.comp (.fst + .snd) .snd)) =
      rk ((red ((⊥ : η.Ω.Sub Unit).prod (η.emb C))).map (Mat.comp (.fst + .snd) .snd)) := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_test_zero ..) (tendsto_test_zero ..) (eventually_mem_nhdsWithin.mono fun t p => ?_)
    simpa only [o, zpow_zero, one_mul, Lax.map_bot] using
      η.parabolic (x.val_pair g) (x.zpow_order g).symm a b t p (Mat.comp (.fst + .snd) .snd) (⊥ : η.L.Sub Unit) C
  have snd (X : η.Ω.Res.Sub Unit) (Y : η.Ω.Res.Sub (Unit ⊕ Unit)) : (X.prod Y).map .snd = Y := by simp
  have := k (𝓕.act (x.pair g)⁻¹ (A.prod A'))
  rw [← Action.mul_apply] at this
  simp only [inv_mul_cancel, Action.one_apply, Lax.map_prod, ← Lin.Sub.map_map, snd, ← Lin.Sub.sup_eq_map, h, sup_idem] at this
  have r := congrArg rk h
  simp only [Spec.rk_eq, Emb.rk_eq] at r this
  exact eq_of_le_of_rk_le (excess_eq_zero₂.1 (by simp [exc, η.embAt_apply, ← this])) (by simp [r])

variable (h : ∀ A : 𝓕.Fn.Sub Unit, red (η.emb (𝓕.act x.S A)) = red (η.emb A))
include h

theorem S_mem : x.unif.S ∈ inertia η := mem_inertia (by simp [Unif.val_S]) (by simp [Unif.val_S]) (by simpa [η.embAt_apply, x.pair_S])

theorem n_mem (a) : x.unif.n a ∈ inertia η := mem_inertia rfl rfl fun A => by
  have z : x.unif.val.1⁻¹ - 1 ≠ 0 := sub_ne_zero.2 fun e => (Unif.one_lt_prime (p := x.p)).ne' (by simpa [x.unif.norm_val] using congrArg norm e)
  let u := x.unif.special !![1, 0, 0; a.1.1 / (x.unif.val.1⁻¹ - 1), 1, 0; a.2.1 / (x.unif.val.1⁻¹ - 1), 0, 1]
  have e : u * x.unif.S = x.unif.S * x.unif.n a * u := by
    ext i j; simp only [u, Subgroup.coe_mul, Units.val_mul, Unif.n_eq, Unif.val_special, Unif.val_S]
    generalize x.unif.val.1⁻¹ = t at z
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
  have := red_congr (g := u) rfl rfl (x.order_eq (by ext; simp [u, Matrix.det_fin_three])) ((S_mem h).1 (𝓕.act (x.pair u⁻¹)⁻¹ A))
  rw [← η.embAt_comp, ← η.embAt_comp, ← η.embAt_comp, e, mul_inv_cancel_right, mul_inv_cancel, η.embAt_comp, (S_mem h).1] at this
  exact this.trans ((inertia η).one_mem.1 A)

end
end SteinbergRankThree.Frobenius.Radius
