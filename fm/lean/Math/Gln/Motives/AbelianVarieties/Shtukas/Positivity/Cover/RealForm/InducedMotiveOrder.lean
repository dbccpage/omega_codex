import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RealForm.PureMotive

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Positive.Realise
open Filter Weights.Rep
open Weights.Statement (IsFrobenius)

theorem exists_dagger {R O Γ : Type} [CommRing R] [Ring O] [Algebra R O] [Group Γ] {ρ : Γ →* O} {tr : O →ₗ[R] R} (c : Γ →* R)
    (t : IsTrace tr) (span : Submodule.span R (.range ρ) = ⊤) (dual : ∀ g, tr (ρ g) = c g * tr (ρ g⁻¹)) :
    ∃ d : O →ₗ[R] O, (∀ x, d (d x) = x) ∧ (∀ x y, d (x * y) = d y * d x) ∧ (∀ x, tr (d x) = tr x) ∧
      ∀ g, ρ g * d (ρ g) = c g • 1 := by
  have ind {P : O → Prop} (a : ∀ g, P (ρ g)) (b : ∀ (r : R) x y, P x → P y → P (r • x + y)) (x) : P x := by
    have z : P 0 := by simpa using b (-1) _ _ (a 1) (a 1)
    induction (span ▸ Submodule.mem_top : x ∈ Submodule.span R (.range ρ)) using Submodule.span_induction with
    | mem x h => exact h.elim fun g e => e ▸ a g
    | zero => exact z
    | add x y _ _ h k => simpa using b 1 x y h k
    | smul r x _ h => simpa using b r x 0 h z
  have sep {x y : O} (h : ∀ g, tr (x * ρ g) = tr (y * ρ g)) : x = y :=
    sub_eq_zero.1 (t.nondeg _ (ind (by simp [sub_mul, h]) fun r a b h k => by simp [mul_add, h, k]))
  have base (h g) : tr ((c h • ρ h⁻¹) * ρ g) = c g * tr (ρ h * ρ g⁻¹) := by
    rw [smul_mul_assoc, map_smul, ← map_mul, dual, smul_eq_mul, ← mul_assoc, ← map_mul, t.comm]
    simp
  choose d hd using ind (P := fun x => ∃ y, ∀ g, tr (y * ρ g) = c g * tr (x * ρ g⁻¹)) (fun h => ⟨_, base h⟩)
    fun r x y ⟨a, h⟩ ⟨b, k⟩ => ⟨r • a + b, fun g => by simp [add_mul, h, k]; ring⟩
  have add (x y) : d (x + y) = d x + d y := sep fun g => by simp [add_mul, hd, mul_add]
  have smul (r : R) (x) : d (r • x) = r • d x := sep fun g => by simp [hd]; ring
  have e (h) : d (ρ h) = c h • ρ h⁻¹ := sep fun g => by rw [hd, base]
  refine ⟨⟨⟨d, add⟩, smul⟩, ind (by simp [e, smul_smul, ← map_mul]) (by simp +contextual [add, smul]),
    ind (fun g => ind (fun h => ?_) (by simp +contextual [add, smul, mul_add, add_mul]))
      (by simp +contextual [add, smul, mul_add, add_mul]),
    ind (by simp [e, ← dual]) (by simp +contextual [add, smul]), by simp [e, ← map_mul]⟩
  change d _ = d _ * d _
  rw [← map_mul, e, e, e]
  simp [smul_smul]

variable (m : Motive)

theorem exists_motive : ∃ m' : Motive, m'.V.G = ⊤ ∧ m'.V.S = m.V.S ∧ ∀ σ, char m' σ = (ind m).character σ := by
  obtain ⟨N, W, pos, cont, nondeg, e, one⟩ := exists_semisimple m
  obtain ⟨D⟩ := Galois.exists_order (ℓ := 2) W fun l => l.continuous_of_finiteDimensional.comp cont
  obtain ⟨tr, htr⟩ := D.exists_form (Matrix.traceLinearMap _ ℚ_[2] _) fun g => by
    rw [Matrix.traceLinearMap_apply, e, character_ind]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun c _ => ?_
    unfold char
    split
    exacts [PadicInt.norm_le_one _, by simp]
  simp only [Matrix.traceLinearMap_apply] at htr
  have val (g) : tr (D.rep g) = (ind m).character g := by rw [htr, D.ι_rep, e]
  have t : IsTrace tr := ⟨fun x y => Subtype.ext (by simp only [htr, map_mul, Matrix.trace_mul_comm (D.ι x)]), fun x h => by
    refine (map_eq_zero_iff _ D.injective).1 (nondeg _ (D.ι_mem x) fun g => ?_)
    rw [Matrix.trace_mul_comm, ← D.ι_rep, ← map_mul, ← htr, h]; rfl⟩
  obtain ⟨V, G, S, (hρ : ∀ g, V.ρ g = _)⟩ := Galois.exists_galRep (j := .id GalQ) .id D.rep D.continuous m.V.two m.V.three
    fun v n σ i => ⟨σ, D.injective (by rw [D.ι_rep, one σ (ind_inertia m i.1 n σ i.isInertia), map_one]), rfl⟩
  replace G : V.G = ⊤ := G.trans (MonoidHom.range_eq_top.2 Function.surjective_id)
  obtain ⟨c, hc⟩ : ∃ c : GalQ →* ℤ_[2], ∀ g, c g = χ₁ 2 g :=
    ⟨(Units.coeHom _).comp ((cyclotomicCharacter Qbar 2).comp (MulSemiringAction.toRingAut GalQ Qbar)), fun _ => rfl⟩
  obtain ⟨d, d_d, d_mul, tr_d, scalar⟩ := exists_dagger (c ^ 2) t D.span fun g => Subtype.ext <| by
    change _ = (c g : ℚ_[2]) ^ 2 * tr (D.rep g⁻¹)
    rw [val, val, hc, ind_dual]
  obtain ⟨C, small⟩ : ∃ C : ℕ, ∀ v : AlgebraicPrime, v.p.Prime → C ≤ v.p → ∃ u : ℤ, tr (V.ρ v.frob) = u ∧ |(u : ℝ)| ≤ C * v.p := by
    obtain ⟨C, h⟩ := ind_small m
    obtain ⟨N, h⟩ := eventually_atTop.1 h
    refine ⟨max N ⌈C⌉₊, fun v hp le => (h _ (le_of_max_le_left le) hp _ (AlgebraicPrime.isFrob_frob hp).isFrobenius).imp fun u k =>
      ⟨Subtype.ext (by rw [hρ]; exact (val _).trans k.1), k.2.trans ?_⟩⟩
    rw [Real.rpow_one]
    gcongr
    exact Nat.ceil_le.1 (le_max_right ..)
  have : NeZero N := ⟨pos.ne'⟩
  refine ⟨{
    O := D.O, V, tr, d, d_d, d_mul, tr_d
    small := fun I => ⟨t, inferInstance, inferInstance, D.ι.domain_nontrivial, ⟨_, .of_forall fun _ => le_rfl⟩,
      ⟨0, .of_forall fun _ => Galois.exists_isFrame V (by simp [G, hρ, D.span])⟩,
      ⟨1, by simpa using I.tendsto.eventually_ge_atTop _⟩, C + 2, .of_forall fun _ v hp le _ _ => ?_⟩
    character := ⟨N, { D.ι with commutes' := fun r => ?_ }, fun x => (htr x).symm⟩
    scalar := fun g _ => ⟨_, hρ g ▸ scalar g⟩
    frob := fun v hp n _ => ?_
    traces := ⟨C, fun v hp le _ _ => small v hp (mod_cast le)⟩ }, G, S, fun σ => by simp [char, G, hρ, val]⟩
  · obtain ⟨u, a, b⟩ := small v hp (by omega)
    have p1 : (1 : ℤ) ≤ v.p := mod_cast hp.one_le
    have b : |u| ≤ C * v.p := mod_cast b
    refine ⟨1, u, one_ne_zero, by simpa using one_le_pow₀ p1, le_trans ?_ (pow_le_pow_right₀ p1 le_add_self), by simpa using a⟩
    have : (C : ℤ) ≤ v.p := by omega
    nlinarith
  · change D.ι (algebraMap _ _ r) = _
    rw [Algebra.algebraMap_eq_smul_one, D.ι_smul, map_one, Algebra.algebraMap_eq_smul_one]
    rfl
  · have : c v.frob = v.p := Subtype.ext ((hc _).trans
      (χ_frobenius hp (good m hp (S ▸ n)).2.2.1 (AlgebraicPrime.isFrob_frob hp).isFrobenius))
    simp [hρ, scalar, this, Algebra.smul_def]

theorem exists_transversal : ∃ t : Cosets m → GalQ, (∀ g, ∃! a, (t a)⁻¹ * g ∈ m.V.G) ∧ (∃ a, t a = 1) ∧
    ∀ σ, (ind m).character σ = ∑ a, char m ((t a)⁻¹ * σ * t a) := by
  have mem (a : Cosets m) (g) : a.out⁻¹ * g ∈ m.V.G ↔ a = g := by
    conv_rhs => rw [← a.out_eq', QuotientGroup.eq]
    simp
  have k : ((1 : GalQ) : Cosets m).out⁻¹ ∈ m.V.G := by simpa using (mem _ 1).2 rfl
  refine ⟨fun a => a.out * ((1 : GalQ) : Cosets m).out⁻¹, fun g => ?_, ⟨_, mul_inv_cancel _⟩, fun σ => ?_⟩
  · simp only [mul_inv_rev, mul_assoc, mul_mem_cancel_left (inv_mem k), mem, existsUnique_eq]
  · exact (character_ind m σ).trans (Finset.sum_congr rfl fun a _ => by rw [← char_conj m (inv_mem k)]; group)

end ShtukaTheory.Positive.Realise
