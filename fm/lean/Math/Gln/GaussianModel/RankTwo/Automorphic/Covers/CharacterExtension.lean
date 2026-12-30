import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters

noncomputable section
namespace Automorphic
open Matrix ComplexConjugate
variable {G K : Type} [Group G] [Group K] {d : ℕ}

abbrev U (d : ℕ) := unitaryGroup (Fin d) ℂ

theorem isChar_iff [TopologicalSpace G] {f : G → ℂ} : IsChar d f ↔ ∃ ρ : G →* U d, Continuous ρ ∧ ∀ g, (ρ g).1.trace = f g :=
  ⟨fun ⟨ρ, c, u, t⟩ => ⟨ρ.codRestrict _ u, c.subtype_mk _, t⟩,
    fun ⟨ρ, c, t⟩ => ⟨(U d).subtype.comp ρ, c.subtype_val, fun g => (ρ g).2, t⟩⟩

theorem entry_inv (ρ : G →* U d) (g i j) : (ρ g⁻¹).1 i j = conj ((ρ g).1 j i) := by rw [map_inv]; rfl

theorem exists_conj_of_diag (ρ σ : G →* U 2) (h : ∀ g i, (σ g).1 i i = (ρ g).1 i i) : ∃ u, ∀ g, σ g * u = u * ρ g := by
  have gram (g k) : (σ g).1 0 1 * conj ((σ k).1 0 1) = (ρ g).1 0 1 * conj ((ρ k).1 0 1) := by
    have := h (g * k⁻¹) 0
    simpa only [map_mul, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry_inv, h, add_right_inj] using this
  obtain ⟨z, one, e⟩ : ∃ z, z * conj z = 1 ∧ ∀ g, (σ g).1 0 1 = z * (ρ g).1 0 1 := by
    by_cases! k : ∀ k, (σ k).1 0 1 = 0
    · exact ⟨1, by simp, fun g => by simp [k, show (ρ g).1 0 1 = 0 by simpa [k] using (gram g g).symm]⟩
    obtain ⟨k, n⟩ := k
    have n' : conj ((σ k).1 0 1) ≠ 0 := by simpa
    refine ⟨conj ((ρ k).1 0 1) / conj ((σ k).1 0 1), ?_, fun g => ?_⟩
    · simp only [map_div₀, Complex.conj_conj]; field_simp; linear_combination -gram k k
    · field_simp; linear_combination gram g k
  refine ⟨⟨diagonal ![z, 1], mem_unitaryGroup_iff.2 ?_⟩, fun g => Subtype.ext ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [one]
  have := congr(conj $(e g⁻¹))
  simp only [entry_inv, map_mul, Complex.conj_conj] at this
  ext i j; fin_cases i <;> fin_cases j <;> simp [h, e, this]
  · ring
  · linear_combination (ρ g).1 1 0 * one

theorem trace_conj (u v : U d) : (u⁻¹ * v * u).1.trace = v.1.trace := by
  rw [Submonoid.coe_mul, trace_mul_comm, ← Submonoid.coe_mul, mul_inv_cancel_left]

theorem exists_conj (ρ σ : G →* U 2) (h : ∀ g, (σ g).1.trace = (ρ g).1.trace) : ∃ u, ∀ g, σ g = u * ρ g * u⁻¹ := by
  let X (π : G →* U 2) (z : ℂ) (g : G) := z • (π g).1 + conj z • (π g⁻¹).1
  have herm (π z g) : (X π z g).IsHermitian := by
    ext i j; simp only [X, conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, entry_inv]; simp; ring
  by_cases! same : ∀ z g, X σ z g = X ρ z g
  · refine ⟨1, fun g => ?_⟩
    rw [inv_one, one_mul, mul_one]; ext i j
    have a := congr($(same 1 g) i j)
    have b := congr($(same .I g) i j)
    simp only [X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_one, Complex.conj_I] at a b
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination Complex.I / 2 * a + b / 2
  obtain ⟨z, g, ne⟩ := same
  have tr (k) : (X σ z g * (σ k).1).trace = (X ρ z g * (ρ k).1).trace := by
    simp only [X, add_mul, Matrix.smul_mul, ← Submonoid.coe_mul, ← map_mul, trace_add, trace_smul, h]
  have eig : (herm σ z g).eigenvalues = (herm ρ z g).eigenvalues := by
    have a : (X σ z g).trace = (X ρ z g).trace := by simpa using tr 1
    have b : (X σ z g * (z • (σ g).1 + conj z • (σ g⁻¹).1)).trace = (X ρ z g * (z • (ρ g).1 + conj z • (ρ g⁻¹).1)).trace := by
      simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, tr]
    have c (A : Matrix (Fin 2) (Fin 2) ℂ) : A.det = (A.trace ^ 2 - (A * A).trace) / 2 := by
      simp [det_fin_two, trace_fin_two, Matrix.mul_apply]; ring
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff, charpoly_fin_two, charpoly_fin_two, c, c, a, show (X σ z g * X σ z g).trace = _ from b]
  have s := (herm σ z g).spectral_theorem
  have r := (herm ρ z g).spectral_theorem
  rw [eig] at s
  generalize (herm ρ z g).eigenvalues = e at s r
  generalize (herm σ z g).eigenvectorUnitary = v at s
  generalize (herm ρ z g).eigenvectorUnitary = w at r
  have apart : (e 0 - e 1 : ℂ) ≠ 0 := fun k => ne <| by
    have : diagonal (RCLike.ofReal ∘ e) = (e 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_zero.1 k]
    rw [s, r, this]; simp
  have move (D) (u x : U 2) : (Unitary.conjStarAlgAut ℂ _ u D * x.1).trace = (D * (u⁻¹ * x * u).1).trace := by
    simp only [Unitary.conjStarAlgAut_apply, mul_assoc, Submonoid.coe_mul]
    rw [trace_mul_comm]; simp only [mul_assoc]; rfl
  obtain ⟨u, k⟩ := exists_conj_of_diag ((MulAut.conj w).symm.toMonoidHom.comp ρ) ((MulAut.conj v).symm.toMonoidHom.comp σ) fun k i => by
    have a := tr k
    have b := h k
    rw [s, r, move, move] at a
    rw [← trace_conj v (σ k), ← trace_conj w (ρ k)] at b
    show (v⁻¹ * σ k * v).1 i i = (w⁻¹ * ρ k * w).1 i i
    generalize (v⁻¹ * σ k * v).1 = A at a b ⊢
    generalize (w⁻¹ * ρ k * w).1 = B at a b ⊢
    simp [trace_fin_two] at a b
    apply mul_left_cancel₀ apart
    revert i; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · linear_combination a - e 1 * b
    · linear_combination e 0 * b - a
  refine ⟨v * u * w⁻¹, fun x => ?_⟩
  have : v⁻¹ * σ x * v * u = u * (w⁻¹ * ρ x * w) := k x
  calc σ x = v * (v⁻¹ * σ x * v * u) * u⁻¹ * v⁻¹ := by group
    _ = _ := by rw [this]; group

open scoped Matrix.Norms.L2Operator in
theorem exists_root (w : U d) {n : ℕ} (p : n ≠ 0) : ∃ v : U d, v ^ n = w ∧ ∀ x, Commute w x → Commute v x := by
  have : IsStarNormal w.1 := isStarNormal_of_mem_unitary w.2
  have c (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ w.1) := w.1.finite_spectrum.continuousOn f
  refine ⟨⟨cfc (fun z : ℂ => z ^ (n⁻¹ : ℂ)) w.1, (cfc_unitary_iff _ _ this (c _)).2 fun z m => ?_⟩, Subtype.ext ?_, fun x k => Subtype.ext ?_⟩
  · simp [Complex.conj_mul', spectrum.norm_eq_one_of_unitary w.2 m]
  · simp only [SubmonoidClass.mk_pow]
    rw [← cfc_pow _ _ _ (c _) this]; simpa [p] using cfc_id' ℂ w.1
  · exact Commute.cfc (congrArg Subtype.val k) (congrArg Subtype.val k.inv_left) _

variable {H : Subgroup G} [H.Normal] {g : G}

theorem exists_hom (gen : ∀ x : G ⧸ H, x ∈ Subgroup.zpowers (g : G ⧸ H)) (ρ : H →* K) {u : K} (c : ∀ h, ρ (MulAut.conjNormal g h) = u * ρ h * u⁻¹)
    {h₀ : H} (e : h₀.1 = g ^ orderOf (g : G ⧸ H)) (r : ρ h₀ = u ^ orderOf (g : G ⧸ H)) : ∃ τ : G →* K, ∀ h : H, τ h = ρ h := by
  let φ := zpowersHom _ (MulAut.conjNormal g : MulAut H)
  have comm (k : ℤ) : ∀ h, ρ ((MulAut.conjNormal g ^ k : MulAut H) h) = u ^ k * ρ h * (u ^ k)⁻¹ := by
    induction k with
    | zero => simp
    | succ k i => intro h; rw [_root_.zpow_add_one, MulAut.mul_apply, i, c]; group
    | pred k i =>
      intro h; obtain ⟨h, rfl⟩ := (MulAut.conjNormal g : MulAut H).surjective h
      rw [← MulAut.mul_apply, ← _root_.zpow_add_one, sub_add_cancel, i, c]; group
  let a : H ⋊[φ] Multiplicative ℤ →* G := SemidirectProduct.lift H.subtype (zpowersHom _ g) fun k => by ext; simp [φ, ← map_zpow]
  let b : H ⋊[φ] Multiplicative ℤ →* K := SemidirectProduct.lift ρ (zpowersHom _ u) fun k => MonoidHom.ext (comm k.toAdd)
  have onto : Function.Surjective a := fun x => by
    obtain ⟨k, e⟩ := gen x
    exact ⟨⟨⟨x / g ^ k, QuotientGroup.eq_iff_div_mem.1 e.symm⟩, .ofAdd k⟩, div_mul_cancel x (g ^ k)⟩
  have le : a.ker ≤ b.ker := by
    rintro ⟨h, k⟩ (m : h.1 * g ^ k.toAdd = 1)
    obtain ⟨j, n⟩ := (orderOf_dvd_iff_zpow_eq_one (x := (g : G ⧸ H)) (i := k.toAdd)).2
      ((QuotientGroup.eq_one_iff (g ^ k.toAdd)).2 (inv_eq_of_mul_eq_one_right m ▸ H.inv_mem h.2))
    have : h * h₀ ^ j = 1 := Subtype.ext (by simpa [n, e, _root_.zpow_mul] using m)
    show ρ h * u ^ k.toAdd = 1
    simpa [n, r, _root_.zpow_mul] using congr(ρ $this)
  refine ⟨a.liftOfSurjective onto ⟨b, le⟩, fun h => ?_⟩
  have : a.liftOfSurjective onto ⟨b, le⟩ (a (.inl h)) = b (.inl h) := MonoidHom.liftOfRightInverse_comp_apply ..
  rwa [show a (.inl h) = h from SemidirectProduct.lift_inl .., show b (.inl h) = ρ h from SemidirectProduct.lift_inl ..] at this

theorem IsChar.extend [TopologicalSpace G] [IsTopologicalGroup G] (o : IsOpen (H : Set G)) (p : H.index.Prime) {f : H → ℂ} (h : IsChar 2 f)
    (inv : ∀ (g : G) h, f (MulAut.conjNormal g h) = f h) : ∃ f' : G → ℂ, IsChar 2 f' ∧ ∀ h : H, f' h = f h := by
  obtain ⟨ρ, c, t⟩ := isChar_iff.1 h
  have := Fact.mk p
  obtain ⟨g, gen⟩ := (isCyclic_of_prime_card (α := G ⧸ H) (p := H.index) rfl).exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨u, (k : ∀ h, ρ (MulAut.conjNormal g h) = u * ρ h * u⁻¹)⟩ := exists_conj ρ (ρ.comp (MulAut.conjNormal g).toMonoidHom) (by simp [t, inv])
  set n := orderOf (g : G ⧸ H)
  let h₀ : H := ⟨g ^ n, (QuotientGroup.eq_one_iff _).1 (pow_orderOf_eq_one (g : G ⧸ H))⟩
  have pow (j : ℕ) : ∀ h, ρ (MulAut.conjNormal (g ^ j) h) = u ^ j * ρ h * (u ^ j)⁻¹ := by
    induction j with
    | zero => simp
    | succ j i => intro h; rw [pow_succ, _root_.map_mul, MulAut.mul_apply, i, k]; group
  obtain ⟨v, root, comm⟩ := exists_root ((u ^ n)⁻¹ * ρ h₀) (n := n) ((orderOf_eq_card_of_forall_mem_zpowers gen).trans_ne p.ne_zero)
  have a (h) : Commute v (ρ h) := comm _ <| by
    have := pow n h
    rw [show MulAut.conjNormal (g ^ n) h = h₀ * h * h₀⁻¹ from rfl, _root_.map_mul, _root_.map_mul, _root_.map_inv, mul_inv_eq_iff_eq_mul] at this
    rw [commute_iff_eq, mul_assoc, this]; group
  have b : Commute v u := comm _ <| ((Commute.refl u).pow_left n).inv_left.mul_left <| eq_mul_inv_iff_mul_eq.1 <|
    .trans (congrArg ρ (Subtype.ext (by simp only [h₀, MulAut.conjNormal_apply]; group))) (k h₀)
  obtain ⟨τ, e⟩ := exists_hom gen ρ (u := u * v) (fun h => by rw [k, mul_assoc u v, (a h).eq]; group) (h₀ := h₀) rfl
    (by rw [b.symm.mul_pow, root, mul_inv_cancel_left])
  refine ⟨_, isChar_iff.2 ⟨τ, continuous_of_continuousAt_one τ ?_, fun _ => rfl⟩, by simp [e, t]⟩
  exact (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (1 : H))).1 (c.congr fun h => (e h).symm).continuousAt

end Automorphic
