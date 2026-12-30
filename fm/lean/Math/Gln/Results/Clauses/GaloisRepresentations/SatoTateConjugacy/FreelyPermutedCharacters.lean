import Mathlib

set_option autoImplicit false

noncomputable section

open Function Topology

namespace MainClauses.ArithmeticGeometry.Name

namespace Torus

theorem act {Γ I : Type} [Group Γ] (Q N : Subgroup Γ) (σ : I → Γ) (hQ : ∀ i, σ i ∈ Q) (u : ∀ y ∈ Q, ∃! i, σ i * y⁻¹ ∈ N) :
    ∃ a : Q →* Equiv.Perm I, ∀ g i j, a g i = j ↔ σ j * g * (σ i)⁻¹ ∈ N := by
  have ex (g : Q) (i) : ∃ j, ∀ l, j = l ↔ σ l * g * (σ i)⁻¹ ∈ N := by
    obtain ⟨j, hj, un⟩ := u (σ i * (g : Γ)⁻¹) (mul_mem (hQ i) (inv_mem g.2))
    refine ⟨j, fun l => ⟨?_, fun h => (un l ?_).symm⟩⟩
    · rintro rfl
      simpa [mul_assoc] using hj
    · simpa [mul_assoc] using h
  choose nx h using ex
  let F : Q →* Function.End I := ⟨⟨nx, funext fun i => (h 1 i i).2 (by simp)⟩, fun g g' => funext fun i => (h _ i (nx g (nx g' i))).2 (by
    simpa [mul_assoc] using mul_mem ((h g (nx g' i) _).1 rfl) ((h g' i _).1 rfl))⟩
  exact ⟨F.toHomPerm, h⟩

theorem zpow_inj {a b : ℤ} (h : ∀ t : ℂˣ, ((t : ℂ) / ‖(t : ℂ)‖) ^ a = ((t : ℂ) / ‖(t : ℂ)‖) ^ b) : a = b := by
  by_contra n
  have d : ((a - b : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 n)
  have e := h (Units.mk0 (Complex.exp ((Real.pi / (a - b : ℤ) : ℝ) * Complex.I)) (Complex.exp_ne_zero _))
  simp only [Units.val_mk0, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one] at e
  have o : Complex.exp ((Real.pi / (a - b : ℤ) : ℝ) * Complex.I) ^ (a - b) = 1 := by
    rw [zpow_sub₀ (Complex.exp_ne_zero _), e, div_self (zpow_ne_zero _ (Complex.exp_ne_zero _))]
  rw [← Complex.exp_int_mul, Complex.ofReal_div, Complex.ofReal_intCast, ← mul_assoc, mul_div_cancel₀ _ d, Complex.exp_pi_mul_I] at o
  norm_num at o

theorem phase_ne (t : ℂˣ) : (t : ℂ) / ‖(t : ℂ)‖ ≠ 0 := div_ne_zero t.ne_zero (by simp)

theorem phase_neg : ((-1 : ℂˣ) : ℂ) / ‖((-1 : ℂˣ) : ℂ)‖ = -1 := by simp

theorem coe_prod {I : Type} (S : Finset I) (u : I → Circle) (k m : I → ℤ) (φ : ℂ) (n : φ ≠ 0) (e : ∀ i, (u i : ℂ) = φ ^ k i) :
    ((∏ i ∈ S, u i ^ m i : Circle) : ℂ) = φ ^ ∑ i ∈ S, k i * m i := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S h ih => rw [Finset.prod_insert h, Finset.sum_insert h, Circle.coe_mul, ih, zpow_add₀ n, Circle.coe_zpow, e, zpow_mul]

theorem exists_types {Γ : Type} [Group Γ] (c : Γ) (cc : c * c = 1) (Q H : Subgroup Γ) (two : Q.index = 2) (cQ : c ∉ Q) (nH : H.Normal) (HQ : H ≤ Q) :
    ∃ (N : Subgroup Γ) (h₁ h₂ : Γ → ℤ), N.Normal ∧ H ≤ N ∧ N ≤ Q ∧
      (∀ h : Γ → ℤ, (∀ y x, h (y⁻¹ * c * y * x) = -h x) → (∀ x, ∀ v ∈ H, h (x * v) = h x) → ∀ x, ∀ v ∈ N, h (v * x) = h x) ∧
      ((∀ x, ∀ v ∈ N, h₁ (x * v) = h₁ x) ∧ (∀ x, Even (h₁ x - 0)) ∧ ∀ y x, h₁ (y⁻¹ * c * y * x) = -h₁ x) ∧ (∀ x ∈ N, h₁ x = 2) ∧ (∀ x ∈ Q, x ∉ N → h₁ x = 0) ∧
      (∀ x, ∀ v ∈ Q, h₂ (x * v) = h₂ x) ∧ (∀ x, Even (h₂ x - 1)) ∧ ∀ y x, h₂ (y⁻¹ * c * y * x) = -h₂ x := by
  classical
  let N : Subgroup Γ := ⟨⟨⟨{v | ∀ h : Γ → ℤ, (∀ y x, h (y⁻¹ * c * y * x) = -h x) → (∀ x, ∀ v ∈ H, h (x * v) = h x) → ∀ x y, h (x * v * y) = h (x * y)},
    fun {a b} ha hb h o i x y => by rw [← ha h o i x y, ← hb h o i (x * a) y, mul_assoc x a b]⟩, fun h _ _ x y => by rw [mul_one]⟩,
    fun {a} ha h o i x y => by rw [← ha h o i (x * a⁻¹) y, inv_mul_cancel_right]⟩
  let h₂ : Γ → ℤ := fun x => if x ∈ Q then 1 else -1
  have i₂ : ∀ x, ∀ v ∈ Q, h₂ (x * v) = h₂ x := fun x v hv => by simp only [h₂, Q.mul_mem_cancel_right hv]
  have o₂ (y x) : h₂ (y⁻¹ * c * y * x) = -h₂ x := by
    by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q <;> simp [h₂, Subgroup.mul_mem_iff_of_index_two two, hx, hy, cQ]
  have NQ : N ≤ Q := fun v hv => by
    by_contra n
    simpa [h₂, n] using hv h₂ o₂ (fun x v hv => i₂ x v (HQ hv)) 1 1
  have cN (y) : c * (y⁻¹ * c * y) ∈ N := fun h o _ a b => by
    rw [show a * (c * (y⁻¹ * c * y)) * b = a⁻¹⁻¹ * c * a⁻¹ * ((y * a⁻¹)⁻¹ * c * (y * a⁻¹) * (a * b)) by group, o, o, neg_neg]
  have nN : N.Normal := ⟨fun v hv g h o i x y => by
    rw [show x * (g * v * g⁻¹) * y = x * g * v * (g⁻¹ * y) by group, hv h o i, show x * g * (g⁻¹ * y) = x * y by group]⟩
  refine ⟨N, fun x => 2 * ((if x ∈ N then 1 else 0) - if c * x ∈ N then 1 else 0), h₂, nN, fun v hv h _ i x y => ?_, NQ, fun h o i x v hv => ?_,
    ⟨fun x v hv => ?_, fun x => by simp, fun y x => ?_⟩, fun x hx => ?_, fun x hx n => ?_, i₂, fun x => ?_, o₂⟩
  · rw [show x * v * y = x * y * (y⁻¹ * v * y) by group, i _ _ (nH.conj_mem' v hv y)]
  · simpa using hv h o i 1 x
  · simp only [← mul_assoc, N.mul_mem_cancel_right hv]
  · have e₁ : c * (y⁻¹ * c * y * x) ∈ N ↔ x ∈ N := by rw [← mul_assoc, N.mul_mem_cancel_left (cN y)]
    have e₂ : y⁻¹ * c * y * x ∈ N ↔ c * x ∈ N := by
      rw [← N.mul_mem_cancel_left (cN y), show c * (y⁻¹ * c * y) * (y⁻¹ * c * y * x) = c * (y⁻¹ * (c * c) * y) * x by group, cc]
      simp
    simp only [e₁, e₂]
    ring
  · have : c * x ∉ N := fun h => cQ (NQ ((N.mul_mem_cancel_right hx).1 h))
    simp [hx, this]
  · have : c * x ∉ N := fun h => cQ ((Q.mul_mem_cancel_right hx).1 (NQ h))
    simp [n, this]
  · by_cases hx : x ∈ Q <;> simp [h₂, hx]

theorem basis {Z Γ A T I : Type} [Group Γ] [Group A] [TopologicalSpace A] [Fintype I] (gal : Z → Γ) (onto : Surjective gal) (c : Γ) (Q N : Subgroup Γ)
    (cQ : ∀ x ∉ Q, ∃ y ∈ Q, x = c * y) (σ : I → Γ) (hQ : ∀ i, σ i ∈ Q) (u : ∀ y ∈ Q, ∃! i, σ i * y⁻¹ ∈ N)
    (h₁ : Γ → ℤ) (o₁ : ∀ x, h₁ (c * x) = -h₁ x) (v₂ : ∀ x ∈ N, h₁ x = 2) (v₀ : ∀ x ∈ Q, x ∉ N → h₁ x = 0)
    (φ : T → ℂ) (n : ∀ t, φ t ≠ 0) (inj : ∀ a b : ℤ, (∀ t, φ t ^ a = φ t ^ b) → a = b) (t₀ : T) (neg : φ t₀ = -1) (κ : Z → T → A)
    (θ : I → A →ₜ* Circle) (hθ : ∀ i x t, (θ i (κ x t) : ℂ) = φ t ^ h₁ (gal x * (σ i)⁻¹))
    (types : ∀ χ : A →ₜ* Circle, ∃ h : Γ → ℤ, (∀ x t, (χ (κ x t) : ℂ) = φ t ^ h (gal x)) ∧ (∀ x, h (c * x) = -h x) ∧ (∀ x, ∀ v ∈ N, h (v * x) = h x) ∧ (h = 0 → χ = 1))
    (χ : A →ₜ* Circle) (hχ : ∀ x, χ (κ x t₀) = 1) : ∃! m : I → ℤ, ∀ a, χ a = ∏ i, θ i a ^ m i := by
  obtain ⟨h, ty, od, iv, -⟩ := types χ
  have pr (m : I → ℤ) (x t) := coe_prod Finset.univ (fun i => θ i (κ x t)) _ m (φ t) (n t) fun i => hθ i x t
  have one (m : I → ℤ) (y) (hy : y ∈ Q) (j) (hj : σ j * y⁻¹ ∈ N) : ∑ i, h₁ (y * (σ i)⁻¹) * m i = 2 * m j := by
    rw [Finset.sum_eq_single j, v₂ _ (by simpa using inv_mem hj)]
    · intro i _ ne
      rw [v₀ _ (mul_mem hy (inv_mem (hQ i))) fun hi => ne ((u y hy).unique (by simpa using inv_mem hi) hj), zero_mul]
    · simp
  have ev (i) : ∃ l, h (σ i) = 2 * l := by
    obtain ⟨x, e⟩ := onto (σ i)
    have := ty x t₀
    rw [hχ, neg, e] at this
    refine (Int.even_or_odd (h (σ i))).elim (fun p => p.two_dvd) fun p => ?_
    rw [p.neg_one_zpow] at this
    norm_num at this
  choose m hm using ev
  have inQ (y) (hy : y ∈ Q) : ∑ i, h₁ (y * (σ i)⁻¹) * m i = h y := by
    obtain ⟨j, hj, -⟩ := u y hy
    rw [one m y hy j hj, ← hm, ← iv y _ hj, inv_mul_cancel_right]
  have all (y) : ∑ i, h₁ (y * (σ i)⁻¹) * m i = h y := by
    by_cases hy : y ∈ Q
    · exact inQ y hy
    · obtain ⟨y', hy', rfl⟩ := cQ y hy
      simp only [od, ← inQ y' hy', mul_assoc, o₁, neg_mul, Finset.sum_neg_distrib]
  refine ⟨m, fun a => ?_, fun l hl => funext fun j => ?_⟩
  · let ψ : A →ₜ* Circle := ⟨MonoidHom.mk' (fun a => χ a / ∏ i, θ i a ^ m i) fun a b => by
      simp only [map_mul, mul_zpow, Finset.prod_mul_distrib, mul_div_mul_comm], χ.continuous.div' (continuous_finsetProd _ fun i _ => (θ i).continuous.zpow _)⟩
    obtain ⟨g, ty', -, -, z⟩ := types ψ
    have : ψ a = 1 := by
      rw [z (funext fun y => ?_)]
      · rfl
      obtain ⟨x, rfl⟩ := onto y
      refine inj _ _ fun t => (ty' x t).symm.trans ?_
      show ((χ (κ x t) / ∏ i, θ i (κ x t) ^ m i : Circle) : ℂ) = φ t ^ (0 : ℤ)
      rw [Circle.coe_div, pr, all, ty, div_self (zpow_ne_zero _ (n t)), zpow_zero]
    exact div_eq_one.1 this
  · obtain ⟨x, e⟩ := onto (σ j)
    have : h (σ j) = 2 * l j := inj _ _ fun t => by rw [← one l _ (hQ j) j (by simp), ← e, ← pr, ← hl, ty]
    have := hm j
    omega

section
variable {Z Γ G : Type} [Group Z] [Group Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem dense (f : Z →* G) (df : DenseRange f) (W : Subgroup G) (o : IsOpen (W : Set G)) : DenseRange (f.subgroupComap W) :=
  (Dense.preimage df o.isOpenMap_subtype_val).mono fun w (h : ∃ z, f z = w.val) => h.elim fun z e => ⟨⟨z, show f z ∈ W from e ▸ w.2⟩, Subtype.ext e⟩

theorem extend (f : Z →* G) (df : DenseRange f) (W : Subgroup G) (o : IsOpen (W : Set G)) (e : G → ℂ) (ce : Continuous e) (ξ : W.comap f →* Circle) (he : ∀ z, e (f z.val) = ξ z) :
    ∃ θ : W →ₜ* Circle, ∀ w, (θ w : ℂ) = e w := by
  have d := dense f df W o
  have c : Continuous fun w : W => e w := ce.comp continuous_subtype_val
  have e' (z) : e (f.subgroupComap W z) = ξ z := he z
  have nm (w : W) : ‖e w‖ = 1 := d.induction_on (p := fun w => ‖e w‖ = 1) w (isClosed_eq c.norm continuous_const) fun z => by rw [e', Circle.norm_coe]
  have ml (w w' : W) : e (w * w' : W) = e w * e w' := d.induction_on₂ (p := fun w w' => e (w * w' : W) = e w * e w')
    (isClosed_eq (c.comp continuous_mul) ((c.comp continuous_fst).mul (c.comp continuous_snd))) (fun z z' => by rw [← map_mul, e', e', e', map_mul, Circle.coe_mul]) w w'
  exact ⟨⟨MonoidHom.mk' (fun w => ⟨e w, mem_sphere_zero_iff_norm.2 (nm w)⟩) fun w w' => Subtype.ext (ml w w'), c.subtype_mk _⟩, fun _ => rfl⟩

variable (gal : Z →* Γ) (Y : Subgroup Z) (f : Y →* G) (df : DenseRange f) (δ : G →* Γ) (hδ : ∀ z, δ (f z) = gal z) (N : Subgroup Γ) (nN : N.Normal) (W : Subgroup G) (hW : ∀ u, u ∈ W ↔ δ u ∈ N)
  (o : IsOpen (W : Set G)) (ξ : N.comap gal →* Circle)
include df hδ nN hW o

theorem entry (s : Z) (e : G → ℂ) (ce : Continuous e) (he : ∀ (z : Y) (u : N.comap gal), u.val = s * z * s⁻¹ → e (f z) = ξ u) : ∃ θ : W →ₜ* Circle, ∀ w, (θ w : ℂ) = e w := by
  let p : W.comap f →* N.comap gal := MonoidHom.mk' (fun z => ⟨s * z.val * s⁻¹, (nN.comap gal).conj_mem _ (show gal z.val ∈ N from hδ z ▸ (hW _).1 z.2) s⟩) fun a b => Subtype.ext (by simp [mul_assoc])
  exact extend f df W o e ce (ξ.comp p) fun z => he z (p z) rfl

theorem theta {I : Type} (lift : ∀ g, ∃ z : Y, δ g = gal z) (Q : Subgroup Γ) (P : Subgroup G) (hP : ∀ u, u ∈ P ↔ δ u ∈ Q) (s : I → Z) (hQ : ∀ i, gal (s i) ∈ Q)
    (u : ∀ y ∈ Q, ∃! i, gal (s i) * y⁻¹ ∈ N) (e : I → G → ℂ) (ce : ∀ i, Continuous (e i)) (he : ∀ i (z : Y) (u : N.comap gal), u.val = s i * z * (s i)⁻¹ → e i (f z) = ξ u)
    (A : Subgroup G) (AW : A ≤ W) :
    ∃ (a : P →* Equiv.Perm I) (θ : I → G → Circle) (θ' : I → A →ₜ* Circle), (∀ g, ∀ w ∈ W, g⁻¹ * w * g ∈ W) ∧ (∀ g i, a g i = i ↔ g.val ∈ W) ∧ (∀ i x, θ' i x = θ i x ∧ (θ i x : ℂ) = e i x) ∧
      ∀ i, ContinuousOn (θ i) W ∧ ∀ w ∈ W, (∀ w' ∈ W, θ i (w * w') = θ i w * θ i w') ∧ ∀ g : P, θ (a g i) w = θ i (g.val⁻¹ * w * g.val) := by
  classical
  obtain ⟨a, ha⟩ := act Q N _ hQ u
  choose θ hθ using fun i => entry gal Y f df δ hδ N nN W hW o ξ (s i) (e i) (ce i) (he i)
  have nW (g w) (h : w ∈ W) : g⁻¹ * w * g ∈ W := (hW _).2 (by simpa using nN.conj_mem' _ ((hW _).1 h) (δ g))
  let p : P →* Q := (δ.comp P.subtype).codRestrict Q fun g => (hP _).1 g.2
  refine ⟨a.comp p, fun i g => if h : g ∈ W then θ i ⟨g, h⟩ else 1, fun i => (θ i).comp ⟨Subgroup.inclusion AW, continuous_inclusion AW⟩, nW, fun g i => (ha _ _ _).trans ?_,
    fun i x => ?_, fun i => ⟨continuousOn_iff_continuous_domRestrict.2 ((θ i).continuous.congr fun w =>
      show θ i w = if h : w.val ∈ W then θ i ⟨w.val, h⟩ else 1 by rw [dite_eq_left w.2]), fun w hw => ⟨fun w' hw' => ?_, fun g => ?_⟩⟩⟩
  · exact (nN.mem_comm_iff.trans (by simp [p])).trans (hW _).symm
  · simp only [dite_eq_left (AW x.2)]
    exact ⟨rfl, hθ _ _⟩
  · simp only [dite_eq_left hw, dite_eq_left hw', dite_eq_left (mul_mem hw hw')]
    exact map_mul (θ i) ⟨w, hw⟩ ⟨w', hw'⟩
  · simp only [dite_eq_left hw, dite_eq_left (nW g w hw)]
    obtain ⟨z, ez⟩ := lift g
    have hj : gal (s (a (p g) i)) * δ g * (gal (s i))⁻¹ ∈ N := (ha (p g) i _).1 rfl
    show θ (a (p g) i) _ = _
    generalize a (p g) i = j at hj
    let g₀ : W := ⟨(f z)⁻¹ * g, (hW _).2 (by simp [hδ, ez])⟩
    have e₀ : (⟨_, nW g w hw⟩ : W) = g₀⁻¹ * ⟨_, nW (f z) w hw⟩ * g₀ := Subtype.ext (by simp [g₀, mul_assoc])
    rw [e₀, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
    refine Circle.ext ?_
    rw [hθ, hθ]
    refine (dense f df W o).induction_on (p := fun w : W => e j w = e i ((f z)⁻¹ * w * f z)) ⟨w, hw⟩
      (isClosed_eq ((ce j).comp continuous_subtype_val) ((ce i).comp ((continuous_const.mul continuous_subtype_val).mul continuous_const))) fun y => ?_
    show e j (f y) = e i ((f z)⁻¹ * f y * f z)
    let v : N.comap gal := ⟨s j * z * (s i)⁻¹, by simpa [ez] using hj⟩
    let b : N.comap gal := ⟨s j * y.val * (s j)⁻¹, (nN.comap gal).conj_mem _ (show gal y.val ∈ N from hδ y ▸ (hW _).1 y.2) _⟩
    rw [← map_inv, ← map_mul, ← map_mul, he j y b rfl, he i _ (v⁻¹ * b * v) (by simp [v, b, mul_assoc]), map_mul, map_mul, map_inv, inv_mul_cancel_comm]
end

theorem exists_normal {F k E E' : Type} [Field F] [Field k] [Field E] [Field E'] [Algebra F E] [Algebra F k] [Algebra k E] [Algebra k E'] [IsScalarTower F k E] [IsGalois F E] [FiniteDimensional F k]
    (c : E ≃ₐ[k] E') (L : IntermediateField k E) [FiniteDimensional k L] (Q : Subgroup Gal(E/F)) (o : IsOpen (Q : Set Gal(E/F))) :
    ∃ (H : Subgroup Gal(E/F)) (r : Gal(E'/k) →* Gal(E/F)), H.Normal ∧ IsOpen (H : Set Gal(E/F)) ∧ H ≤ Q ∧ (∀ g ∈ H, ∀ a ∈ L, g a = a) ∧ (∀ g a, g (c a) = c (r g a)) ∧
      IsOpen (H.comap r : Set Gal(E'/k)) := by
  have fin : FiniteDimensional F L := Module.Finite.trans k L
  have : FiniteDimensional F (L.restrictScalars F) := fin
  obtain ⟨M, fin, nm, le⟩ := (krullTopology_mem_nhds_one_iff_of_normal F E _).1 ((o.inter (L.restrictScalars F).fixingSubgroup_isOpen).mem_nhds ⟨Q.one_mem, Subgroup.one_mem _⟩)
  have : IsGalois F M := ⟨⟩
  let r : Gal(E'/k) →* Gal(E/F) := MonoidHom.mk' (fun g => (c.autCongr.symm g).restrictScalars F) fun a b => by rw [map_mul]; rfl
  have hr (g : Gal(E'/k)) (a) : g (c a) = c (r g a) := (c.apply_symm_apply _).symm
  refine ⟨M.fixingSubgroup, r, inferInstance, M.fixingSubgroup_isOpen, fun g h => (le h).1, fun g h a ha => (IntermediateField.mem_fixingSubgroup_iff _ _).1 (le h).2 a ha, hr, ?_⟩
  have : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.tower_top (K := F) k
  have : Algebra.IsAlgebraic k E' := c.isAlgebraic
  let b := Module.finBasis F M
  refine Subgroup.isOpen_mono (H₁ := ⨅ i, MulAction.stabilizer Gal(E'/k) (c (b i))) (fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => ?_) ?_
  · have : (r g).toLinearMap.comp M.val.toLinearMap = M.val.toLinearMap := b.ext fun i => c.injective ((hr g _).symm.trans (Subgroup.mem_iInf.1 hg i))
    exact LinearMap.congr_fun this ⟨a, ha⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _

end Torus

end MainClauses.ArithmeticGeometry.Name
