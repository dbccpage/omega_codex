import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Basic

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open Rigid

attribute [local irreducible] spectralNorm

variable [SteinbergRankThree.Datum] {n : ℕ} {s t u : Stage}

variable (n s t) in
structure Descent where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  basis : ι → Pt n → Cl
  proj : ι → (Pt n → Cl) →+ Pt n → Cl
  C : ℝ≥0
  basis_eq (a) : ∃ c ∈ t.1, ∃ e : Matrix _ _ ℚ_[ℓ], (∀ i j, ‖e i j‖ ≤ (ℓ : ℝ) ^ t.2) ∧ basis a = c • Shtuka.mono e
  basis_le (a z) : ‖basis a z‖₊ ≤ 1
  proj_mem (a) {f} : f ∈ t.fns n → proj a f ∈ s.fns n
  proj_mul (a) {g} (f) : g ∈ s.fns n → proj a (g * f) = g * proj a f
  proj_basis (a b) : proj a (basis b) = if a = b then 1 else 0
  sum_eq {f} : f ∈ t.fns n → ∑ a, proj a f * basis a = f
  proj_le (a) {f z B} : (∀ τ y, s.Conj τ y z → ‖f y‖₊ ≤ B) → ‖proj a f z‖₊ ≤ C * B
  proj_mono (a) {c} {e : Matrix _ _ ℚ_[ℓ]} : c ∈ t.1 → (∀ i j, ‖e i j‖ ≤ (ℓ : ℝ) ^ t.2) → proj a (c • Shtuka.mono e) ∈ s.polys n

attribute [instance] Descent.fintype Descent.decEq

namespace Descent

variable (D : Descent n s t)

theorem basis_mem (a) : D.basis a ∈ t.polys n := let ⟨_, c, _, e, h⟩ := D.basis_eq a; h ▸ (t.polys n).mul_mem (Stage.const_mem_polys c) (Stage.mono_mem e)

theorem mono_mul (c d : Cl) (a b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : (c • Shtuka.mono a : Pt n → Cl) * d • Shtuka.mono b = (c * d) • Shtuka.mono (a + b) := by
  ext; simp [Shtuka.mono_add]; ring

theorem proj_polys (a) {f} (m : f ∈ t.polys n) : D.proj a f ∈ s.polys n := by
  have m := Subsemiring.mem_closure_iff.1 (show f ∈ Subsemiring.closure _ from m)
  refine (AddSubmonoid.closure_le (S := (s.polys n).toAddSubmonoid.comap (D.proj a))).2 (fun f m => ?_) m
  suffices ∃ c ∈ t.1, ∃ e : Matrix _ _ ℚ_[ℓ], (∀ i j, ‖e i j‖ ≤ (ℓ : ℝ) ^ t.2) ∧ f = c • Shtuka.mono e from let ⟨_, c, _, e, h⟩ := this; h ▸ D.proj_mono a c e
  induction m using Submonoid.closure_induction with
  | one => exact ⟨1, one_mem _, 0, by simp, by ext; simp⟩
  | mul _ _ _ _ h k =>
    obtain ⟨⟨_, a, _, b, rfl⟩, _, c, _, d, rfl⟩ := And.intro h k
    exact ⟨_, mul_mem a c, _, fun i j => norm_add_le' (b i j) (d i j), mono_mul ..⟩
  | mem f m =>
    obtain ⟨c, rfl⟩ | ⟨i, j, a, l, rfl⟩ := m; · exact ⟨c, c.2, 0, by simp, funext fun _ => show c.1 = _ by simp⟩
    refine ⟨1, one_mem _, .single j i a, fun _ _ => by rw [Matrix.single_apply]; split <;> simp [l], funext fun z => ?_⟩
    simp [Shtuka.mono, Matrix.single_apply, ite_and, apply_ite (DFunLike.coe (z.entry _ _))]

def trans (E : Descent n t u) (l : s ≤ t) (k : t ≤ u) : Descent n s u where
  ι := D.ι × E.ι
  basis a := D.basis a.1 * E.basis a.2
  proj a := (D.proj a.1).comp (E.proj a.2)
  C := D.C * E.C
  basis_eq p := by
    obtain ⟨⟨_, a, _, b, x⟩, _, c, _, d, y⟩ := And.intro (D.basis_eq p.1) (E.basis_eq p.2)
    rw [x, y]; exact ⟨_, mul_mem (k.1 a) c, _, fun i j => norm_add_le' ((b i j).trans (pow_le_pow_right₀ ell_gt.le k.2)) (d i j), mono_mul ..⟩
  basis_le _ z := (nnnorm_mul_le ..).trans (mul_le_one' (D.basis_le _ z) (E.basis_le _ z))
  proj_mem _ _ m := D.proj_mem _ (E.proj_mem _ m)
  proj_mul a g f m := by simp [E.proj_mul _ _ (Stage.functions_mono l m), D.proj_mul _ _ m]
  proj_basis a b := by by_cases e : a.2 = b.2 <;> simp [E.proj_mul _ _ (t.polynomials_le_functions (D.basis_mem _)), proj_basis, e, Prod.ext_iff]
  sum_eq m := by simp [Fintype.sum_prod_type_right, ← mul_assoc, ← Finset.sum_mul, D.sum_eq (E.proj_mem _ m), E.sum_eq m]
  proj_le a f z B h := (D.proj_le _ fun _ _ c => E.proj_le _ fun _ _ d => let ⟨_, d, _⟩ := d.anti l; h _ _ (d.trans c)).trans (mul_assoc ..).ge
  proj_mono _ _ _ c e := D.proj_polys _ (E.proj_mono _ c e)

abbrev Deck (n d : ℕ) := Fin n × Fin n → ZMod (ℓ ^ d)

variable (n) in
theorem kummer (𝕜 : Coef) (k d : ℕ) : Nonempty (Descent n (𝕜, k) (𝕜, k + d)) := by
  have ω := (Roots.primitive_unity (K := Cl)).root d
  let ψ := AddChar.zmodChar _ ω.pow_eq_one
  have P : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root _ ω
  let T (b : Deck n d) (z : Pt n) := z.shift (.of fun i j => (b (i, j)).val * ℓ ^ k)
  have Z (b z p) : zeta (k + d) p (T b z) = zeta (k + d) p z * ψ (b p) := by
    simp only [ψ, AddChar.zmodChar_apply, ← Roots.apply_nat_mul]
    exact congrArg (zeta (k + d) p z * (Roots.unity : Roots Cl) ·) (by simp [pow_add, field, -ZMod.natCast_val])
  have nat (m : ℕ) : ‖(m : ℚ_[ℓ])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ..
  have C (b z) : Stage.Conj (𝕜, k) 1 z (T b z) := Stage.conj_shift z fun i j => by simpa [-ZMod.natCast_val] using nat _
  let E (e : Deck n d) : Matrix _ _ ℚ_[ℓ] := .of fun j i => (e (i, j)).val * (ℓ : ℚ_[ℓ])⁻¹ ^ (k + d)
  have L (e i j) : ‖E e i j‖ ≤ (ℓ : ℝ) ^ (k + d) := by
    simp only [E, Matrix.of_apply]; grw [norm_mul, nat, norm_pow]; simp
  obtain ⟨m, M⟩ : ∃ m : Deck n d → Pt n → Cl, ∀ e, m e = Shtuka.mono (E e) := ⟨_, fun _ => rfl⟩
  have V (e z) : m e z = ∏ p, zeta (k + d) p z ^ (e p).val := by simp only [M, Shtuka.mono, E, Matrix.of_apply, Roots.apply_nat_mul, Fintype.prod_prod_type_right, zeta]
  have U (e z) : ‖m e z‖₊ = 1 := NNReal.eq (by simp [M])
  have O (e z) : m e z ≠ 0 := ne_of_le one_pos (U e z).ge
  have S (e b z) : m e (T b z) = m e z * ∏ p, ψ (e p * b p) := by simp [V, Z, mul_pow, Finset.prod_mul_distrib, ← AddChar.map_nsmul_eq_pow]
  obtain ⟨N, o, R⟩ : ∃ N : Cl, N ≠ 0 ∧ ∀ e : Deck n d, ∑ b : Deck n d, ∏ p, ψ (b p * e p) = if e = 0 then N else 0 := ⟨∏ _ : Fin n × Fin n, ℓ ^ d, by simp, fun e => by
    rw [← Fintype.prod_sum fun p b => ψ (b * e p)]; simp [AddChar.sum_mulShift _ P, Fintype.prod_ite_zero, funext_iff, -Finset.prod_const]⟩
  let π (e : Deck n d) : (Pt n → Cl) →+ Pt n → Cl := .mk' (fun f z => N⁻¹ * ∑ b, f (T b z) / m e (T b z)) fun f g => by ext; simp [add_div, Finset.sum_add_distrib, mul_add]
  have A (e f z) : π e f z = N⁻¹ * ∑ b, f (T b z) / m e (T b z) := rfl
  have mul (e) {g} (f) (i : g ∈ Stage.fns n (𝕜, k)) : π e (g * f) = g * π e f := by ext; simp [A, i (C _ _), mul_div_assoc, ← Finset.mul_sum, mul_left_comm]
  have dual (a e) : π a (m e) = if a = e then 1 else 0 := funext fun z => by
    simp only [A, S, mul_div_mul_comm, ← Finset.mul_sum, ← Finset.prod_div_distrib, ← AddChar.map_sub_eq_div, ← sub_mul, mul_comm (_ - _ : ZMod _)]
    erw [R (e - a)]; by_cases h : e = a <;> simp [sub_eq_zero, h, O, o, Ne.symm]
  refine ⟨⟨Deck n d, m, π, ‖N⁻¹‖₊, fun e => ⟨1, one_mem _, _, L e, by simp [M]⟩, fun e z => (U e z).le, fun e f i τ y z c => ?_, mul, dual, fun {f} i => funext fun z => ?_, fun e f z B h => ?_, fun a c e i l => ?_⟩⟩
  · have H (b p) : ∃ c, zeta (k + d) p z * ψ c = τ (zeta (k + d) p (T b y)) := by
      have W (z : Pt n) : zeta (k + d) p z ^ ℓ ^ d = zeta k p z := by simp [zeta, ← Roots.apply_nat_mul, pow_add, mul_comm ((ℓ : ℚ_[ℓ]) ^ d)]
      obtain ⟨j, -, e⟩ := ω.eq_pow_of_pow_eq_one (ξ := τ (zeta (k + d) p (T b y)) / zeta (k + d) p z) (by
        rw [div_pow, ← map_pow, W, W, C b y p, c p]; simp [zeta])
      exact ⟨j, by rw [AddChar.zmodChar_apply', e, mul_div_cancel₀ _ (Roots.apply_ne_zero _ _)]⟩
    choose φ H using H
    have I : Function.Injective φ := fun a b e => funext fun p => sub_eq_zero.1 ((P.zmod_char_eq_one_iff _ _).1 (by
      have := τ.injective ((H a p).symm.trans (e ▸ H b p))
      rw [Z, Z] at this
      rw [AddChar.map_sub_eq_div, mul_left_cancel₀ (Roots.apply_ne_zero _ _) this, div_self (ψ.val_isUnit _).ne_zero]))
    have K (b) : Stage.Conj (𝕜, k + d) τ (T b y) (T (φ b) z) := fun p => (Z ..).trans (H b p)
    rw [A, A, ← I.bijective_of_finite.sum_comp]
    simp [i (K _), M, Stage.polynomials_le_functions (𝕜, k + d) (Stage.mono_mem (L e)) (K _), ← (R 0).trans (ite_eq_left rfl)]
  · have W (e b) : f (T b z) / m e (T b z) * m e z = f (T b z) * ∏ p, ψ (e p * (-b) p) := by simp [S, AddChar.map_neg_eq_inv, field, O e z]
    simp only [Finset.sum_apply, Pi.mul_apply, A, mul_assoc, ← Finset.mul_sum, Finset.sum_mul, W]
    rw [Finset.sum_comm]; simp only [← Finset.mul_sum, R]
    simp [@i 1 z (T 0 z) fun p => by simp [Z], field]
  · exact nnnorm_mul_le_of_le le_rfl (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun b _ => by simpa [U] using h _ _ (C b z).symm)
  · choose b x y using fun p : _ × _ => exists_nat_near (a := ℓ ^ (k + d) * e p.2 p.1) (by rw [norm_mul, norm_pow]; simpa [inv_mul_le_one₀ (pow_pos ell_gt_zero _)] using l _ _) d
    have g := Subalgebra.mul_mem _ (Stage.const_mem_polys (s := (𝕜, k)) i) <| Stage.mono_mem (a := e - E (b ·)) fun j i => by
      convert norm_mul_le_of_le (y (i, j)) (le_refl ‖(ℓ : ℚ_[ℓ])⁻¹ ^ (k + d)‖) using 2
      · simp only [E, Matrix.sub_apply, Matrix.of_apply, ZMod.val_cast_of_lt (x _)]; simp [field]
      · simp [pow_add, field]
    have := mul a (m (b ·)) (Stage.polynomials_le_functions _ g)
    convert this ▸ mul_mem g (show π a (m (b ·)) ∈ _ by rw [dual]; split <;> simp) using 2
    ext; simp [M, mul_assoc, ← Shtuka.mono_add]

section

variable {𝕜 𝕃 : Coef} {E : Type} [Field E] [Algebra 𝕜.field E] (v : E →ₐ[𝕜.field] Cl)

theorem exists_lift (σ : E →ₐ[𝕜.field] Cl) : ∃ τ : Cl ≃ₐ[𝕜.field] Cl, ∀ x, τ (v x) = σ x :=
  let := v.toRingHom.toAlgebra
  ⟨.ofBijective (σ.liftNormal Cl) (AlgHom.normal_bijective ..), σ.liftNormal_commutes Cl⟩

variable [FiniteDimensional 𝕜.field E]

theorem exists_basis : ∃ β : Module.Basis (E →ₐ[𝕜.field] Cl) 𝕜.field E, ∀ a, ‖v (β a)‖₊ ≤ 1 := by
  have β := (Module.finBasis 𝕜.field E).reindex (Fintype.equivFinOfCardEq (AlgHom.card 𝕜.field E Cl)).symm
  obtain ⟨N, h⟩ := (eventually_all.2 fun a => eventually_pow_lt inv_ell_lt ‖v (β a)‖₊ one_pos).exists
  exact ⟨β.unitsSMul fun _ => .mk0 (ℓ ^ N) (by simp), fun a => by simpa [Module.Basis.unitsSMul_apply, Algebra.smul_def] using (h a).le⟩

variable (n) in
theorem galois (mem : ∀ c, c ∈ 𝕃 ↔ ∃ x, v x = c) (k : ℕ) : Nonempty (Descent n (𝕜, k) (𝕃, k)) := by
  classical
  choose T H using exists_lift v
  obtain ⟨β, U⟩ := exists_basis v
  obtain ⟨γ, X⟩ : ∃ γ : _ → E, (Matrix.of fun a σ : E →ₐ[𝕜.field] Cl => σ (γ a)) * .of (fun σ a : E →ₐ[𝕜.field] Cl => σ (β a)) = 1 := ⟨β.traceDual, by
    ext a b; simp only [Matrix.mul_apply, Matrix.of_apply, ← map_mul]
    rw [← trace_eq_sum_embeddings, β.trace_traceDual_mul]; simp [Matrix.one_apply, eq_comm]⟩
  have key {f τ ρ x y z} (m : f ∈ Stage.fns n (𝕃, k)) (a : Stage.Conj (𝕜, k) τ x z) (b : Stage.Conj (𝕜, k) ρ y z) (e : ∀ c, τ (v c) = ρ (v c)) : τ (f x) = ρ (f y) :=
    (ρ.eq_symm_apply.1 (@m (.ofRingEquiv (f := (ρ⁻¹ * τ).toRingEquiv) fun c => ρ.symm_apply_eq.2 (let ⟨x, h⟩ := (mem c).1 c.2; show τ c.1 = ρ c.1 from h ▸ e x))
      x y (a.trans b.symm))).symm
  have C (σ) (z : Pt n) : Stage.Conj (𝕜, k) (T σ) (z.conj (T σ)⁻¹) z := (Stage.conj_conj (𝕜, k) (T σ)⁻¹ z).symm
  obtain ⟨π, A⟩ : ∃ π : _ → (Pt n → Cl) →+ Pt n → Cl, ∀ a f z, π a f z = ∑ σ : E →ₐ[𝕜.field] Cl, σ (γ a) * T σ (f (z.conj (T σ)⁻¹)) :=
    ⟨fun a => .mk' (fun f z => ∑ σ : E →ₐ[𝕜.field] Cl, σ (γ a) * T σ (f (z.conj (T σ)⁻¹))) fun f g => by ext; simp [mul_add, Finset.sum_add_distrib], fun _ _ _ => rfl⟩
  have mul (a) {g} (f) (i : g ∈ Stage.fns n (𝕜, k)) : π a (g * f) = g * π a f := by ext; simp [A, ← i (C _ _), Finset.mul_sum, mul_left_comm]
  obtain ⟨K, L⟩ := Finite.exists_le fun p : _ × (E →ₐ[𝕜.field] Cl) => ‖p.2 (γ p.1)‖₊
  refine ⟨⟨_, fun a _ => v (β a), π, K, fun a => ⟨_, (mem _).2 ⟨β a, rfl⟩, 0, by simp, by ext; simp⟩, fun a _ => U a, fun a f i τ y z c => ?_, mul,
    fun a b => funext fun z => ?_, fun {f} i => funext fun z => ?_, fun a f z B h => ?_, fun a c e i l => ?_⟩⟩
  · have I : Function.Injective fun σ : E →ₐ[𝕜.field] Cl => τ.toAlgHom.comp σ := fun _ _ e => AlgHom.ext fun x => τ.injective congr($e x)
    rw [A, A, ← I.bijective_of_finite.sum_comp, map_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [key i (C _ z) ((C σ y).trans c) (by simp [H]), map_mul]; rfl
  · simpa [A, H, Matrix.mul_apply, Matrix.one_apply, ite_apply] using Matrix.ext_iff.2 X a b
  · have Y := Matrix.ext_iff.2 (mul_eq_one_comm.1 X) v
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at Y
    simp only [Finset.sum_apply, mul_comm (π _ f), Pi.mul_apply, A, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]; simp only [← Finset.sum_mul, Y, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    exact key (ρ := 1) i (C v z) (.refl z) (H v)
  · rw [A]; exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun σ _ => nnnorm_mul_le_of_le (L (a, σ)) ((nnnorm_gal ..).trans_le (h _ _ (C σ z)))
  · have m := Stage.mono_mem (s := (𝕜, k)) l
    obtain ⟨c, rfl⟩ := (mem c).1 i
    rw [show v c • Shtuka.mono e = Shtuka.mono e * fun _ : Pt n => v c from funext fun _ => mul_comm .., mul _ _ (Stage.polynomials_le_functions _ m)]
    refine mul_mem m ?_
    convert Stage.const_mem_polys (s := (𝕜, k)) (c := algebraMap _ _ (Algebra.trace 𝕜.field E (γ a * c))) (Subtype.prop _)
    simp only [A, H, trace_eq_sum_embeddings, map_mul]

end

theorem analytic {Y f} (k : s.Fixes (· ∈ Y)) (h : t.Analytic Y f) (a) : s.Analytic Y (D.proj a f) := .of_near fun ε p => by
  have le {f B} (h : ∀ z ∈ Y, ‖f z‖₊ ≤ B) (a z) (m : z ∈ Y) := D.proj_le a (f := f) fun _ y c => h y (cast (k c) m)
  obtain ⟨δ, o, l⟩ := exists_pos_mul_lt p D.C
  obtain ⟨g, x, d, y, b⟩ := h δ o
  refine ⟨D.proj a (g / d), ?_, fun z m => by simpa using (le (f := f - g / d) (fun z m => (b z m).2) a z m).trans l.le⟩
  let M : Matrix D.ι D.ι (s.polys n) := .of fun a b => ⟨_, D.proj_polys a (mul_mem (D.basis_mem b) y)⟩
  let φ (z) : s.polys n →+* Cl := (Pi.evalRingHom (fun _ => Cl) z).comp (s.polys n).val.toRingHom
  have E {g z} (i : g ∈ t.polys n) (m : z ∈ Y) : ((φ z).mapMatrix M).mulVec (D.proj · (g / d) z) = (D.proj · g z) := funext fun a => by
    have j : g / d ∈ t.fns n := fun _ _ _ c => by simp [t.polynomials_le_functions i c, t.polynomials_le_functions y c]
    have := le (f := (∑ b, D.proj b (g / d) * D.basis b) * d - g) (B := 0) (fun z m => by rw [D.sum_eq j]; simp [ne_of_le one_pos (b z m).1]) a z m
    simpa [Finset.sum_mul, mul_assoc, D.proj_mul _ _ (D.proj_mem _ j), sub_eq_zero, Matrix.mulVec, dotProduct, φ, M, mul_comm (D.proj _ (g / d) z)] using this
  let N : Matrix D.ι D.ι (bdd s.1 Y) := .of fun a c => ⟨D.proj a (D.basis c / d), let ⟨_, _, l⟩ := Stage.polys_bdd (D.basis_mem c)
    mem_bdd (le (fun z m => (nnnorm_div ..).trans_le ((div_le_self zero_le (b z m).1).trans (l z trivial))) a)⟩
  obtain ⟨C, q, B⟩ := N.det.2
  have L (z) (m : z ∈ Y) : C⁻¹ ≤ ‖φ z M.det‖₊ := by
    have : (φ z).mapMatrix M * (((Pi.evalRingHom (fun _ => Cl) z).comp (bdd s.1 Y).val.toRingHom).mapMatrix N) = 1 := by
      ext a c; exact congr($(E (D.basis_mem c) m) a).trans (by simp [proj_basis, Matrix.one_apply, ite_apply])
    have := congr(‖($this).det‖₊)
    rw [Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det, Matrix.det_one, nnnorm_one] at this
    exact (inv_le_iff_one_le_mul₀ q).2 (this.ge.trans (nnnorm_mul_le_of_le le_rfl (B z m)))
  refine (((Stage.Analytic.of_polys M.det.2).inv (inv_pos.2 q) L).mul (.of_polys (M.adjugate.mulVec (fun b => ⟨_, D.proj_polys b x⟩) a).2)).congr fun z m => ?_
  refine (inv_mul_eq_iff_eq_mul₀ (ne_of_le (inv_pos.2 q) (L z m))).2 (((φ z).map_mulVec ..).trans ?_)
  change ((φ z).mapMatrix _).mulVec (D.proj · g z) a = _
  rw [← E x m, Matrix.mulVec_mulVec, RingHom.map_adjugate, Matrix.adjugate_mul, ← RingHom.map_det, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl

end Descent

variable (n) in
theorem exists_descent (l : s ≤ t) : Nonempty (Descent n s t) := by
  obtain ⟨𝕃, j⟩ := t
  obtain ⟨d, rfl : j = _⟩ := Nat.exists_eq_add_of_le l.2
  let E := IntermediateField.extendScalars (F := s.1.field) (E := 𝕃.field) l.1
  have : FiniteDimensional ℚ_[ℓ] E := 𝕃.finite
  have := FiniteDimensional.right ℚ_[ℓ] s.1.field E
  obtain ⟨G⟩ := Descent.galois n (𝕃 := 𝕃) E.val (fun c => ⟨fun m => ⟨⟨c, m⟩, rfl⟩, fun ⟨x, e⟩ => e ▸ x.2⟩) (s.2 + d)
  exact ⟨(Descent.kummer n s.1 s.2 d).some.trans G ⟨le_rfl, l.2⟩ ⟨l.1, le_rfl⟩⟩

theorem Stage.descend (l : s ≤ t) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → Cl) (c : ι → Matrix (Fin n) (Fin n) ℚ_[ℓ]) (C : ℝ≥0), ∀ f ∈ t.fns n, ∃ g : ι → Pt n → Cl,
    f = ∑ b, e b • (Shtuka.mono (c b) * g b) ∧ ∀ b, g b ∈ s.fns n ∧ (∀ z B, (∀ τ y, s.Conj τ z y → ‖f y‖₊ ≤ B) → ‖g b z‖₊ ≤ C * B) ∧
      ∀ Y, s.Fixes (· ∈ Y) → t.Analytic Y f → s.Analytic Y (g b) := by
  obtain ⟨D⟩ := exists_descent n l
  choose e _ c _ h using D.basis_eq
  exact ⟨_, D.fintype, e, c, D.C, fun f m => ⟨(D.proj · f), (D.sum_eq m).symm.trans (by simp [h, mul_comm]), fun b =>
    ⟨D.proj_mem b m, fun z B h => D.proj_le b fun _ _ c => h _ _ c.symm, fun Y k a => D.analytic k a b⟩⟩⟩

end SteinbergForms.Leaf
