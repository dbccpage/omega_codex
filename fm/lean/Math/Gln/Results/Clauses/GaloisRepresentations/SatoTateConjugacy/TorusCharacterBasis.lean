import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.FreelyPermutedCharacters
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Chebotarev

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Function Matrix

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)

namespace Torus

theorem diag {Z : Type} [Group Z] {m : ℕ} (Y N : Subgroup Z) (nN : N.Normal) (ξ : N → ℂ) (τ : Y → Matrix (Fin m) (Fin m) ℂ) (s : Fin m → Z)
    (d : ∀ (z : Y) (u : Fin m → N), (∀ i, (u i).val = s i * z.val * (s i)⁻¹) → τ z = diagonal fun i => ξ (u i)) :
    (∀ i (z : Y) (u : N), u.val = s i * z * (s i)⁻¹ → τ z i i = ξ u) ∧ ∀ z z' : Y, z.val ∈ N → z'.val ∈ N → τ z * τ z' = τ z' * τ z := by
  have e (z : Y) (h : z.val ∈ N) := d z (fun i => ⟨_, nN.conj_mem _ h (s i)⟩) fun _ => rfl
  refine ⟨fun i z u h => ?_, fun z z' h h' => by rw [e z h, e z' h']; exact commute_diagonal _ _⟩
  rw [e z (by simpa [h, mul_assoc] using nN.conj_mem' _ u.2 (s i)), diagonal_apply_eq]
  exact congrArg ξ (Subtype.ext h.symm)

theorem sum_mul {n m : ℕ} (A A' : Matrix (Fin n) (Fin n) ℂ) (B B' : Matrix (Fin m) (Fin m) ℂ) : sum A B * sum A' B' = sum (A * A') (B * B') := by
  simp [sum, fromBlocks_multiply]
theorem sum_left {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) (i) : sum A B (Fin.castAdd m i) (Fin.castAdd m i) = A i i := by simp [sum]
theorem sum_right {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) (i) : sum A B (Fin.natAdd n i) (Fin.natAdd n i) = B i i := by simp [sum]

theorem whole (D : Datum) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (Y : Subgroup GQ) (f : Y.comap D.gal →* G) (df : DenseRange f) (δ : G →* GQ)
    (hδ : ∀ z, δ (f z) = D.gal z) (lift : ∀ g, ∃ z : Y.comap D.gal, δ g = D.gal z) (Q N H : Subgroup GQ) (two : Q.index = 2) (cQ : D.gal D.j ∉ Q) (nN : N.Normal) (HN : H ≤ N) (NQ : N ≤ Q) (HY : H ≤ Y)
    (oH : IsOpen (H.comap δ : Set G)) (P : Subgroup G) (hP : ∀ u, u ∈ P ↔ δ u ∈ Q) (inv : ∀ h, IsOdd D h → (∀ x, ∀ v ∈ H, h (x * v) = h x) → ∀ x, ∀ v ∈ N, h (v * x) = h x)
    (h₁ h₂ : GQ → ℤ) (o₁ : IsOdd D h₁) (p₁ : ∀ x, Even (h₁ x - 0)) (v₂ : ∀ x ∈ N, h₁ x = 2) (v₀ : ∀ x ∈ Q, x ∉ N → h₁ x = 0) (p₂ : ∀ x, Even (h₂ x - 1))
    (ξ₁ : N.comap D.gal →ₜ* Circle) (ξ₂ : Q.comap D.gal →ₜ* Circle) (t₁ : HasType ξ₁ h₁) (t₂ : HasType ξ₂ h₂) {m : ℕ} (s₁ : Fin m → D.Z) (u₁ : ∀ y, ∃! i, D.gal (s₁ i * y⁻¹) ∈ N)
    (e₁ : Fin m → G → ℂ) (c₁ : ∀ i, Continuous (e₁ i)) (d₁ : ∀ i (z : Y.comap D.gal) (u : N.comap D.gal), u.val = s₁ i * z * (s₁ i)⁻¹ → e₁ i (f z) = ξ₁ u)
    (s₂ : D.Z) (e₂ : G → ℂ) (c₂ : Continuous e₂) (d₂ : ∀ (z : Y.comap D.gal) (u : Q.comap D.gal), u.val = s₂ * z * s₂⁻¹ → e₂ (f z) = ξ₂ u)
    (κ : D.Z → ℂˣ → Subgroup.connectedComponentOfOne G) (hκ : ∀ x t (z : Y.comap D.gal), z.val = x⁻¹ * D.ι t * x → (κ x t).val = f z)
    (low : ∀ u ∈ Subgroup.connectedComponentOfOne G, δ u = 1) (neg : ∀ x, κ x (-1) = κ 1 (-1))
    (types : ∀ χ : Subgroup.connectedComponentOfOne G →ₜ* Circle, ∃ h : GQ → ℤ, (∀ x (t : ℂˣ), (χ (κ x t) : ℂ) = ((t : ℂ) / ‖(t : ℂ)‖) ^ h (D.gal x)) ∧ IsOdd D h ∧ (h = 0 → χ = 1))
    (fixed : ∀ (χ : Subgroup.connectedComponentOfOne G →ₜ* Circle) (z : Y.comap D.gal) a a', D.gal z ∈ H → a'.val = (f z)⁻¹ * a.val * f z → χ a' = χ a) :
    ∃ (ε : P) (η : P →ₜ* Circle), Torus P ε.val ∧ (η ε : ℂ) = -1 := by
  classical
  have up (M : Subgroup GQ) (x t) : x⁻¹ * D.ι t * x ∈ M.comap D.gal := by simp [D.ι_gal]
  have k (x t) := hκ x t ⟨_, up Y x t⟩ rfl
  have conj (x t) (z : Y.comap D.gal) : (κ (x * z) t).val = (f z)⁻¹ * κ x t * f z := by
    rw [k x, ← map_inv, ← map_mul, ← map_mul]
    exact hκ _ _ _ (by simp [mul_assoc])
  have val (M : Subgroup GQ) (ξ : M.comap D.gal →ₜ* Circle) (h) (ty : HasType ξ h) (s : D.Z) (e : G → ℂ)
      (d : ∀ (z : Y.comap D.gal) (u : M.comap D.gal), u.val = s * z * s⁻¹ → e (f z) = ξ u) (x) (t : ℂˣ) : e (κ x t) = ((t : ℂ) / ‖(t : ℂ)‖) ^ h (D.gal x * (D.gal s)⁻¹) := by
    rw [k, d _ ⟨_, up M (x * s⁻¹) t⟩ (by simp [mul_assoc]), ty _ t _ rfl, map_mul, map_inv]
  have odd (h) (o : IsOdd D h) (x) : h (D.gal D.j * x) = -h x := by simpa using o 1 x
  have oW : IsOpen (N.comap δ : Set G) := Subgroup.isOpen_mono (Subgroup.comap_mono HN) oH
  have WP : N.comap δ ≤ P := fun u h => (hP u).2 (NQ h)
  have AW : Subgroup.connectedComponentOfOne G ≤ N.comap δ := fun u h => Subgroup.mem_comap.2 (low u h ▸ N.one_mem)
  let b := (Fintype.equivFin {i // D.gal (s₁ i) ∈ Q}).symm
  have su (y) (hy : y ∈ Q) : ∃! j, D.gal (s₁ (b j)) * y⁻¹ ∈ N := by
    obtain ⟨y, rfl⟩ := D.onto y
    obtain ⟨i, hi, un⟩ := u₁ y
    simp only [map_mul, map_inv] at hi un
    refine ⟨b.symm ⟨i, (Q.mul_mem_cancel_right (inv_mem hy)).1 (NQ hi)⟩, by simpa using hi, fun j hj => b.eq_symm_apply.2 (Subtype.ext (un _ hj))⟩
  obtain ⟨a, θ, θ', nW, free, hθ, laws⟩ := theta D.gal _ f df δ hδ N nN (N.comap δ) (fun _ => Iff.rfl) oW ξ₁.toMonoidHom lift Q P hP (fun j => s₁ (b j)) (fun j => (b j).2) su
    (fun j => e₁ (b j)) (fun _ => c₁ _) (fun _ => d₁ _) _ AW
  obtain ⟨η, hη⟩ := entry D.gal _ f df δ hδ Q (Q.normal_of_index_eq_two two) P hP (Subgroup.isOpen_mono WP oW) ξ₂.toMonoidHom s₂ e₂ c₂ d₂
  have vθ (j x t) := (hθ j (κ x t)).2.trans (val N ξ₁ h₁ t₁ _ _ (d₁ (b j)) x t)
  refine ⟨⟨κ 1 (-1), WP (AW (κ 1 (-1)).2)⟩, η, ⟨(κ 1 (-1)).2, fun g _ => ?_, ?_, N.comap δ, _, a, θ, WP, oW, fun g _ => nW g, free,
    fun j => ⟨(laws j).1, Circle.ext ((vθ j 1 (-1)).trans ?_), (laws j).2⟩, fun χ hχ => ?_⟩, (hη _).trans ((val Q ξ₂ h₂ t₂ _ _ d₂ 1 (-1)).trans ?_)⟩
  · refine df.induction_on (p := fun g => g * (κ 1 (-1)).val = (κ 1 (-1)).val * g) g (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) fun z => ?_
    have := conj 1 (-1) z
    rw [neg, mul_assoc, eq_inv_mul_iff_mul_eq] at this
    exact this
  · show (κ 1 (-1)).val * (κ 1 (-1)).val = 1
    rw [k, ← map_mul, ← f.map_one]
    exact congrArg f (Subtype.ext (by simp [← map_mul]))
  · rw [phase_neg, Even.neg_one_zpow (by simpa using p₁ _)]
    rfl
  · simp only [← fun j x => (hθ j x).1]
    refine basis D.gal D.onto (D.gal D.j) Q N (fun x hx => ⟨(D.gal D.j)⁻¹ * x, by simp [Subgroup.mul_mem_iff_of_index_two two, hx, cQ], by simp⟩) _ (fun j => (b j).2) su h₁ (odd _ o₁) v₂ v₀
      (fun t : ℂˣ => (t : ℂ) / ‖(t : ℂ)‖) phase_ne (fun _ _ => zpow_inj) (-1) phase_neg κ θ' (fun j x t => (hθ j _).1 ▸ vθ j x t) (fun ψ => ?_) χ fun x => hχ _ (congrArg Subtype.val (neg x))
    obtain ⟨h, ty, o, z⟩ := types ψ
    refine ⟨h, ty, odd h o, inv h o fun x v hv => zpow_inj fun t => ?_, z⟩
    obtain ⟨x, rfl⟩ := D.onto x
    obtain ⟨v, rfl⟩ := D.onto v
    rw [← map_mul, ← ty, ← ty, fixed ψ ⟨v, HY hv⟩ _ _ hv (conj x t ⟨v, HY hv⟩)]
  · rw [phase_neg, Odd.neg_one_zpow (by simpa using (p₂ _).add_one)]

end Torus

theorem s_torus (G : St_generic) (mk : St_make) (ind : St_induce) (bl : St_blocks) (ty : St_types) (fx : St_fixed) : St_torus := fun D all k _ n ρ L q c γ Q F Γ _ ⟨oQ, two, cQ⟩ => by
  have := (G k).2.1
  have := F.finite
  have nQ := Q.normal_of_index_eq_two two
  obtain ⟨H, r, nH, oH, HQ, HL, hr, oV⟩ := Torus.exists_normal c L Q oQ
  obtain ⟨N, h₁, h₂, nN, HN, NQ, inv, ⟨i₁, p₁, o₁⟩, v₂, v₀, i₂, p₂, o₂⟩ := Torus.exists_types _ (by rw [← map_mul, D.j_sq, D.ι_gal]) Q H two cQ nH HQ
  have oN := Subgroup.isOpen_mono HN oH
  obtain ⟨ξ₁, t₁⟩ := mk D all N h₁ 0 oN i₁ p₁ o₁
  obtain ⟨ξ₂, t₂⟩ := mk D all Q h₂ 1 oQ i₂ p₂ o₂
  obtain ⟨m₁, τ₁, s₁, u₁, d₁, M₁⟩ := ind D k N ξ₁ nN oN
  obtain ⟨m₂, τ₂, s₂, u₂, d₂, M₂⟩ := ind D k Q ξ₂ nQ oQ
  obtain ⟨d₁, c₁⟩ := Torus.diag _ _ (nN.comap D.gal) (fun u => ξ₁ u) (fun z => (τ₁ z).val) s₁ d₁
  obtain ⟨d₂, c₂⟩ := Torus.diag _ _ (nQ.comap D.gal) (fun u => ξ₂ u) (fun z => (τ₂ z).val) s₂ d₂
  obtain ⟨i, -⟩ := u₂ 1
  obtain ⟨τ, sτ, Mτ, -⟩ := bl D k m₁ m₂ τ₁ τ₂
  refine ⟨_, τ, Mτ (M₁ _ _ t₁ p₁) (M₂ _ _ t₂ p₂), fun ρ' sρ Mρ P hP => ?_⟩
  obtain ⟨κ, hκ, low, neg, types⟩ := ty D all k _ ρ' c γ Γ Mρ
  have rγ (z) : r (γ z) = D.gal z := AlgEquiv.ext fun a => c.injective ((hr _ a).symm.trans (Γ.apply z a))
  have ce (j) : Continuous fun u : image (ρ'.prod γ) => u.val.1.val j j := ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).matrix_elem j j
  have en (z j) : (ρ' z).val (Fin.natAdd n j) (Fin.natAdd n j) = sum (τ₁ z).val (τ₂ z).val j j := by rw [sρ z, Torus.sum_right, sτ z]
  refine Torus.whole D (CharactersWithLocalConditions.Gal k) (toImage (ρ'.prod γ)).toMonoidHom (dense_toImage _) (r.comp ((MonoidHom.snd _ _).comp (image _).subtype)) rγ
    (fun g => (Γ.onto g.val.2).imp fun z e => (congrArg r e).symm.trans (rγ z)) Q N H two cQ nN HN NQ
    (fun g h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => HL g h a (L.algebraMap_mem ⟨a, ha⟩))
    (oV.preimage (continuous_snd.comp continuous_subtype_val)) P (fun u => (Γ.onto u.val.2).elim fun z e => (hP u z e).trans (by rw [← rγ, e]; rfl)) inv h₁ h₂ o₁ p₁ v₂ v₀ p₂ ξ₁ ξ₂ t₁ t₂ s₁ u₁
    _ (fun j => ce (Fin.natAdd n (Fin.castAdd m₂ j))) (fun j z u e => ((en z _).trans (Torus.sum_left _ _ j)).trans (d₁ j z u e))
    (s₂ i) _ (ce (Fin.natAdd n (Fin.natAdd m₁ i))) (fun z u e => ((en z _).trans (Torus.sum_right _ _ i)).trans (d₂ i z u e))
    κ hκ (fun u h => (congrArg r ((low u).1 h)).trans r.map_one) neg types (fx D k n _ ρ τ ρ' L q c γ H (all k) F Γ sρ oH HL fun z z' h h' => Subtype.ext ?_)
  show (τ z).val * (τ z').val = (τ z').val * (τ z).val
  rw [sτ z, sτ z', Torus.sum_mul, Torus.sum_mul]
  exact congrArg₂ sum (c₁ z z' (HN h) (HN h')) (c₂ z z' (HQ h) (HQ h'))

end MainClauses.ArithmeticGeometry.Name
