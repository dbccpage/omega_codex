import Gln.GaussianModel.Ramanujan.Laminations.Symbols.FreeEmbedding
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.MatrixLimit

noncomputable section

namespace RamanujanBound.Symbols

open CategoryTheory TensorProduct Variety Covering

variable {k K Λ M Γ Ω : Type} [Field k] [Field K] {X : Variety k} [Group Γ] {C : X.Covering Γ} [Ring Λ] [Algebra k Λ] [Ring M] [Algebra k M]
  [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] {p : ℕ} {F : Fld p} (ι : k →+* K) {D E : LenCat K} {c s : X.Form}
  {I : ℕ → Type} [∀ e, Fintype (I e)] [∀ e, DecidableEq (I e)] [∀ e, Nonempty (I e)]

variable (Λ Γ 𝒞) in
structure Covariant where
  ρ : Γ →* Λ
  col : 𝒞 → Λ
  top : col ⊤ = 1
  inf (A B) : col (A ⊓ B) = col B * col A
  sup {A B} : Disjoint A B → col (A ⊔ B) = col A + col B
  move (γ B) : col (γ • B) * ρ γ = ρ γ * col B

namespace Covariant

variable (V : Covariant Λ Γ 𝒞) (J : LenFunctor K D E 1) (o : E.Over F)

abbrev coordinates (Φ : C.Factorisation V.ρ c) : C.Coordinates 𝒞 where
  U := Fin Φ.n × Fin Φ.n → Λ
  deg := c.deg
  e A := toMatrix Φ (V.col A)
  e_mem _ := toMatrix_mem Φ _
  e_sup d := by rw [V.sup d, toMatrix_add]
  e_shift γ A := shift_toMatrix Φ (V.move γ A)

variable (I C c) in
def Framed (g : X.G) : Prop := ∃ φ ψ : C.Germs (X.A ⊗[k] Lim Λ I), φ ∈ C.formal (X.const _) g ∧ ψ ∈ C.formal (X.const _) (c.deg - g) ∧
  (∀ γ, C.shift γ φ = constant C (Lim.const I (V.ρ γ)) * φ) ∧ (∀ γ, C.shift γ ψ = ψ * constant C (Lim.const I (V.ρ γ⁻¹))) ∧
    φ * ψ = C.toGerms (c.val ⊗ₜ 1) ∧ ψ * φ = C.toGerms (c.val ⊗ₜ 1)

include o

theorem exists_label {g} (H : V.Framed C c I g) (ρ : ∀ W, Λ →+* End (J.obj W)) (scal : ∀ W z, ρ W (algebraMap k Λ z) = ι z • 𝟙 _)
    (nat : ∀ {W W'} (f : W ⟶ W') x, (ρ W x).asHom ≫ J.map f = J.map f ≫ (ρ W' x).asHom) (rk : ∀ W B, rank (ρ W (V.col B)).asHom = 𝒞.mass B * len W) :
    ∃ L : C.Label 𝒞 c ι D F, L.deg = g := by
  obtain ⟨φ, ψ, hφ, hψ, sφ, sψ, right, left⟩ := H
  obtain ⟨E', S, σ, o, const, nat'⟩ := exists_limit_action I Λ o
  obtain ⟨τ, e⟩ : ∃ τ : Lim Λ I →+* End (J.trans S).toFunctor, ∀ x W, NatTrans.app (τ x) W = σ _ (ρ W) x :=
    ⟨.mk' ⟨⟨fun x => ⟨fun W => σ _ (ρ W) x, fun W W' f => by
      obtain ⟨x, rfl⟩ := Lim.mk_surjective _ x
      exact (nat' _ _ (ρ W) (ρ W') (J.map f) (.id _) (nat f) (Lim.mk I x)).symm⟩, NatTrans.ext (funext fun W => (σ _ (ρ W)).map_one)⟩,
      fun _ _ => NatTrans.ext (funext fun W => (σ _ (ρ W)).map_mul ..)⟩ fun _ _ => NatTrans.ext (funext fun W => (σ _ (ρ W)).map_add ..), fun _ _ => rfl⟩
  simp only [constant_apply] at sφ sψ
  exact ⟨{
    D' := E', lies := o, T := J.trans S, R := Lim Λ I, ρ := τ
    ρ_algebraMap z W := by rw [e, ← Lim.const_algebraMap, const, scal, S.toFunctor.map_smul, S.map_id]; rfl
    col A := Lim.const I (V.col A)
    rules W := ⟨by rw [V.top, map_one, map_one]; rfl, fun A B => by rw [V.inf, map_mul, map_mul]; rfl, fun d => by rw [V.sup d, map_add, map_add]; rfl⟩
    rank_col W A := by rw [e, const]; exact (rank_map S.toFunctor _).trans ((one_mul _).trans (rk W A))
    g := (Lim.const I).toMonoidHom.comp V.ρ
    g_col γ A := by simp [← map_mul, V.move]
    frame := φ, coord := ψ, deg := g, frame_mem := hφ, coord_mem := hψ, frame_shift := sφ, coord_shift := sψ, frame_coord := right, coord_frame := left }, rfl⟩

theorem nonempty_symbols (Φ : C.Factorisation V.ρ c) (move : Γ → M →ₐ[k] M) (col : 𝒞 → M) (ρ : ∀ W : Coloured 𝒞 D, M →+* End (J.obj W.obj))
    (scal : ∀ W z, ρ W (algebraMap k M z) = ι z • 𝟙 _) (colour : ∀ W B, ρ W (col B) = J.map (W.e B))
    (nat : ∀ γ W W' f, W.IsMap γ W' f → ∀ x, (ρ W x).asHom ≫ J.map f = J.map f ≫ (ρ W' (move γ x)).asHom)
    (σ : Λ →ₗ[k] C.Germs (X.A ⊗[k] Lim M I)) (mem : ∀ x, σ x ∈ C.formal (X.const _) s.deg)
    (shift : ∀ γ x, C.shift γ (σ (V.ρ γ * x * V.ρ γ⁻¹)) = change C (Lim.mapₐ I (move γ)).toLinearMap (σ x))
    (symbol : ∀ B, σ (V.col B) = s.val • constant C (Lim.const I (col B))) : Nonempty ((V.coordinates Φ).Symbols (c ^ 2 * s) ι D F) := by
  obtain ⟨E', S, τ, o, const, nat'⟩ := exists_limit_action I M o
  have h₁ u : subst σ (ofMatrix Φ u) ∈ C.formal (X.const _) ((c ^ 2 * s).deg - c.deg) := by
    rw [show (c ^ 2 * s).deg - c.deg = c.deg + s.deg by simp only [Form.deg_mul, Form.deg_pow]; module]
    exact subst_mem σ mem (ofMatrix_mem Φ u)
  have h₂ γ u := shift_subst σ (f := .mulRight k (V.ρ γ⁻¹) ∘ₗ .mulLeft k (V.ρ γ)) (shift γ) (shift_ofMatrix Φ γ u)
  have h₃ B : subst ((subst σ).restrictScalars k ∘ₗ ofMatrix Φ) (toMatrix Φ (V.col B)) = C.toGerms ((c ^ 2 * s).val ⊗ₜ Lim.const I (col B)) := by
    rw [← subst_subst, subst_toMatrix, subst_toGerms, symbol, smul_smul, toGerms_tmul, Form.val_mul, Form.val_pow]
  exact ⟨{
    D' := E', lies := o, T := J.trans S, R := Lim M I
    move γ := (Lim.mapₐ I (move γ)).toLinearMap
    col A := Lim.const I (col A)
    ρ W := ⟨(τ _ (ρ W)).toAddMonoidHom.toAddHom, fun z x => by
      change τ _ _ (z • x) = ι z • τ _ _ x
      rw [Algebra.smul_def, map_mul, ← Lim.const_algebraMap, const, scal, S.toFunctor.map_smul, S.map_id]
      exact smul_one_mul (N := End _) (ι z) _⟩
    ρ_col W A := (const ..).trans (congrArg S.map (colour W A))
    natural {γ W W' f} x m := nat' _ _ (ρ W) (ρ W') (J.map f) (move γ) (nat γ W W' f m) x
    σ := (subst σ).restrictScalars k ∘ₗ ofMatrix Φ, σ_mem := h₁, σ_shift := h₂, σ_e := h₃ }⟩

end Covariant

end RamanujanBound.Symbols
