import Gln.GaussianModel.Ramanujan.Laminations.Product.Colours
import Gln.GaussianModel.Ramanujan.Laminations.Product.Pullback
import Gln.GaussianModel.Ramanujan.Laminations.Product.Tensor

noncomputable section

namespace RamanujanBound.Variety.Covering

open CategoryTheory Limits TensorProduct Colours

variable {k K : Type} [Field k] [Field K] {X X' Y : Variety k} {Γ Δ Λ : Type} [Group Γ] [Group Δ] [Group Λ] {C : X.Covering Γ} {C' : X'.Covering Δ}
  {R R' B : Type} [Ring R] [Algebra k R] [Ring R'] [Algebra k R'] [Ring B] [Algebra k B]

namespace Arrow

variable {P : Y.Covering Λ} (f : P.Arrow C) [f.Linear] (u : R →ₐ[k] B)

def embed (φ : C.Germs (X.A ⊗[k] R)) : P.Germs (Y.A ⊗[k] B) := P.mapGerms (u.toLinearMap.baseChange Y.A) (f.back φ)

theorem embed_toGerms (a : X.A) (r : R) : f.embed u (C.toGerms (a ⊗ₜ r)) = P.toGerms (f.ring a ⊗ₜ u r) := by rw [embed, back_toGerms]; rfl

theorem embed_mul (φ ψ) : f.embed u (φ * ψ) = f.embed u φ * f.embed u ψ := by
  rw [embed, back_mul]; exact mapGerms_mul (l := u.toLinearMap.baseChange Y.A) (map_mul (Algebra.TensorProduct.map (.id Y.A Y.A) u)) ..

theorem shift_embed (γ φ) : P.shift γ (f.embed u φ) = f.embed u (C.shift (f.group γ) φ) := by rw [embed, shift_mapGerms, shift_back, embed]

theorem embed_mem {φ g} (h : φ ∈ C.formal (X.const R) g) : f.embed u φ ∈ P.formal (Y.const B) (f.deg g) := mapGerms_const_mem _ (f.back_mem h)

variable {u} in
theorem commute_embed (f' : P.Arrow C') [f'.Linear] {v : R' →ₐ[k] B} (h : ∀ r r', Commute (u r) (v r')) (φ ψ) :
    Commute (f.embed u φ) (f'.embed v ψ) := by
  refine commute_mapGerms (fun m n => ?_) _ _
  induction m with
  | add _ _ a b => rw [map_add]; exact a.add_left b
  | tmul => induction n with
    | add _ _ a b => rw [map_add]; exact a.add_right b
    | tmul => exact .tmul (.all ..) (h ..)

end Arrow

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {𝒞 : Colours Ω} {𝒟 : Colours Ω'} {D : LenCat K} [MulAction Γ Ω] [𝒞.Invariant Γ]
  [MulAction Δ Ω'] [𝒟.Invariant Δ] {p : ℕ} {ι : k →+* K} {F : Fld p} {c : X.Form} {c' : X'.Form} (L : C.Label 𝒞 c ι D F) (L' : C'.Label 𝒟 c' ι L.D' F)

namespace Label

theorem rank_map_col {U W : D} (f : U ⟶ W) (A) : rank (L.T.map f ≫ NatTrans.app (L.ρ (L.col A)) W) = 𝒞.mass A * rank f := by
  conv_lhs => rw [← image.fac f, Functor.map_comp_assoc, rank_epi_comp, NatTrans.naturality, rank_comp_mono, L.rank_col]
  rfl

theorem exists_ring : ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (ρ : B →+* End (L.T.toFunctor ⋙ L'.T.toFunctor)) (u : L.R →ₐ[k] B) (v : L'.R →ₐ[k] B),
    (∀ a b, (∀ W, NatTrans.app (ρ a) W = NatTrans.app (ρ b) W) → a = b) ∧ (∀ r W, NatTrans.app (ρ (u r)) W = L'.T.map (NatTrans.app (L.ρ r) W)) ∧
      ∀ r W, NatTrans.app (ρ (v r)) W = NatTrans.app (L'.ρ r) (L.T.obj W) := by
  let B := End (L.T.toFunctor ⋙ L'.T.toFunctor)
  let _ : Algebra k B := .compHom B ι
  have ext {a b : B} (h : ∀ W, NatTrans.app a W = NatTrans.app b W) : a = b := NatTrans.ext (funext h)
  let u : End L.T.toFunctor →+* B := .mk' (((Functor.whiskeringRight ..).obj L'.T.toFunctor).mapEnd _) fun _ _ => ext fun _ => L'.T.map_add
  let v : End L'.T.toFunctor →+* B := .mk' (((Functor.whiskeringLeft ..).obj L.T.toFunctor).mapEnd _) fun _ _ => rfl
  refine ⟨B, inferInstance, inferInstance, .id B, ⟨u.comp L.ρ, fun a => ext fun W => ?_⟩, ⟨v.comp L'.ρ, fun a => ext fun W => L'.ρ_algebraMap a _⟩,
    fun _ _ => ext, fun _ _ => rfl, fun _ _ => rfl⟩
  exact (L'.T.congr_map (L.ρ_algebraMap a W)).trans ((L'.T.map_smul ..).trans (congrArg (ι a • ·) (L'.T.map_id _)))

theorem prod {P : Y.Covering (Γ × Δ)} (f : P.Arrow C) (f' : P.Arrow C') [f.Linear] [f'.Linear] (h : ∀ γ, f.group γ = γ.1) (h' : ∀ γ, f'.group γ = γ.2) :
    ∃ M : P.Label (𝒞.prod 𝒟) (f.form c * f'.form c') ι D F, M.deg = f.deg L.deg + f'.deg L'.deg := by
  obtain ⟨B, _, _, ρ, u, v, ext, hu, hv⟩ := L.exists_ring L'
  have mul a b W : NatTrans.app (ρ (a * b)) W = NatTrans.app (ρ b) W ≫ NatTrans.app (ρ a) W := by rw [map_mul]; rfl
  have add a b W : NatTrans.app (ρ (a + b)) W = NatTrans.app (ρ a) W + NatTrans.app (ρ b) W := by rw [map_add]; rfl
  have comm r r' : Commute (u r) (v r') := ext _ _ fun W => by rw [mul, mul, hu, hv]; exact (NatTrans.naturality (L'.ρ r') _).symm
  obtain ⟨col, bx, sup⟩ := exists_extension (fun A B => u (L.col A) * v (L'.col B))
    (fun _ d => by rw [← add_mul]; exact congrArg (· * _) (ext _ _ fun W => by rw [add, hu, hu, hu]; exact ((L.rules W).map L'.T.toFunctor).sup d))
    fun _ _ _ d => by rw [← mul_add]; exact congrArg (_ * ·) (ext _ _ fun W => by rw [add, hv, hv, hv]; exact (L'.rules _).sup d)
  have inf S T : col (S ⊓ T) = col T * col S := by
    induction S using prod_induction with
    | sup _ _ d a b => rw [inf_sup_right, sup d, sup (d.mono inf_le_left inf_le_left), a, b, mul_add]
    | box A B => induction T using prod_induction with
      | sup _ _ d a b => rw [inf_sup_left, sup d, sup (d.mono inf_le_right inf_le_right), a, b, add_mul]
      | box A' B' =>
        rw [box_inf, bx, bx, bx, (comm ..).symm.mul_mul_mul_comm]
        exact congrArg₂ _ (ext _ _ fun W => by rw [mul, hu, hu, hu]; exact ((L.rules W).map L'.T.toFunctor).inf ..)
          (ext _ _ fun W => by rw [mul, hv, hv, hv]; exact (L'.rules _).inf ..)
  have top : col ⊤ = 1 := ext _ _ fun W => by
    rw [← box_top, bx, mul, hu, hv, map_one]
    exact (congrArg₂ (· ≫ ·) (L'.rules _).top ((L.rules W).map L'.T.toFunctor).top).trans (Category.id_comp _)
  have rules W : SetRules fun S => NatTrans.app (ρ (col S)) W :=
    ⟨by rw [top, map_one]; rfl, fun _ _ => by rw [inf, mul], fun d => by rw [sup d, add]⟩
  have swap φ ψ φ' ψ' : f.embed u (φ * φ') * f'.embed v (ψ * ψ') = f.embed u φ * f'.embed v ψ * (f.embed u φ' * f'.embed v ψ') := by
    rw [f.embed_mul, f'.embed_mul]; exact (f.commute_embed f' comm φ' ψ).mul_mul_mul_comm ..
  have const a b r r' : f.embed u (C.toGerms (a ⊗ₜ r)) * f'.embed v (C'.toGerms (b ⊗ₜ r')) = P.toGerms ((f.ring a * f'.ring b) ⊗ₜ (u r * v r')) := by
    rw [f.embed_toGerms, f'.embed_toGerms, ← toGerms_mul, Algebra.TensorProduct.tmul_mul_tmul]
  exact ⟨{
    D' := L'.D'
    lies := L'.lies
    T := L.T.trans L'.T
    R := B
    ρ := ρ
    ρ_algebraMap a W := by rw [← v.commutes]; exact (hv ..).trans (L'.ρ_algebraMap ..)
    col := col
    rules := rules
    rank_col W := by
      refine prod_induction (fun A B => ?_) fun _ _ d a b => ((rules W).rank_sup d).trans (by rw [a, b, mass_sup d, add_mul])
      rw [bx, (comm ..).eq, mul, hu, hv, mass_box]
      exact (L'.rank_map_col ..).trans (by rw [L.rank_col]; ring)
    g := (u.toMonoidHom.comp L.g).noncommCoprod (v.toMonoidHom.comp L'.g) fun _ _ => comm ..
    g_col γ := by
      refine prod_induction (fun A B => ?_) fun _ _ d a b => by rw [Colours.smul_sup, sup d, sup ((disjoint_smul γ).2 d), mul_add, a, b, add_mul]
      change u (L.g γ.1) * v (L'.g γ.2) * _ = _ * (u (L.g γ.1) * v (L'.g γ.2))
      simp only [smul_box, bx, (comm _ _).symm.mul_mul_mul_comm, ← map_mul, Label.g_col]
    frame := f.embed u L.frame * f'.embed v L'.frame
    coord := f.embed u L.coord * f'.embed v L'.coord
    deg := f.deg L.deg + f'.deg L'.deg
    frame_mem := mul_mem_formal (f.embed_mem u L.frame_mem) (f'.embed_mem v L'.frame_mem)
    coord_mem := mul_mem_formal (f.embed_mem u L.coord_mem) (f'.embed_mem v L'.coord_mem) (by simp [sub_add_sub_comm])
    frame_shift γ := by
      rw [shift_mul, f.shift_embed, f'.shift_embed, h, h', L.frame_shift, L'.frame_shift, swap, const, f.ring.map_one, f'.ring.map_one, one_mul]; rfl
    coord_shift γ := by
      rw [shift_mul, f.shift_embed, f'.shift_embed, h, h', L.coord_shift, L'.coord_shift, swap, const, f.ring.map_one, f'.ring.map_one, one_mul]; rfl
    frame_coord := by rw [← swap, L.frame_coord, L'.frame_coord, const, map_one u, map_one v, one_mul]; rfl
    coord_frame := by rw [← swap, L.coord_frame, L'.coord_frame, const, map_one u, map_one v, one_mul]; rfl }, rfl⟩

end Label

end RamanujanBound.Variety.Covering
