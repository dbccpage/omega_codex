import Gln.GaussianModel.Ramanujan.Laminations.Product.Colours
import Gln.GaussianModel.Ramanujan.Laminations.Product.Pullback
import Gln.GaussianModel.Ramanujan.Laminations.Product.Tensor

noncomputable section

namespace RamanujanBound

open CategoryTheory TensorProduct Colours

variable {k K : Type} [Field k] [Field K] {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {𝒞 : Colours Ω} {𝒟 : Colours Ω'} {D D' : LenCat K}

abbrev Coloured.first (W : Coloured (𝒞.prod 𝒟) D) : Coloured 𝒞 D :=
  ⟨W.obj, fun B => W.e (box B ⊤), W.rules.comp (inl 𝒞 𝒟), W.bounded.imp fun _ h B => by simpa using h (box B ⊤)⟩

abbrev Coloured.second (W : Coloured (𝒞.prod 𝒟) D) (T : LenFunctor K D D' 1) : Coloured 𝒟 D' :=
  ⟨T.obj W.obj, fun B => T.map (W.e (box ⊤ B)), (W.rules.comp (inr 𝒞 𝒟)).map T.toFunctor,
    W.bounded.imp fun _ h B => by simpa [rank_map T.toFunctor] using h (box ⊤ B)⟩

namespace Variety.Covering

variable {X X' Y : Variety k} {Γ Δ : Type} [Group Γ] [Group Δ] [MulAction Γ Ω] [𝒞.Invariant Γ] [MulAction Δ Ω'] [𝒟.Invariant Δ] {p : ℕ} {ι : k →+* K}
  {F : Fld p}

namespace RandomOps

variable (S : RandomOps Γ 𝒞 ι D F) (S' : RandomOps Δ 𝒟 ι S.D' F)

def prodOp (W : Coloured (𝒞.prod 𝒟) D) : S.R ⊗[k] S'.R →ₛₗ[ι] (S'.T.obj (S.T.obj W.obj) ⟶ S'.T.obj (S.T.obj W.obj)) :=
  TensorProduct.lift (.mk₂'ₛₗ ι ι (fun r r' => S'.T.map (S.ρ W.first r) ≫ S'.ρ (W.second S.T) r') (by simp) (by simp) (by simp) (by simp))

theorem prodOp_tmul (W r r') : S.prodOp S' W (r ⊗ₜ r') = S'.T.map (S.ρ W.first r) ≫ S'.ρ (W.second S.T) r' := rfl

theorem prodOp_natural {γ : Γ × Δ} {W W' : Coloured (𝒞.prod 𝒟) D} {f : W.obj ⟶ W'.obj} (r) (h : W.IsMap γ W' f) :
    S.prodOp S' W r ≫ S'.T.map (S.T.map f) = S'.T.map (S.T.map f) ≫ S.prodOp S' W' (TensorProduct.map (S.move γ.1) (S'.move γ.2) r) := by
  induction r with
  | add _ _ a b => simp only [map_add, Preadditive.add_comp, Preadditive.comp_add, a, b]
  | tmul r r' =>
    have a := S.natural (γ := γ.1) (W := W.first) (W' := W'.first) (f := f) r fun B => by simpa using h (box B ⊤)
    have b := S'.natural (γ := γ.2) (W := W.second S.T) (W' := W'.second S.T) (f := S.T.map f) r' fun B => by
      simpa using S.T.congr_map (h (box ⊤ B))
    rw [map_tmul, prodOp_tmul, prodOp_tmul, Category.assoc, b, ← Functor.map_comp_assoc, a, Functor.map_comp_assoc]

end RandomOps

variable {C : X.Covering Γ} {C' : X'.Covering Δ} {P : Y.Covering (Γ × Δ)} (f : P.Arrow C) (f' : P.Arrow C') [f.Linear] [f'.Linear]
  (h : ∀ γ, f.group γ = γ.1) (h' : ∀ γ, f'.group γ = γ.2) (E : C.Coordinates 𝒞) (E' : C'.Coordinates 𝒟)

namespace Coordinates

theorem of_boxes (M : Y.Mod) (g : Y.G) (m : 𝒞 → 𝒟 → P.Germs M) (left : ∀ {A A'} B, Disjoint A A' → m (A ⊔ A') B = m A B + m A' B)
    (right : ∀ A {B B'}, Disjoint B B' → m A (B ⊔ B') = m A B + m A B') (mem : ∀ A B, m A B ∈ P.formal M g)
    (shift : ∀ γ A B, P.shift γ (m (γ.1 • A) (γ.2 • B)) = m A B) :
    ∃ e : 𝒞.prod 𝒟 → P.Germs M, (∀ A B, e (box A B) = m A B) ∧ (∀ {S T}, Disjoint S T → e (S ⊔ T) = e S + e T) ∧ (∀ S, e S ∈ P.formal M g) ∧
      ∀ γ S, P.shift γ (e (γ • S)) = e S := by
  obtain ⟨e, bx, sup⟩ := exists_extension m left right
  exact ⟨e, bx, sup, prod_induction (fun A B => bx A B ▸ mem A B) fun _ _ d a b => sup d ▸ Submodule.add_mem _ a b, fun γ =>
    prod_induction (fun A B => by rw [smul_box, bx, bx, shift]) fun _ _ d a b => by
      rw [Colours.smul_sup, sup d, sup ((disjoint_smul γ).2 d), (P.shift γ).map_add, a, b]⟩

include h h' in
theorem exists_prod : ∃ e : 𝒞.prod 𝒟 → P.Germs (Y.A ⊗[k] (E.U ⊗[k] E'.U)), (∀ A B, e (box A B) = P.tmulGerms (f.back (E.e A)) (f'.back (E'.e B))) ∧
    (∀ {S T}, Disjoint S T → e (S ⊔ T) = e S + e T) ∧ (∀ S, e S ∈ P.formal (Y.const (E.U ⊗[k] E'.U)) (f.deg E.deg + f'.deg E'.deg)) ∧
      ∀ γ S, P.shift γ (e (γ • S)) = e S :=
  of_boxes (Y.const (E.U ⊗[k] E'.U)) _ (fun A B => P.tmulGerms (f.back (E.e A)) (f'.back (E'.e B)))
    (fun _ d => (tmulGerms_congr ((congrArg f.back (E.e_sup d)).trans (f.back.map_add ..)) rfl).trans (add_tmulGerms ..))
    (fun _ _ _ d => (tmulGerms_congr rfl ((congrArg f'.back (E'.e_sup d)).trans (f'.back.map_add ..))).trans (tmulGerms_add ..))
    (fun A B => tmulGerms_mem (f.back_mem (E.e_mem A)) (f'.back_mem (E'.e_mem B)))
    fun γ A B => (shift_tmulGerms ..).trans (tmulGerms_congr ((f.shift_back ..).trans (congrArg f.back (by rw [h]; exact E.e_shift ..)))
      ((f'.shift_back ..).trans (congrArg f'.back (by rw [h']; exact E'.e_shift ..))))

abbrev prod : P.Coordinates (𝒞.prod 𝒟) :=
  haveI s := (exists_prod f f' h h' E E').choose_spec
  ⟨E.U ⊗[k] E'.U, _, _, s.2.2.1, s.2.1, s.2.2.2⟩

variable {E E'} {c : X.Form} {c' : X'.Form} (S : E.Symbols c ι D F) (S' : E'.Symbols c' ι S.D' F)

theorem Symbols.exists_col (B) : ∃ r, (∀ W, S.prodOp S'.toRandomOps W r = S'.T.map (S.T.map (W.e B))) ∧
    P.bind ((tmulMaps (f.back ∘ₗ S.σ) (f'.back ∘ₗ S'.σ)).liftBaseChange Y.A) ((exists_prod f f' h h' E E').choose B) =
      P.toGerms ((f.ring c.val * f'.ring c'.val) ⊗ₜ r) := by
  obtain ⟨bx, sup, -⟩ := (exists_prod f f' h h' E E').choose_spec
  induction B using prod_induction with
  | box A B =>
    refine ⟨S.col A ⊗ₜ S'.col B, fun W => (congrArg₂ (S'.T.map · ≫ ·) (S.ρ_col W.first A) (S'.ρ_col (W.second S.T) B)).trans ?_, ?_⟩
    · simp only [← Functor.map_comp, ← W.rules.inf, box_inf, inf_top_eq, top_inf_eq]
    · refine (congrArg _ (bx A B)).trans ((bind_tmulGerms ..).trans (.trans (tmulGerms_congr ?_ ?_) (tmulGerms_toGerms ..)))
      · exact (f.back_bind ..).symm.trans ((congrArg _ (S.σ_e A)).trans (f.back_toGerms ..))
      · exact (f'.back_bind ..).symm.trans ((congrArg _ (S'.σ_e B)).trans (f'.back_toGerms ..))
  | sup A B d a b =>
    obtain ⟨⟨r, a, a'⟩, r', b, b'⟩ := And.intro a b
    exact ⟨r + r', fun W => by rw [map_add, a, b, W.rules.sup d, Functor.map_add, Functor.map_add], (congrArg _ (sup d)).trans (bind_add_eq a' b')⟩

include S S' in
theorem Symbols.prod : Nonempty ((E.prod f f' h h' E').Symbols (f.form c * f'.form c') ι D F) := by
  obtain ⟨col, e⟩ := Classical.skolem.1 (S.exists_col f f' h h' S')
  have d : f.deg (c.deg - E.deg) + f'.deg (c'.deg - E'.deg) = (f.form c * f'.form c').deg - (f.deg E.deg + f'.deg E'.deg) := by
    simp [sub_add_sub_comm]
  exact ⟨⟨S'.D', S'.lies, S.T.trans S'.T, S.R ⊗[k] S'.R, fun γ => TensorProduct.map (S.move γ.1) (S'.move γ.2), col, S.prodOp S'.toRandomOps,
      fun W B => (e B).1 W, S.prodOp_natural S'.toRandomOps⟩, tmulMaps (f.back ∘ₗ S.σ) (f'.back ∘ₗ S'.σ),
    fun u => (congrArg (P.formal _) d).le
      (tmulMaps_mem (σ := f.back ∘ₗ S.σ) (τ := f'.back ∘ₗ S'.σ) (fun u => f.back_mem (S.σ_mem u)) (fun u => f'.back_mem (S'.σ_mem u)) u),
    fun γ => shift_tmulMaps (fun u => (f.shift_back γ _).trans ((congrArg f.back (by rw [h]; exact S.σ_shift γ.1 u)).trans (f.back_mapGerms ..)))
      fun u => (f'.shift_back γ _).trans ((congrArg f'.back (by rw [h']; exact S'.σ_shift γ.2 u)).trans (f'.back_mapGerms ..)), fun B => (e B).2⟩

end Coordinates

end Variety.Covering

end RamanujanBound
