import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.NarrowObjects
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.HomologyLength

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Preadditive Real Koszul

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {r : ℕ} {J : Type} {S : Sector D r} {A : Levels J r} {θ : ℝ}

instance instSemiLengthHeart_gaussianModel (σ : Stability D) : SemiLength (σ.Heart θ) where
  len X := σ.proj (θ + π / 2) X.obj
  len_nonneg X := σ.proj_nonneg (Between.mono X.2)
  len_add _ h := σ.proj_additive _ (Heart.shortExact_iff.1 h).isExt

theorem heart_len {σ : Stability D} (X : σ.Heart θ) : len X = σ.proj (θ + π / 2) X.obj := rfl

namespace Sector

theorem exact {X Y Z : S.σ.Heart θ} {f : X ⟶ Y} {g : Y ⟶ Z} (z : f ≫ g = 0) (x : S.σ.below (θ + 31 / 10 - 1 / 100) X.obj)
    (high : S.σ.above (θ + 1 / 100) Z.obj) (h : ∀ i, ∃ p q, S.x i Y.obj = g.hom ≫ p + q ≫ S.τ.map f.hom) : len Y = rank f + rank g := by
  have key {W} (ψ : (kernel g).obj ⟶ W) (e : (kernel.lift g f z).hom ≫ ψ = 0) (i) : ψ ≫ S.x i _ = 0 ≫ S.x i _ := by
    obtain ⟨p, q, k⟩ := h i
    have : S.x i (kernel g).obj = (kernel.ι g).hom ≫ q ≫ S.τ.map (kernel.lift g f z).hom :=
      ((Heart.isTri_toImage g).map S.τ).cancel_left
        ((kernel g).2.2.perp ((S.turns.above (Heart.above_of_mono (image.ι g) high)).shift (θ := θ + π) (-1))) <| by
        have a : (kernel.ι g).hom ≫ g.hom = 0 := congr($(kernel.condition g).hom)
        have b : (kernel.lift g f z).hom ≫ (kernel.ι g).hom = f.hom := congr($(kernel.lift_ι g f z).hom)
        simp [← S.comp_x, k, ← Functor.map_comp, reassoc_of% a, b]
    simp [S.comp_x i ψ, this, ← Functor.map_comp, e]
  have low : S.σ.below (θ + 31 / 10 - 1 / 100) (kernel g).obj := S.σ.below_iff.2 fun _ w ψ => S.ext (kernel g).2.2 w (key ψ (x.perp w le_rfl _))
  have : Epi (kernel.lift g f z) := epi_of_cancel_zero _ fun {W} ψ e => ObjectProperty.hom_ext _ (S.ext low W.2.1 (key ψ.hom congr(($e).hom)))
  have := rank_epi_comp (kernel.lift g f z) (kernel.ι g)
  rw [kernel.lift_ι] at this
  linarith [len_kernel g, rank_of_mono (kernel.ι g)]

section
omit [IsTriangulated D]
variable {H : Type*} [Category* H] [Abelian H] (U : H ⥤ D) [U.Additive] {α β : Type} [Fintype α] [Fintype β] {X Y X' Y' : H}

private theorem sum_ext {Z} {f g : U.obj (⨁ fun _ : α => X) ⟶ Z}
    (h : ∀ i, U.map (biproduct.ι (fun _ => X) i) ≫ f = U.map (biproduct.ι (fun _ => X) i) ≫ g) : f = g := by
  rw [← cancel_epi (U.map (𝟙 _)), ← biproduct.total]; simp only [Functor.map_sum, sum_comp, Functor.map_comp, Category.assoc, h]

variable (α) in
private def gather (e : U.obj X' ⟶ S.τ.obj (U.obj X)) : U.obj (⨁ fun _ : α => X') ⟶ S.τ.obj (U.obj (⨁ fun _ : α => X)) :=
  ∑ i, U.map (biproduct.π _ i) ≫ e ≫ S.τ.map (U.map (biproduct.ι (fun _ => X) i))

@[reassoc] private theorem ι_gather (e : U.obj X' ⟶ S.τ.obj (U.obj X)) (i) :
    U.map (biproduct.ι (fun _ => X') i) ≫ gather U α e = e ≫ S.τ.map (U.map (biproduct.ι (fun _ => X) i)) := by
  classical simp [gather, comp_sum, ← Functor.map_comp_assoc, biproduct.ι_π, apply_ite U.map, ite_comp]

private theorem kron_gather {e : U.obj X' ⟶ S.τ.obj (U.obj X)} {e' : U.obj Y' ⟶ _} {f : X ⟶ Y} {f'} (h : U.map f' ≫ e' = e ≫ S.τ.map (U.map f))
    (M : Matrix α β ℤ) : U.map (kron M f') ≫ gather U β e' = gather U α e ≫ S.τ.map (U.map (kron M f)) := sum_ext U fun i => by
  have k {X Y : H} (f : X ⟶ Y) : biproduct.ι _ i ≫ kron M f = ∑ j, M i j • f ≫ biproduct.ι (fun _ => Y) j := by
    simp [kron, biproduct.ι_matrix, biproduct.lift_eq]
  rw [ι_gather_assoc, ← S.τ.map_comp, ← U.map_comp, ← U.map_comp_assoc, k, k]
  simp [sum_comp, comp_sum, ι_gather, reassoc_of% h]

private theorem map_gather {e : U.obj X' ⟶ S.τ.obj (U.obj X)} {f : X ⟶ X'} {i} (h : U.map f ≫ e = S.x i _) :
    S.x i _ = U.map (biproduct.map fun _ => f) ≫ gather U α e := sum_ext U fun k => by
  rw [← U.map_comp_assoc, biproduct.ι_map, S.comp_x]; simp [ι_gather, reassoc_of% h]

end

namespace Obj

variable (E : S.Obj A) (w : E.Within (θ + 1 / 100) (θ + 31 / 10 - 1 / 100))

abbrev inHeart : A.base.Mod (S.σ.Heart θ) where
  obj γ := ⟨E.obj γ, (w.1 γ).mono, (w.2 γ).mono⟩
  act α β f := ObjectProperty.homMk (E.act α β f)
  act_one γ := ObjectProperty.hom_ext _ (E.act_one γ)
  act_add p q := ObjectProperty.hom_ext _ (E.toMod.act_add p q)
  act_mul p q := ObjectProperty.hom_ext _ (E.act_mul p q)

theorem regular {γ n} {y : Fin n → A.B} (h : A.IsNet γ y) : (E.inHeart w).homology γ y = 0 := by
  let M := E.inHeart w
  let U := (S.σ.heart θ).ι
  let T γ : S.σ.Heart θ := ⟨S.τ.obj (E.obj γ), S.above (w.1 γ), S.below (w.2 γ)⟩
  let up α β f : M.obj α ⟶ T β := ObjectProperty.homMk (E.up α β f)
  let act α β f : T α ⟶ T β := ObjectProperty.homMk (S.τ.map (E.act α β f))
  let e γ : U.obj (T γ) ⟶ S.τ.obj (U.obj (M.obj γ)) := 𝟙 _
  have sum {α} {f : Fin n → A.B} (m : ∀ k, f k ∈ A.sec α α 1) : up α α (∑ k, f k) = ∑ k, up α α (f k) := by
    simpa [-map_sum] using map_sum (AddMonoidHom.mk' (fun f : A.sec α α 1 => up α α f) fun f g => ObjectProperty.hom_ext _ (E.up_add f.2 g.2))
      (fun k => ⟨f k, m k⟩) .univ
  have x i j := map_gather U (α := Face n j) (e := e (γ j)) (f := up _ _ (A.x i)) ((Category.comp_id _).trans (E.up_x _ i))
  choose c eq comm mem using h.generates
  have left i k l {j} (lt : j < n) : M.act (γ j) (γ (j + 1)) (y l) ≫ up _ (γ j) (c i k) = up _ _ (y l * c i k) :=
    ObjectProperty.hom_ext _ (comm i k l ▸ E.act_up (mem i k j lt) (h.mem l lt))
  have right i k l {j} (lt : j < n) : up (γ (j + 1)) (γ j) (c i k) ≫ act _ (γ (j + 1)) (y l) = up _ _ (y l * c i k) :=
    ObjectProperty.hom_ext _ (E.up_act (h.mem l lt) (mem i k j lt))
  have b j : S.σ.Between (θ + 1 / 100) (θ + 31 / 10 - 1 / 100) (U.obj (⨁ fun _ : Face n j => M.obj (γ j))) :=
    .of_iso (.biproduct fun _ => ⟨w.1 _, w.2 _⟩) (U.mapBiproduct fun _ : Face n j => M.obj (γ j)).symm
  refine (M.homology_eq γ y).trans (Finset.sum_eq_zero ?_)
  rintro (_ | j) lt
  · have := S.exact (f := (0 : M.obj (γ 0) ⟶ _)) (g := M.diff γ y 0) zero_comp (w.2 _) (b _).1 fun i =>
      ⟨U.map (down (fun k => up _ _ (c i k)) 0) ≫ gather U _ (e (γ 0)), 0, by
        rw [zero_comp, add_zero]
        refine (x i 0).trans (Eq.trans ?_ (U.map_comp_assoc ..))
        rw [up_down_zero, eq, sum fun k => comm i k k ▸ A.mul_mem (mem i k 0 k.pos) (h.mem k k.pos)]
        rw [Finset.sum_congr rfl fun k _ => left i k k k.pos]⟩
    simp only [gap, this]; simp
  replace lt : j < n := by simpa using lt
  have := S.exact (M.diff_diff ⟨h.mem, h.comm⟩ j) (b _).2 (b _).1 fun i => ?_
  · rw [gap]; linarith
  obtain ⟨p, k⟩ : ∃ p, M.diff γ y (j + 1) ≫ p + down (fun k => up _ (γ j) (c i k)) j ≫ Koszul.up (fun k => act _ (γ (j + 1)) (y k)) j =
      biproduct.map fun _ => up _ _ (A.x i) := by
    rw [eq, sum fun k => A.mul_mem (h.mem k lt) (mem i k j lt)]
    obtain l | l := lt_or_ge (j + 1) n
    · have := up_down (x := fun a => M.act (γ (j + 1)) (γ (j + 1 + 1)) (y a)) (c := fun k => up _ (γ (j + 1)) (c i k))
        (c' := fun k => up _ (γ j) (c i k)) (x' := fun k => act _ _ (y k)) 0 (by simp [left _ _ _ l, right _ _ _ lt]) j
      exact ⟨_, this.trans (by simp [right _ _ _ lt])⟩
    have := up_down (x := fun a => biproduct.lift fun k => up (γ (j + 1)) (γ j) (c i k) ≫ act _ (γ (j + 1)) (y a)) (c := biproduct.π _)
      (c' := fun k => up _ (γ j) (c i k)) (x' := fun k => act _ _ (y k)) 0 (by simp) j
    rw [(isZero_face (by omega) _).eq_zero_of_src (down _ (j + 1))] at this
    exact ⟨0, by simpa [right _ _ _ lt] using this⟩
  refine ⟨U.map p ≫ gather U _ (e _), U.map (down (fun k => up _ _ (c i k)) j) ≫ gather U _ (e (γ j)), (x i _).trans ?_⟩
  rw [← k, U.map_add, add_comp, U.map_comp_assoc, U.map_comp_assoc]
  refine congrArg (_ + ·) ((_ ≫= (?_ : _ = _ ≫ S.τ.map (U.map (M.diff γ y j)))).trans (Category.assoc ..).symm)
  simp only [Degrees.Mod.diff, Koszul.up, Functor.map_sum, sum_comp, comp_sum]
  exact Finset.sum_congr rfl fun _ _ => kron_gather U ((Category.comp_id _).trans (Category.id_comp _).symm) _

end Obj
end Sector
end SteinbergForms.Lifting
