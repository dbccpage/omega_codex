import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.SingleRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.HalfRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.DeformedHeart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.RowFolding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.RegularSubspaces

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound RamanujanBound.Axes Matrix Finset
open Products (Shifted)
open GaussianFoundations.TestsBoundedBy (odd)
open FormsAsCovers.Near.Lift (DeformedStability)
open Grand.Lift (Carrier)

variable {G B S G' B' S' K L P F : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [Module ℝ G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} [NeZero r'] {𝔸 : Axes 𝒜 r}
  {𝔸' : Axes 𝒜' r'} [FineAxes 𝔸'] [OpField K] [OpField L] (f : AxesMap 𝔸' 𝔸) {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (A : ∀ a, Frame K (M.obj a)) (Θ : K →+* L) {n k : ℕ}

abbrev frames (a : Fin n → G) (g) : Frame K ((family f M a).obj g) := .pi fun _ => A _

theorem res_act (N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) {a b x} (m : x ∈ 𝒜' (b - a)) : ((f.res _).obj N).act a b x = N.act (f.deg a) (f.deg b) (f.ring x) := N.restrict_act _ _ f.mem m

theorem on_frames (o : ∀ a b g, ∀ x ∈ 𝒜' g, f.deg g = b - a → ∀ i j, Lies (.range odd) ((A a).copy (A b) Θ (M.act a b (f.ring x)).hom i j)) (t : Fin n → G) :
    (rowsOf (frames f A t) Θ).ActionLiesOn (.range odd) := fun a b x m i j => by
  change Lies _ (Θ ((frames f A t a).mat (frames f A t b) ((family f M t).act a b x).hom i j))
  rw [Frame.mat_pi _ _ (fun j i => if j = i then (M.act _ _ (f.ring x)).hom else 0) fun v j => by
    rw [res_act f _ m, Fintype.sum_eq_single j fun _ n => by rw [ite_eq_right n.symm]; rfl, ite_eq_left rfl]; rfl, of_apply]
  split_ifs with e
  exacts [o _ _ _ x m (by simp [e]) _ _, by simp]

variable {f A Θ} [Ring F] {𝔽 : FormsAsCovers.Near.Lift.Frame F 𝔸'} {s : Scale r'} {ν} {deform : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], DeformedStability 𝔽 R s ν} {C : Set G}

abbrev Index (C : Set G) := Σ n, {a : Fin n → G // ∀ i, a i ∈ C}

theorem window_map_eq_windowFrame_copy {a : Fin n → G} {b : Fin k → G} (u : family f M a ⟶ family f M b) {L' : Type} [OpField L'] (T : L →+* L') :
    ((homOf (frames f A a) (frames f A b) Θ u).win 𝔸' s).map T = (windowFrame f _ a A).copy (windowFrame f _ b A) (T.comp Θ) (.piMap fun k : Copy.Window s => (u.app (k.1 • 𝔸'.h)).hom) :=
  congrArg (Matrix.map · T) (Frame.copy_piMap Θ _ _ fun k : Copy.Window s => (u.app (k.1 • 𝔸'.h)).hom).symm

def onIso {R : Type} [Ring R] [BigLength R] (V : Carrier K R) (g) (N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) : (onMod V f g).obj N ≅ ((f.res _).obj (N.twist g)).map (WildTensorProduct.functor V.φ) :=
  GrMod.isoMk (fun _ => .refl _) (GrMod.homMk (E := (onMod V f g).obj N) (F := ((f.res _).obj (N.twist g)).map (WildTensorProduct.functor V.φ)) (fun _ => 𝟙 _) fun _ _ _ m =>
    (Category.comp_id _).trans ((onMod_act V f g N m).trans (((WildTensorProduct.functor V.φ).congr_map (res_act f (N.twist g) m).symm).trans (Category.id_comp _).symm))).comm

theorem onIso_natural {R : Type} [Ring R] [BigLength R] (V : Carrier K R) (g) {N N' : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (u : N ⟶ N') :
    (onMod V f g).map u ≫ (onIso V g N').hom = (onIso V g N).hom ≫ (GrMod.mapCoefficientsFunctor 𝒜' (WildTensorProduct.functor V.φ)).map ((f.res _).map ((GrMod.twistF 𝒜 _ g).map u)) :=
  GrMod.hom_ext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm

attribute [local irreducible] ranks rankOf wildIso onIso RamanujanBound.rank

theorem rankOf_ranks [Fact f.Affine] {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (D : DeformedStability 𝔽 R s ν) (V : Carrier L R) {𝕂 : Tests.Cox 𝔸' P} {γ} (pos : 0 ≤ 𝕂.ord γ) (same)
    {N N' : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (u : N ⟶ N') (p : isFin _ ((𝔸.of _).obj N)) (q : isFin _ ((𝔸.of _).obj N'))
    (A : ∀ a, Frame K (((f.res _).obj (N.twist (f.deg 𝔸'.h))).obj a)) (A' : ∀ a, Frame K (((f.res _).obj (N'.twist (f.deg 𝔸'.h))).obj a)) (x y) {v}
    (e : (f.res _).map ((GrMod.twistF 𝒜 _ (f.deg 𝔸'.h)).map u) = v) : Copy.share s * (Copy.hrk (D := D) (M := ⟨_, x⟩) (N := ⟨_, y⟩) (ObjectProperty.homMk ((homOf A A' Θ v).wild V)) /
      (moduleLength R V.V).toReal) = rankOf (ranks D pos same ⟨V.V, V.φ.comp Θ, V.fin⟩ f) u := by
  subst e
  have k := wildIso_natural A A' Θ V ((f.res _).map ((GrMod.twistF 𝒜 _ (f.deg 𝔸'.h)).map u))
  let i := wildIso A Θ V; let j := wildIso A' Θ V; let w := (homOf A A' Θ ((f.res _).map ((GrMod.twistF 𝒜 _ (f.deg 𝔸'.h)).map u))).wild V
  let W : Carrier K R := ⟨V.V, V.φ.comp Θ, V.fin⟩
  have a := onIso_natural (f := f) W (f.deg 𝔸'.h) u
  have b : (onMod W f (f.deg 𝔸'.h)).map u ≫ (onIso W _ N' ≪≫ j).hom = (onIso W _ N ≪≫ i).hom ≫ w := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, a, Category.assoc, Category.assoc]; exact congrArg (_ ≫ ·) k
  have c := ranks_eq D pos same W f u p q (M' := ⟨_, x⟩) (N' := ⟨_, y⟩) (ObjectProperty.homMk w) (onIso W _ N ≪≫ i) (onIso W _ N' ≪≫ j) b
  exact ((rankOf_eq _ u p q).trans (c.trans ((div_mul_eq_mul_div ..).trans (mul_div_assoc ..)))).symm

theorem rk_fromCols {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {x : Matrix α β L} {y y' : Matrix α γ L} {Z c c'} (img : Mx.img x = Z) (e : y = y')
    (h : Rk.real (Mx.img y ⊔ Z) ⊥ = Rk.real Z ⊥ + c) (k : c = c') : Mx.rk (fromCols y' x) = Mx.rk x + c' := by rwa [← img, ← Copy.img_fromCols, e, k] at h

theorem res_matrix {a : Fin n → G} {b : Fin k → G} (u : ∀ j i, Shifted M (b j - a i)) :
    (f.res _).map ((GrMod.twistF 𝒜 _ (f.deg 𝔸'.h)).map (matrix u)) = Slant.matrix fun j i => .of (u j i) := GrMod.hom_ext fun _ => rfl

theorem on_matrix {a : Fin n → G} {b : Fin k → G} (u : ∀ j i, Shifted M (b j - a i))
    (o : ∀ {t a b} (u : Shifted M t), a + t = b → ∀ i j, Lies (.range odd) ((A a).copy (A b) Θ (u.app a b) i j)) :
    (homOf (frames f A a) (frames f A b) Θ (Slant.matrix fun j i => .of (u j i))).EntriesLieOn (.range odd) := fun g j i => by
  change Lies _ (Θ ((frames f A a g).mat (frames f A b g) ((Slant.matrix (f := f) fun j i => .of (u j i)).app g).hom j i))
  rw [Frame.mat_pi _ _ (fun j i => (u j i).app _ _) fun _ _ => LinearMap.sum_apply .., of_apply]
  exact o (u j.1 i.1) (by simp) j.2 i.2

theorem nonempty_kernels [Fact f.Affine] {z} (Z : Copy.Lifted deform (fun j : Index C => rowsOf (frames f A j.2.1) Θ) z) {𝕂 : Tests.Cox 𝔸' P} {γ} (pos : 0 ≤ 𝕂.ord γ) (same)
    (fin : ∀ j : Index C, isFin _ ((𝔸.of _).obj (twists M j.2.1))) (nice : ∀ j : Index C, Copy.IsNice (deform Z.R) ((rowsOf (frames f A j.2.1) Θ).wild Z.M))
    (o : ∀ {t a b} (u : Shifted M t), a + t = b → ∀ i j, Lies (.range odd) ((A a).copy (A b) Θ (u.app a b) i j)) :
    Nonempty (Kernels f (s.b₁.toNat + 1) A C (Z.T.comp Θ) (rankOf (ranks (deform Z.R) pos same ⟨Z.M.V, Z.M.φ.comp Θ, Z.M.fin⟩ f))) := by
  choose x img lies using Z.generators
  have key (j k : Index C) (u : ∀ l i, Shifted M (k.2.1 l - j.2.1 i)) := rk_fromCols (img k) (window_map_eq_windowFrame_copy (A := A) (Θ := Θ) (Slant.matrix fun j i => .of (u j i)) Z.T)
    (Z.rank (j := j) (k := k) (on_matrix u o) (nice j) (nice k))
    (rankOf_ranks (deform Z.R) Z.M pos same (matrix u) (fin j) (fin k) (frames f A j.2.1) (frames f A k.2.1) (nice j) (nice k) (v := Slant.matrix fun j i => .of (u j i)) (res_matrix u))
  refine ⟨fun a p => x ⟨_, a, p⟩, fun a p => lies ⟨_, a, p⟩, fun a p => ?_, fun {_ _ a b} p q u => img_le_iff.1 ?_, fun {_ _ a b} q u p => ?_⟩
  · have := Z.le ⟨_, a, p⟩
    rw [← img, homOf_id] at this
    obtain ⟨c, e⟩ := img_le_iff.1 (this.trans (congrArg Mx.img (window_map_eq_windowFrame_copy (𝟙 (family f M a)) Z.T)).le)
    replace e : (windowFrame f _ a A).copy (windowFrame f (s.b₁.toNat + 1) a A) (Z.T.comp Θ) .id * (show Matrix (windowFrame f _ a A).α (windowFrame f _ a A).α Z.L from c) = x ⟨_, a, p⟩ := e
    rw [← e, ← Matrix.mul_assoc, Frame.copy_mul]; rfl
  · rintro _ ⟨ξ, rfl⟩
    exact (img _).ge (Set.mem_of_eq_of_mem ((mulVec_mulVec ..).symm.trans (congrArg (· *ᵥ _) (window_map_eq_windowFrame_copy (Slant.matrix u) Z.T).symm))
      (Z.maps (j := ⟨_, a, p⟩) (k := ⟨_, b, q⟩) (homOf _ _ Θ (Slant.matrix u)) _ ((img _).le ⟨ξ, rfl⟩)))
  exact key ⟨_, a, p⟩ ⟨_, b, q⟩ u

end FormsAsCovers.Summit.Near.Second
