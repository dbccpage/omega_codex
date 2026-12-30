import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.FramedSpaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.MatrixUnits

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Matrix Finset
open Products (Shifted)
open GaussianFoundations.TestsBoundedBy (odd)

variable {G B S G' B' S' K L L' α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'}
  [OpField K] [OpField L] [OpField L'] [Fintype α] [Fintype β] (f : AxesMap 𝔸' 𝔸) (M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) (m : ℕ) {t : G} {a : α → G} {b : β → G}

structure Slant (t : G) where
  app (a b : G) : M.obj a →ₗ[Kᵐᵒᵖ] M.obj b
  comm ⦃a b a' b' : G⦄ ⦃g x⦄ : a + t = a' → b + t = b' → x ∈ 𝒜' g → f.deg g = b - a → ∀ v, app b b' (M.act a b (f.ring x) v) = M.act a' b' (f.ring x) (app a a' v)

instance : Zero (Slant f M t) := ⟨0, by simp⟩

abbrev family (a : α → G) := (f.res Kᵐᵒᵖ).obj ((twists M a).twist (f.deg 𝔸'.h))

abbrev cover := twists M fun k : Fin m => (k.1 + 1) • f.deg 𝔸'.h

abbrev TwistedRowProduct (a : α → G) := ∀ k : Fin m, ∀ i, M.obj (f.deg (k.1 • 𝔸'.h) + f.deg 𝔸'.h + a i)

variable {f M}

abbrev Slant.of (u : Shifted M t) : Slant f M t := ⟨u.app, fun _ _ _ _ _ _ p q _ _ => u.comm p q _⟩

def Slant.matrix (u : ∀ j i, Slant f M (b j - a i)) : family f M a ⟶ family f M b :=
  GrMod.homMk (fun g => ModuleCat.ofHom (.pi fun j => ∑ i, (u j i).app _ _ ∘ₗ .proj (φ := fun i => M.obj (f.deg g + f.deg 𝔸'.h + a i)) i)) fun g h x m => by
    rw [GrMod.restrict_act _ _ f.mem _ m, GrMod.restrict_act _ _ f.mem _ m]
    exact ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun j => by simpa using sum_congr rfl fun i _ => (u j i).comm (by simp) (by simp) m (by simp) (v i)

abbrev Slant.win (u : ∀ j i, Slant f M (b j - a i)) : TwistedRowProduct f M m a →ₗ[Kᵐᵒᵖ] TwistedRowProduct f M m b := .piMap fun k : Fin m => ((Slant.matrix u).app (k.1 • 𝔸'.h)).hom

abbrev Slant.cover (u : Slant f M t) (a b) : (cover f M m).obj a →ₗ[Kᵐᵒᵖ] (cover f M m).obj b := .piMap fun _ => u.app _ _

theorem deg_eq (a : G) (k : ℕ) : f.deg (k • 𝔸'.h) + f.deg 𝔸'.h + a = a + (k + 1) • f.deg 𝔸'.h := by rw [map_nsmul, succ_nsmul, add_comm]

variable (f M a) in
def split : TwistedRowProduct f M m a ≃ₗ[Kᵐᵒᵖ] ∀ i, (cover f M m).obj (a i) :=
  let e (i) (k : Fin m) := (eqToIso (congrArg M.obj (deg_eq (f := f) (a i) k))).toLinearEquiv
  ⟨⟨⟨fun v i k => e i k (v k i), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩, fun v k i => (e i k).symm (v i k), fun _ => by simp, fun _ => by simp⟩

theorem split_window_eq_sum (u : ∀ j i, Slant f M (b j - a i)) (v j) : split f M m b (Slant.win m u v) j = ∑ i, (u j i).cover m _ _ (split f M m a v i) := funext fun k => by
  have (i) {x y x' y'} (p : x = x') (q : y = y') (v) : eqToHom (congrArg M.obj q) ((u j i).app x y v) = (u j i).app x' y' (eqToHom (congrArg M.obj p) v) := by subst p q; rfl
  rw [Finset.sum_apply]
  exact (congrArg (eqToHom (congrArg M.obj (deg_eq (f := f) (b j) k))) (LinearMap.sum_apply ..)).trans ((map_sum ..).trans (sum_congr rfl fun i _ => this i (deg_eq ..) (deg_eq ..) _))

variable (A : ∀ a, Frame K (M.obj a))

variable (f a) in
def windowFrame : Frame K (TwistedRowProduct f M m a) := .pi fun _ => .pi fun _ => A _

variable (f) in
structure Kernels (C : Set G) (Θ : K →+* L) (ρ : ∀ {N N' : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)}, (N ⟶ N') → ℝ) where
  z {n} (a : Fin n → G) : (∀ i, a i ∈ C) → Matrix (windowFrame f m a A).α (windowFrame f m a A).α L
  lies {n} (a : Fin n → G) (p i j) : Lies (.range odd) (z a p i j)
  one {n} (a : Fin n → G) (p) : (windowFrame f m a A).copy (windowFrame f m a A) Θ .id * z a p = z a p
  maps {n k} {a : Fin n → G} {b : Fin k → G} (p q) (u : ∀ j i, Slant f M (b j - a i)) :
    ∃ c : Matrix (windowFrame f m b A).α (windowFrame f m a A).α L, z b q * c = (windowFrame f m a A).copy (windowFrame f m b A) Θ (Slant.win m u) * z a p
  rank {n k} {a : Fin n → G} {b : Fin k → G} (q) (u : ∀ j i, Shifted M (b j - a i)) : (∀ i, a i ∈ C) →
    Mx.rk (fromCols ((windowFrame f m a A).copy (windowFrame f m b A) Θ (Slant.win m fun j i => .of (u j i))) (z b q)) = Mx.rk (z b q) + ρ (matrix u)

def blockOf {ι : α → Type} {κ : β → Type} [∀ i, Fintype (ι i)] (x : ∀ j i, Matrix (κ j) (ι i) L) : (∀ i, ι i → L) →ₗ[Lᵐᵒᵖ] ∀ j, κ j → L :=
  .pi fun j => ∑ i, Mx.lin (x j i) ∘ₗ .proj i

theorem blockOf_apply {ι : α → Type} {κ : β → Type} [∀ i, Fintype (ι i)] (x : ∀ j i, Matrix (κ j) (ι i) L) (v j) : blockOf x v j = ∑ i, x j i *ᵥ v i := LinearMap.sum_apply ..

namespace Kernels

variable {m A} {C : Set G} {Θ : K →+* L} {ρ : ∀ {N N' : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)}, (N ⟶ N') → ℝ} (Z : Kernels f m A C Θ ρ) (F : ∀ a, Frame K ((cover f M m).obj a)) {n k : ℕ}

abbrev map (ψ : L →+* L') (o : ∀ {x}, Lies (.range odd) x → Lies (.range odd) (ψ x)) : Kernels f m A C (ψ.comp Θ) ρ where
  z a p := (Z.z a p).map ψ
  lies _ _ _ _ := o (Z.lies ..)
  one a p := (Matrix.map_mul (f := ψ)).symm.trans (congrArg (Matrix.map · ψ) (Z.one a p))
  maps p q u := let ⟨c, e⟩ := Z.maps p q u; ⟨c.map ψ, by rw [← Matrix.map_mul, e, Matrix.map_mul]; rfl⟩
  rank q u p := by
    have e {α β : Type} [Fintype α] [Fintype β] (x : Matrix α β L) : Mx.rk (x.map ψ) = Mx.rk x := Mx.rk_map (φ := ψ) (RamanujanBound.norm_ringHom ψ) x
    rw [e, ← Z.rank q u p, ← e, fromCols_map]; rfl

def single (g : G) (p : g ∈ C) := (windowFrame f m (fun _ : Fin 1 => g) A).copy (F g) Θ (.proj 0 ∘ₗ (split f M m fun _ : Fin 1 => g).toLinearMap) * Z.z _ fun _ : Fin 1 => p

theorem entry_mem {a : Fin n → G} {b : Fin k → G} (p q i j) (u : Slant f M (b j - a i)) (ξ) :
    (F (b j)).copy (windowFrame f m b A) Θ ((split f M m b).symm.toLinearMap ∘ₗ .single _ (fun j => (cover f M m).obj (b j)) j) *ᵥ (F _).copy (F _) Θ (u.cover m (a i) (b j)) *ᵥ
      (windowFrame f m a A).copy (F (a i)) Θ (.proj i ∘ₗ (split f M m a).toLinearMap) *ᵥ Z.z a p *ᵥ ξ ∈ Mx.img (Z.z b q) := by
  obtain ⟨c, e⟩ := Z.maps p q (Pi.single j (Pi.single i u))
  refine ⟨c *ᵥ ξ, (mulVec_mulVec ..).trans ?_⟩
  simp only [e, mulVec_mulVec, ← Matrix.mul_assoc, Frame.copy_mul]
  congr 3
  refine LinearMap.ext fun v => (split f M m b).eq_symm_apply.2 (funext fun l => (split_window_eq_sum ..).trans ?_)
  obtain rfl | ne := eq_or_ne l j
  · rw [Fintype.sum_eq_single i fun _ ne => by rw [Pi.single_eq_same, Pi.single_eq_of_ne ne]; rfl]; simp
  · rw [Pi.single_eq_of_ne ne]; exact sum_const_zero.trans (by simp [ne])

theorem keeps {a b : G} (p q) (u : Slant f M (b - a)) {v} (h : v ∈ Mx.img (Z.single F a p)) : (F a).copy (F b) Θ (u.cover m a b) *ᵥ v ∈ Mx.img (Z.single F b q) := by
  obtain ⟨ξ, rfl⟩ := Mx.mem_img.1 h
  obtain ⟨η, e⟩ := Mx.mem_img.1 (Z.entry_mem F (a := fun _ : Fin 1 => a) (b := fun _ : Fin 1 => b) (fun _ => p) (fun _ => q) 0 0 u ξ)
  refine Mx.mem_img.2 ⟨η, ?_⟩
  rw [single, single, ← mulVec_mulVec, e]
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, Frame.copy_mul]
  congr 3; exact LinearMap.ext (by simp)

theorem rank_eq {a : Fin n → G} {b : Fin k → G} (p : ∀ i, a i ∈ C) (q : ∀ j, b j ∈ C) (u : ∀ j i, Shifted M (b j - a i)) :
    Rk.real (blockOf fun j i => (F (a i)).copy (F (b j)) Θ ((Slant.of (f := f) (u j i)).cover m _ _)).range (.pi .univ fun j => Mx.img (Z.single F (b j) (q j))) = ρ (matrix u) := by
  let π {n} (a : Fin n → G) (i) := (windowFrame f m a A).copy (F (a i)) Θ (.proj i ∘ₗ (split f M m a).toLinearMap)
  let ε {n} (a : Fin n → G) (i) := (F (a i)).copy (windowFrame f m a A) Θ ((split f M m a).symm.toLinearMap ∘ₗ .single _ (fun j => (cover f M m).obj (a j)) i)
  let down : _ →ₗ[Lᵐᵒᵖ] ∀ j, (F (b j)).α → L := .pi fun j => Mx.lin (π b j)
  let up : (∀ j, (F (b j)).α → L) →ₗ[Lᵐᵒᵖ] _ := ∑ j, Mx.lin (ε b j) ∘ₗ .proj j
  let U := (windowFrame f m a A).copy (windowFrame f m b A) Θ (Slant.win m fun j i => .of (u j i))
  have total {n} (a : Fin n → G) (ξ) : ∑ i, ε a i *ᵥ π a i *ᵥ ξ = (windowFrame f m a A).copy (windowFrame f m a A) Θ .id *ᵥ ξ := by
    simp only [mulVec_mulVec, ε, π, Frame.copy_mul, ← sum_mulVec, ← map_sum]
    congr 2; exact LinearMap.ext fun v => by simp [← map_sum, univ_sum_single]
  have back (ξ) : up (down ξ) = _ := (LinearMap.sum_apply ..).trans (total b ξ)
  have block (v) : blockOf (fun j i => (F (a i)).copy (F (b j)) Θ ((Slant.of (f := f) (u j i)).cover m _ _)) v = down (U *ᵥ ∑ i, ε a i *ᵥ v i) := funext fun j => by
    change _ = π b j *ᵥ _
    simp only [blockOf_apply, mulVec_sum, mulVec_mulVec, ε, π, U, Frame.copy_mul]
    refine sum_congr rfl fun i _ => ?_
    congr 2; refine LinearMap.ext fun v => .symm ((split_window_eq_sum m (fun j i => .of (f := f) (u j i)) ((split f M m a).symm (Pi.single i v)) j).trans ?_)
    rw [Fintype.sum_eq_single i fun _ ne => by rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne ne, map_zero]]; simp
  have one (g) : (Slant.of (f := f) (.central M (g - g) 1)).cover m g g = .id := LinearMap.ext fun _ => funext fun _ => by simp
  have x : Rk (blockOf fun j i => (F (a i)).copy (F (b j)) Θ ((Slant.of (f := f) (u j i)).cover m _ _)).range (.pi .univ fun j => Mx.img (Z.single F (b j) (q j))) =
      Rk (Mx.img U) (Mx.img (Z.z b q)) := by
    refine le_antisymm (le_trans (Rk.mono ?_ ?_) (Rk.map_le down ..)) (le_trans (Rk.mono ?_ ?_) (Rk.map_le up ..))
    · rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨_, rfl⟩, (block v).symm⟩
    · rintro _ ⟨_, ⟨ξ, rfl⟩, rfl⟩ j -
      obtain ⟨η, e⟩ := Mx.mem_img.1 (Z.entry_mem F (b := fun _ : Fin 1 => b j) q (fun _ => q j) j 0 (.of (.central M _ 1)) ξ)
      refine Mx.mem_img.2 ⟨η, show _ = π b j *ᵥ Z.z b q *ᵥ ξ from ?_⟩
      rw [single, ← mulVec_mulVec, e, one]
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, Frame.copy_mul, π]
      congr 3; exact LinearMap.ext (by simp)
    · rintro _ ⟨ξ, rfl⟩
      exact ⟨_, ⟨fun i => π a i *ᵥ ξ, rfl⟩, show _ = U *ᵥ ξ by rw [block, back, total]; simp [U]⟩
    rintro _ ⟨v, h, rfl⟩
    rw [LinearMap.sum_apply]
    refine sum_mem fun j _ => ?_
    obtain ⟨ξ, e⟩ := Mx.mem_img.1 (h j trivial)
    have := Z.entry_mem F (a := fun _ : Fin 1 => b j) (fun _ => q j) q 0 j (.of (.central M _ 1)) ξ
    rw [one] at this
    simpa [← e, single, ε, ← Matrix.mul_assoc] using this
  have := Z.rank q u p
  rw [Mx.rk, Copy.img_fromCols, Gauge.real, ← Rk.add_of_le (le_sup_right (b := Mx.img (Z.z b q))) bot_le, Rk.sup_self,
    ENNReal.toReal_add (Rk_ne_top (Mx.fg_img _) _) (Rk_ne_top (Mx.fg_img _) _), add_comm] at this
  exact (congrArg _ x).trans (add_left_cancel this)

end Kernels

end FormsAsCovers.Summit.Near.Second
