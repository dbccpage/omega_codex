import Gln.GaussianModel.SteinbergForms.Descent.Shadows.ExactSequences
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.RankConvexity
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.PermutationIsomorphism

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations Lin.Sub

variable {Ω : Lin} {J I Λ : Type} [Preorder J] [DecidableEq I]

structure Map (F F' : Family Ω J Λ) where
  mat : Mat F.ι F'.ι
  comm {M : Type} [AddCommGroup M] (x : F.ι → M) : F'.d.app (mat.app x) = mat.app (F.d.app x)
  mem {j n S x} : x ∈ F.sub j n S → mat.app x ∈ F'.sub j n S
  move (a) (x : F.ι → Ω.M) : mat.app (fun i => x (F.move a i)) = fun i => mat.app x (F'.move a i)

abbrev Map.twist {F F' : Family Ω J Λ} (f : Map F F') (j : Λ → ℤ) : (F.twist j).Hom (F'.twist j) := ⟨f.mat, f.comm, f.mem⟩

variable (K : Kernel Ω I Λ) {A E Q : Cx Ω (Finset I)} (f : A.Hom E) (g : E.Hom Q) (j : Λ → ℤ) (n : ℤ) (S : Finset I)

def value (E : Cx Ω (Finset I)) : Family Ω (Finset I) Λ := K.act E

def onMap : Map (value K A) (value K E) :=
  (⟨(K.toTest.actHom f).mat, (K.toTest.actHom f).comm, fun {j} => ((K.twist j).actHom f).mem, fun a x => by simp [Test.actHom]⟩ : Map (K.act A) (K.act E))

theorem h_value [Ranked Ω] (E) : ((value K E).twist j).h = ((K.twist j).act E).h := rfl

theorem rank_onMap [Ranked Ω] : ((onMap K f).twist j).rank = ((K.twist j).actHom f).rank := rfl

theorem onMap_comp (x : (value K A).ι → Ω.M) : (onMap K (g.comp f)).mat.app x = (onMap K g).mat.app ((onMap K f).mat.app x) :=
  K.toTest.actHom_comp_app f g x

theorem onMap_id (x : (value K E).ι → Ω.M) : (onMap K (.id E)).mat.app x = x :=
  (by simp [Test.actHom] : ∀ x : E.ι × K.κ → Ω.M, (K.toTest.actHom (.id E)).mat.app x = x) x

theorem onMap_zero (x : (value K A).ι → Ω.M) : (onMap K (.zero A E)).mat.app x = 0 :=
  (by simp [Test.actHom, Pi.zero_def] : ∀ x : A.ι × K.κ → Ω.M, (K.toTest.actHom (.zero A E)).mat.app x = 0) x

theorem kernel_inr : kernel ((onMap K f.inr).twist j) n S = image ((onMap K f).twist j) n S := (K.twist j).kernel_inr f n S

theorem image_ofFibre : image ((onMap K f.ofFibre).twist j) n S = kernel ((onMap K f).twist j) n S := (K.twist j).image_ofFibre f n S

variable {K j} in
theorem exact_value [DecidableEq Λ] {l} (h : K.Exact j l) (E) : (value K E).Exact j l := h.act E

variable {K S} in
theorem value_mem {P : Class Ω} (k : P K.sub) (e : ∀ n, ∀ R ⊆ K.coins, P (E.sub n (S \ K.coins ∪ R))) (j n) : P ((value K E).sub j n S) :=
  (K.twist j).act_mem S (P.inf k (P.comap P.bot)) e n

def moved (φ : GaussianFoundations.Hom Ω Ω) (e : ∀ n S, φ (E.sub n S) = E.sub n S) : (A.map φ).Hom E := ⟨f.mat, f.comm, fun h => e .. ▸ (f.map φ).mem h⟩

theorem image_moved (φ : GaussianFoundations.Hom Ω Ω) (e) (k : φ K.sub = K.sub) :
    image ((onMap K (moved f φ e)).twist j) n S = φ (image ((onMap K f).twist j) n S) := by
  have (T : Test Ω I) (t : φ T.sub = T.sub) : image (T.actHom (moved f φ e)) n S = φ (image (T.actHom f) n S) := by
    simp [image, Cx.cycles, Cx.bounds, t, e, Test.actHom, moved]
  exact this (K.twist j) (by simp [k, Kernel.within])

variable [Ranked Ω]

theorem h_value_shift (E : Cx Ω (Finset I)) (m) : ((value K (E.shift m)).twist j).h n S = ((value K E).twist j).h (n + m) S :=
  (K.twist j).h_act_shift n S E m

theorem h_value_cone : ((value K f.cone).twist j).h n S = ((value K E).twist j).h n S - ((onMap K f).twist j).rank n S +
    (((value K A).twist j).h (n + 1) S - ((onMap K f).twist j).rank (n + 1) S) := (K.twist j).h_act_cone f n S

theorem rank_inr : ((onMap K f.inr).twist j).rank n S = ((value K E).twist j).h n S - ((onMap K f).twist j).rank n S := (K.twist j).rank_act_inr f n S

theorem rank_ofFibre : ((onMap K f.ofFibre).twist j).rank n S = ((value K A).twist j).h n S - ((onMap K f).twist j).rank n S :=
  (K.twist j).rank_act_ofFibre f n S

theorem rank_comp : ((onMap K (g.comp f)).twist j).rank n S = (((onMap K g).twist j).comp ((onMap K f).twist j)).rank n S :=
  (K.twist j).rank_act_comp f g n S

theorem h_coin {k : I} (m : k ∉ K.coins) (s : Form Ω Λ) (E) : ((value (K.cone s {k}) E).twist j).h = ((value K E).arrow s j k).cone.h :=
  (K.actCone s m E).h_eq j

variable {K S} {S' : Finset I}

def Same (K : Kernel Ω I Λ) {ι : Type} (X X' : ℤ → Finset I → Ω.Sub ι) (S S' : Finset I) : Prop :=
  ∀ n, ∀ R ⊆ K.coins, X n (S \ K.coins ∪ R) = X' n (S' \ K.coins ∪ R)

theorem rank_same {X a b c Y a' b' c'} (f' : Cx.Hom ⟨A.ι, A.d, X, A.dd, a, b, c⟩ ⟨E.ι, E.d, Y, E.dd, a', b', c'⟩)
    (e : ∀ {M : Type} [AddCommGroup M] (x : A.ι → M), f'.mat.app x = f.mat.app x) (x : Same K X A.sub S S') (y : Same K Y E.sub S S') :
    ((onMap K f').twist j).rank n S = ((onMap K f).twist j).rank n S' := by
  rw [rank_onMap, rank_onMap]
  simp only [Cx.Hom.rank, Cx.cycles, Cx.bounds, Test.actHom, x _ _ (K.corner_subset _), y _ _ (K.corner_subset _), e]

theorem h_same (E : Cx Ω (Finset I)) {X a b c} (x : Same K X E.sub S S') :
    ((value K ⟨E.ι, E.d, X, E.dd, a, b, c⟩).twist j).h n S = ((value K E).twist j).h n S' := by
  rw [h_value, h_value]
  simp only [Cx.h, Cx.cycles, Cx.bounds, x _ _ (K.corner_subset _)]

theorem h_value_eq_zero (e : ∀ n, ∀ R ⊆ K.coins, E.sub n (S \ K.coins ∪ R) = ⊥) : ((value K E).twist j).h n S = 0 := by
  rw [h_value]
  refine excess_eq_zero₂.2 fun x m => ?_
  convert zero_mem (((K.twist j).act E).bounds n S)
  ext ⟨i, a⟩
  exact congrFun (mem_bot.1 (e _ _ (K.corner_subset a) ▸ (Test.mem_act_iff.1 (Cx.mem_cycles.1 m).1).2 a)) i

end SteinbergForms.Descent.Shadow
