import Gln.GaussianModel.Ramanujan.Module.Free.InducedModules
import Gln.GaussianModel.Ramanujan.Module.Free.RaySubalgebra

noncomputable section
namespace RamanujanBound.Free
open CategoryTheory Limits Axes MvPolynomial Function TensorProduct Tot Factor

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} (p : ℕ) (𝔸 : Axes 𝒜 r) (R : Type) [Ring R]

class Under [Algebra (Poly p r) B] : Prop where
  out (i) : algebraMap (Poly p r) B (red p (X i)) = 𝔸.x i

theorem exists_under (hp : (p : B) = 0) : ∃ _ : Algebra (Poly p r) B, Under p 𝔸 := by
  have := ringChar.charP (Subring.center B)
  let φ : Poly p r →+* Subring.center B := eval₂Hom (ZMod.castHom (ringChar.dvd (R := Subring.center B) (Subtype.ext (by simpa))) _) 𝔸.cen
  let _ := ((Subring.center B).subtype.comp φ).toAlgebra' fun x y => (Subring.mem_center_iff.1 (φ x).2 y).symm
  exact ⟨_, ⟨fun i => congrArg Subtype.val ((congrArg φ (map_X ..)).trans (eval₂Hom_X' ..))⟩⟩

abbrev res := 𝔸.toSpace.res R

variable [Algebra (ZMod p) R] [Algebra (Poly p r) B]

def alg : Factor 𝒜 p r B where
  act := (Algebra.lmul (Poly p r) B).toRingHom
  deg g n := 𝒜 (g - 𝔸.toSpace.deg n)
  mem {a b _ _ _} hx hv := sub_add_sub_cancel b a _ ▸ SetLike.mul_mem_graded hx hv

@[simp] theorem alg_act (x v : B) : (alg p 𝔸).act x v = x * v := rfl

theorem one_mem_alg (n : ℤ) : 1 ∈ (alg p 𝔸).deg (𝔸.toSpace.deg n) n := show 1 ∈ 𝒜 _ by rw [sub_self]; exact SetLike.one_mem_graded 𝒜

variable [Under p 𝔸]

theorem red_smul_alg (x) (b : B) : red p x • b = 𝔸.toSpace.ring x * b := by
  have : (algebraMap (Poly p r) B).comp (red p) = 𝔸.toSpace.ring :=
    ringHom_ext' (RingHom.ext_int ..) fun i => (Under.out i).trans (toSpace_X 𝔸 i).symm
  rw [Algebra.smul_def, ← this]; rfl

def algUnit : 𝟭 _ ⟶ (alg p 𝔸).tensorFunctor₂ R ⋙ res 𝔸 R where
  app M := GrMod.homMk (fun a => ModuleCat.ofHom (tm M _ (one_mem_alg p 𝔸 a))) fun a b x hx => by
    refine .trans (ModuleCat.hom_ext <| LinearMap.ext fun (m : M.obj a) => val_injective ?_)
      (_ ≫= (((alg p 𝔸).tensorFunctor₂ R).obj M).restrict_act _ _ 𝔸.toSpace.mem hx).symm
    change val M _ _ (tm M _ (one_mem_alg p 𝔸 b) (M.act a b x m)) = val M _ _ ((((alg p 𝔸).tensorFunctor₂ R).obj M).act _ _ _ (tm M _ (one_mem_alg p 𝔸 a) m))
    rw [val_act (map_sub 𝔸.toSpace.deg b a ▸ 𝔸.toSpace.mem _ x hx), val_tensorElement, val_tensorElement, of_act hx, smul_tmul, red_smul_alg p 𝔸]; rfl
  naturality _ _ f := GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun m => (map_tensorElement f ..).symm

theorem exists_algCounit : ∃ ε : res 𝔸 R ⋙ (alg p 𝔸).tensorFunctor₂ R ⟶ 𝟭 _, ∀ E a n m v (h : v ∈ (alg p 𝔸).deg a n),
    (ε.app E).app a (tm ((res 𝔸 R).obj E) _ h m) = E.act (𝔸.toSpace.deg n) a v m := by
  choose F e using fun (E : GrMod 𝒜 (ModuleCat.{0} R)) a => exists_desc (K := alg p 𝔸) (M := (res 𝔸 R).obj E)
    (fun n => E.act (𝔸.toSpace.deg n) a) (fun i n v => by
      have hx := X_mem (a := n) i rfl
      refine (E.restrict_act _ _ 𝔸.toSpace.mem hx =≫ _).trans ((E.act_comp (map_sub 𝔸.toSpace.deg .. ▸ 𝔸.toSpace.mem _ _ hx) a v).trans ?_)
      rw [red_smul_alg p 𝔸, toSpace_X, 𝔸.central]) a
  refine ⟨⟨fun E => GrMod.homMk (F E) fun a b x hx => hom_ext_tensorElement fun n m v h => ?_, fun E E' f => GrMod.hom_ext fun a => hom_ext_tensorElement fun n m v h => ?_⟩, e⟩
  · change F E b ((((alg p 𝔸).tensorFunctor₂ R).obj _).act a b x _) = E.act a b x (F E a _)
    rw [act_tensorElement hx, e, e]; exact congr($(E.act_comp h b x) m).symm
  · change F E' a ((((alg p 𝔸).tensorFunctor₂ R).map _).app a _) = f.app a (F E a _)
    rw [map_tensorElement, e, e]; exact congr($(f.comm _ a v) m).symm

def algAdj : (alg p 𝔸).tensorFunctor₂ R ⊣ res 𝔸 R where
  unit := algUnit p 𝔸 R
  counit := (exists_algCounit p 𝔸 R).choose
  left_triangle_components M := GrMod.hom_ext fun a => hom_ext_tensorElement fun n m v h =>
    (congrArg (((exists_algCounit p 𝔸 R).choose.app _).app a) (map_tensorElement ((algUnit p 𝔸 R).app M) h m)).trans <|
      ((exists_algCounit p 𝔸 R).choose_spec ..).trans <| (act_tensorElement h (one_mem_alg p 𝔸 n) m).trans <| val_injective (by simp)
  right_triangle_components E := GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun m =>
    ((exists_algCounit p 𝔸 R).choose_spec ..).trans congr($(E.act_one _) m)

variable {p 𝔸} in
def rayIso {g : G} (ρ : Ray p 𝔸 g) : (ord ρ.V).tensorFunctor₂ R ≅ (alg p 𝔸).tensorFunctor₂ R ⋙ GrMod.twistF 𝒜 _ g ⋙ res 𝔸 R := by
  let u : ρ.V →ₗ[Poly p r] B := linearOfX ρ.sum fun i v => by rw [ρ.sum_smul, red_smul_alg p 𝔸]
  have deg (a n : ℤ) : (alg p 𝔸).deg (𝔸.toSpace.deg a + g) n = 𝒜 ((a - n) • 𝔸.h + g) :=
    congrArg (fun g => (𝒜 g : Set B)) (by simp only [toSpace_deg, zmultiplesHom_apply]; module)
  have mem (a n : ℤ) (v) (h : v ∈ (ord ρ.V).deg a n) : u v ∈ (alg p 𝔸).deg (𝔸.toSpace.deg a + g) n := deg a n ▸ (ρ.bijOn _).1 h
  have bij (M : GradedModules r R) (a) : IsIso (app M _ _ u (mem a)) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, Factor.induction ⟨0, map_zero _⟩ (fun n m v h => ?_) ?_⟩
    · obtain ⟨F, e⟩ := exists_balanced (p := p) (M := M) (V := B) (Z := Tot p M ⊗[Poly p r] ρ.V)
        (fun n => .mk' (fun m => (TensorProduct.mk _ _ _ (Tot.of p M n m)).toAddMonoidHom.comp (ρ.of (a - n))) fun _ _ => by ext; simp [add_tmul])
        fun i n m v => by
          change _ ⊗ₜ ρ.of _ v = _ ⊗ₜ ρ.of _ _
          rw [← X_smul rfl, smul_tmul, ← ρ.of_mul, red_smul_alg p 𝔸, toSpace_X, show a - (n + 1) + 1 = a - n by ring]
      have l (z) : F (val M _ _ (app M _ _ u (mem a) z)) = val M _ _ z := by
        induction z using Factor.induction with
        | zero => simp only [map_zero]
        | add x y a b => simp only [map_add, a, b]
        | tm n m v h =>
          obtain ⟨b, hb, rfl⟩ := ρ.exists_of h
          rw [app_tensorElement, val_tensorElement, val_tensorElement, e]; exact congr(_ ⊗ₜ ρ.of _ $(ρ.sum_of hb))
      exact fun x y h => val_injective (by rw [← l, h, l])
    · rw [deg] at h
      have k : ρ.of (a - n) v ∈ (ord ρ.V).deg a n := ρ.of_mem ..
      exact ⟨tm M _ k m, val_injective (by simp [u, ρ.sum_of h])⟩
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add ..⟩
  refine NatIso.ofComponents (fun M => GrMod.isoMk (fun a => @asIso _ _ _ _ _ (bij M a)) fun a b => (GrMod.homMk
    (F := (res 𝔸 R).obj ((((alg p 𝔸).tensorFunctor₂ R).obj M).twist g)) (fun a => app M _ _ u (mem a)) fun a b x hx => ?_).comm a b)
    fun {M N} f => GrMod.hom_ext fun a => hom_ext_tensorElement fun n m v h => ?_
  · rw [GrMod.restrict_act _ _ 𝔸.toSpace.mem _ hx]
    refine hom_ext_tensorElement fun n m v h => val_injective ?_
    change val M _ _ (app M _ _ u (mem b) ((((ord ρ.V).tensorFunctor₂ R).obj M).act a b x _)) = val M _ _ ((((alg p 𝔸).tensorFunctor₂ R).obj M).act _ _ _ (app M _ _ u (mem a) _))
    rw [act_tensorElement hx, app_tensorElement, app_tensorElement, val_act (by rw [add_sub_add_right_eq_sub, ← map_sub]; exact 𝔸.toSpace.mem _ x hx), val_tensorElement, val_tensorElement]
    exact congr(_ ⊗ₜ $(ρ.sum_smul x v))
  · change app N _ _ u (mem a) ((((ord ρ.V).tensorFunctor₂ R).map f).app a _) = (((alg p 𝔸).tensorFunctor₂ R).map f).app _ (app M _ _ u (mem a) _)
    simp only [map_tensorElement, app_tensorElement]

end RamanujanBound.Free
