import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.LocalSummandFunctors

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound Matrix
variable {G B S R α β μ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  {M N : GrMod 𝒜 (ModuleCat.{0} R)} {a b : G} {r t A D E E' W : ℕ} {C : AddSubmonoid G} [Fintype α] [Fintype β] [Fintype μ] (z : Coords 𝒜 C r)

set_option quotPrecheck false in
local notation "𝓜" => GrMod 𝒜 (ModuleCat.{0} R)

variable (𝒜 R) in
@[reducible] def powerF (α : Type) : 𝓜 ⥤ 𝓜 where
  obj M := power M α
  map f := ⟨fun a => ModuleCat.ofHom ((f.app a).hom.compLeft α), fun _ _ x => by ext v j; exact hom_act f x (v j)⟩

instance (α) : (powerF R 𝒜 α).Additive := ⟨rfl⟩

variable (R) (x : Matrix β α (Pol r)) (g : G)

noncomputable def Coords.nat : powerF R 𝒜 α ⟶ powerF R 𝒜 β ⋙ GrMod.twistF 𝒜 _ g where
  app M := ⟨fun a => ModuleCat.ofHom ((z.mat M x g).app a (a + g)), fun _ _ y => ModuleCat.hom_ext (LinearMap.ext ((z.mat M x g).comm rfl rfl y))⟩
  naturality _ _ f := GrMod.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext (z.hom_mat (s := g) f x))

@[reducible] noncomputable def Coords.matrixKernelFunctor : 𝓜 ⥤ 𝓜 where
  obj M := GradedSubmodules.mod (z.mat M x g).ker
  map f := ⟨fun a => ModuleCat.ofHom (((f.app a).hom.compLeft α).restrict fun v (h : _ = _) =>
      (z.hom_mat (s := g) f x v).trans (funext fun j => congr(f.app _ ($h j)).trans (map_zero _))), fun _ _ y => by ext v j; exact hom_act f y (v.1 j)⟩

@[reducible] noncomputable def Coords.cokerF : 𝓜 ⥤ 𝓜 where
  obj M := GradedSubmodules.quot (z.mat M x g).range
  map f := ⟨fun a => ModuleCat.ofHom (Submodule.mapQ _ _ ((f.app a).hom.compLeft β) fun _ ⟨v, h⟩ => ⟨_, h ▸ z.hom_mat (s := g) f x v⟩),
    fun _ _ y => ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk (funext fun j => hom_act f y (v j))))⟩
  map_id _ := GrMod.hom_ext fun _ => ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)
  map_comp _ _ := GrMod.hom_ext fun _ => ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)

instance : (z.matrixKernelFunctor R x g).Additive := ⟨rfl⟩
instance : (z.cokerF R x g).Additive := ⟨GrMod.hom_ext fun _ => ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)⟩

variable {x} [DecidableEq α] [DecidableEq β]

variable (μ x) in
structure Splitting (t A E : ℕ) where
  s : Fin (r + 1) → Matrix α μ (Pol r)
  b : Fin (r + 1) → Matrix μ α (Pol r)
  γ : Fin (r + 1) → Matrix α β (Pol r)
  hx : Forms t x
  hs (i) : Forms A (s i)
  hb (i) : Forms E (b i)
  zero (i) : x * s i = 0
  right (i) : x * γ i = (.X i ^ (A + E) : Pol r) • 1
  left (i) : γ i * x + s i * b i = (.X i ^ (A + E) : Pol r) • 1

theorem IsBundle.splitting (h : IsBundle t D E x) (le : t ≤ E) (u : D ≤ A) (v : E ≤ E') :
    ∃ (μ : Type) (_ : Fintype μ), Fintype.card μ + (r + 1) * Fintype.card β = (r + 1) * Fintype.card α ∧ Nonempty (Splitting μ x t A E') := by
  obtain ⟨μ, _, s, l, hs, zero, k⟩ := h.splits le
  choose γ b _ hb right left using k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' u
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' v
  refine ⟨μ, _, l, ⟨fun i => (.X i ^ m : Pol r) • s, fun i => (.X i ^ n : Pol r) • b i, fun i => (.X i ^ (m + n) : Pol r) • γ i, h.forms, (hs.smul · m),
    fun i => (hb i).smul i n, by simp [zero], fun i => ?_, fun i => ?_⟩⟩ <;> rw [add_add_add_comm, pow_add _ (m + n), mul_smul]
  · rw [Matrix.mul_smul, right]
  · rw [← left]; simp [smul_smul, pow_add, mul_comm]

namespace Splitting

noncomputable def ker (P : Splitting μ x t W W) (pos : 0 < W) : Local z (z.matrixKernelFunctor R x (t • z.h)) W fun j i => P.b j * P.s i where
  into M i := ⟨fun a b => ((z.mat M (P.s i) (W • z.h)).app a b).codRestrict _ fun v => (z.mat_mat' P.hx rfl _ v).trans (by rw [P.zero, z.mat_zero]),
    fun _ _ _ _ p q y v => Subtype.ext ((z.mat M (P.s i) (W • z.h)).comm p q y v)⟩
  out M i := ⟨fun a b => (z.mat M (P.b i) (W • z.h)).app a b ∘ₗ Submodule.subtype _, fun _ _ _ _ p q y v => (z.mat M (P.b i) (W • z.h)).comm p q y v.1⟩
  natural f _ _ _ v := Subtype.ext (z.hom_mat (s := W • z.h) f _ v)
  into_out {M i a b e} p _ v := Subtype.ext <| (z.mat_mat (s := 0) (t := 0) (P.hb i) p _ v.1).trans <| .trans (by
    rw [two_mul, ← P.left, z.mat_add, ← z.mat_mat (s := t • z.h) (t := 0) P.hx rfl, show (z.mat M x _).app _ _ v.1 = 0 from v.2, map_zero, zero_add]) (z.mat_scalar (s := 0) i v.1)
  out_into p _ := z.mat_mat (s := 0) (t := 0) (P.hs _) p _
  regular {_ z' M a} h k := by
    obtain ⟨V, e⟩ := Nat.exists_eq_add_one.2 pos
    refine (Coords.From.sub (fun _ m => ((k.mono (z.up C.zero_mem (3 * (r + 1) * W))) m).power) _ (z.mat M x (t • z.h)) fun b m => ⟨rfl, ?_⟩).2
      fun _ m => (k (z.up m (3 * (r + 1) * W + t))).power
    refine Coords.From.onto (M := power M β) (fun _ m => (h m).power) (D := W + W) (z.up m ((r + 1) * V + 1 + t) (by rw [e]; module)) (LinearMap.range _) fun i c _ w => ?_
    exact ⟨(z.mat M (P.γ i) 0).app c b w, by rw [z.mat_mat' P.hx rfl, P.right, z.mat_scalar]⟩

theorem kills (P : Splitting μ x t A E) {v} (h : (z.mat M xᵀ g).app a (a + t • z.h) v = 0) (i) : (power M β).act a b ((z.x i).1 ^ (A + E)) v = 0 := by
  have := z.mat_mat (M := M) (s := g) (t := 0) (c := b) P.hx.transpose rfl (P.γ i)ᵀ v
  rwa [← transpose_mul, P.right, transpose_smul, transpose_one, z.mat_scalar, h, map_zero, eq_comm] at this

noncomputable def coker (P : Splitting μ x t A (A + 2 * t)) : Local z (z.cokerF R xᵀ (t • z.h) ⋙ GrMod.twistF 𝒜 _ (t • z.h)) (A + t) fun j i => (P.s j)ᵀ * (P.b i)ᵀ where
  into M i := Slide.into (N := (z.cokerF R xᵀ (t • z.h)).obj M) (s := (A + 2 * t) • z.h) ⟨fun a b => Submodule.mkQ _ ∘ₗ (z.mat M (P.b i)ᵀ 0).app a b,
    fun _ _ _ _ p q y v => congrArg Submodule.Quotient.mk ((z.mat M (P.b i)ᵀ _).comm p q y v)⟩ _ (by module)
  out M i := Slide.out (M := (z.cokerF R xᵀ (t • z.h)).obj M) (s := A • z.h) ⟨fun a b => Submodule.liftQ _ ((z.mat M (P.s i)ᵀ 0).app a b) fun _ ⟨v, e⟩ => by
      rw [← e, LinearMap.mem_ker, z.mat_mat P.hx.transpose (sub_add_cancel ..), ← transpose_mul, P.zero, transpose_zero, z.mat_zero],
    fun _ _ _ _ p q y => Quotient.ind ((z.mat M (P.s i)ᵀ _).comm p q y)⟩ _ (by module)
  natural f _ _ _ v := congrArg Submodule.Quotient.mk (z.hom_mat (s := 0) f _ v)
  into_out {M i a b e} p q := Quotient.ind fun v => (Submodule.Quotient.eq' _).2 ⟨(z.mat M (P.γ i)ᵀ 0).app _ _ v, eq_neg_add_of_add_eq <| by
    refine (congrArg₂ _ (z.mat_mat (s := 0) (t := 0) (P.hs i).transpose (by rw [← p]; module) _ v) (z.mat_mat' P.hx.transpose (sub_add_cancel ..) _ v)).trans ?_
    rw [← z.mat_add, ← transpose_mul, ← transpose_mul, ← transpose_add, add_comm (P.s i * _), P.left, transpose_smul, transpose_one, z.mat_scalar,
      show A + (A + 2 * t) = 2 * (A + t) by ring]⟩
  out_into p _ := z.mat_mat (s := 0) (t := 0) (P.hb _).transpose (by rw [← p]; module) _
  regular {_ z' M a} h k := by
    refine (Coords.From.twist (a := a) ?_).mono (z.up C.zero_mem (3 * (r + 1) * (A + t)))
    refine (Coords.From.short (N := power M α) (b := a + t • z.h) (fun _ m => (k (z.up m t)).power) (z.mat M xᵀ (t • z.h)) (.ofHom (GradedSubmodules.proj _)) rfl (add_zero _)
      fun a' b' c' p q m => ?_).1 fun _ m => (k m).power
    rw [add_zero] at q; subst p q; rw [Slide.ofHom_app]
    exact ⟨(injective_iff_map_eq_zero _).2 fun v o => Coords.From.injective (M := power M β) (fun _ m => (h m).power) (z.up m 0) (P.kills R z _ o),
      LinearMap.exact_iff.2 ((Submodule.ker_mkQ _).trans (Slide.range_apply _ rfl)), Submodule.mkQ_surjective _⟩

end Splitting
end FormsAsCovers.Summit.Products.Spans
