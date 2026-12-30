import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ProductCarriers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.JointPresentation

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations.Laurent FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks Submodule Bridge
open QuaternionForms (Gauge consts)
open scoped NNReal
variable {R Λ β Ω : Type} [Sections R] [Ring Λ] {G : Gauge Λ} {k l n : ℕ} {t T : ℚ}

namespace Ambient
variable {A : Ambient R Λ}

variable (A t) in
abbrev whole : A.Values t := ⟨A.Γ t, .mk' ⟨⟨fun a => (A.act a).restrict (A.holds a.2 t), LinearMap.ext fun ξ => Subtype.ext (DFunLike.congr_fun (map_one A.act) ξ.1)⟩,
  fun a b => LinearMap.ext fun ξ => Subtype.ext (DFunLike.congr_fun (map_mul A.act a.1 b.1) ξ.1)⟩
  fun a b => LinearMap.ext fun ξ => Subtype.ext (DFunLike.congr_fun (map_add A.act a.1 b.1) ξ.1), .id, Function.surjective_id, fun _ _ => rfl⟩

theorem Values.holds_ker (V : A.Values t) (a : consts R) : A.Holds V.ker a := by
  rintro _ ⟨ξ, m, rfl⟩; exact ⟨⟨_, A.holds a.2 t ξ ξ.2⟩, (V.comm a ξ).symm.trans ((congrArg _ m).trans (map_zero _)), rfl⟩

theorem Values.onto_whole (V : A.Values t) (r : Fin n → A.Line t) (j) : Onto (((A.whole t).joint r).side false) ((V.joint r).side j) V.map :=
  ⟨V.onto, fun _ _ => (V.comm ..).symm, fun _ => (map_comp ..).symm.trans (congrArg (Submodule.map · _) (LinearMap.ext fun _ => funext fun _ => by
    simp only [LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply, LinearMap.pi_apply, padded]; split_ifs; exacts [rfl, map_zero _]))⟩

theorem coeffs_whole (r : Fin n → A.Line t) (i) :
    (coeffs (((A.whole t).joint r).side false) i).map ((A.Γ t).subtype.compLeft _) = (r i).U.map (.pi (padded (.proj ·))) := by
  have e (ξ : Fin (r i).n → A.Γ t) (a : Fin n) : (padded (fun i => (A.whole t).map ∘ₗ .proj (φ := fun _ => A.Γ t) i) a ξ).1 = padded (ξ · |>.1) a := by rw [Values.pi_padded]; rfl
  have f (ξ : Fin (r i).n → A.V) (a : Fin n) : padded (LinearMap.proj (R := Λ) (φ := fun _ => A.V)) a ξ = padded ξ a := by unfold padded; split_ifs <;> rfl
  refine le_antisymm (map_le_iff_le_comap.2 (iSup₂_le fun c l => ?_)) ?_
  · rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
    exact ⟨_, (r i).shut c l _ m, funext fun a => (f ..).trans (.trans (by unfold padded; split_ifs <;> simp) (congrArg (A.act c) (e ξ a)).symm)⟩
  rintro _ ⟨ξ, m, rfl⟩
  exact ⟨_, mem_iSup_of_mem 1 (mem_iSup_of_mem (.of_fixed smul_one) ⟨_, ⟨(⟨_, (r i).le ξ m ·⟩), m, rfl⟩, DFunLike.congr_fun (congrArg (·.compLeft _) (map_one (A.whole t).const)) _⟩),
    funext fun a => (e ..).trans (f ..).symm⟩

def diagonal {B : Type} [Ring B] {V : β → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module Λ (V b)] (φ : ∀ b, B →+* Module.End Λ (V b)) : B →+* Module.End Λ (∀ b, V b) :=
  .mk' ⟨⟨fun s => .piMap (φ · s), LinearMap.ext fun _ => funext (by simp)⟩, fun _ _ => LinearMap.ext fun _ => funext (by simp)⟩ fun _ _ => LinearMap.ext fun _ => funext (by simp)

@[simp] theorem diagonal_apply {B : Type} [Ring B] {V : β → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module Λ (V b)] (φ : ∀ b, B →+* Module.End Λ (V b)) (s ξ b) :
    diagonal φ s ξ b = φ b s (ξ b) := rfl

abbrev sum (A : β → Ambient R Λ) : Ambient R Λ := ⟨∀ b, (A b).V, diagonal (A · |>.act), fun t => pi .univ (A · |>.Γ t), fun _ _ _ m _ h b i => (A b).maps m _ (h b i)⟩

variable {A : β → Ambient R Λ} {Y : Space R} {m : β → ℝ≥0}

abbrev Values.sum (V : ∀ b, (A b).Values t) : (Ambient.sum A).Values t where
  W := ∀ b, (V b).W
  const := diagonal (V · |>.const)
  map := .pi fun b => (V b).map ∘ₗ (LinearMap.proj b).restrict fun _ m => m b trivial
  onto w := by choose ξ e using fun b => (V b).onto (w b); exact ⟨⟨(ξ ·), fun b _ => (ξ b).2⟩, funext e⟩
  comm _ _ := funext fun b => (V b).comm ..

variable [Fintype β]

theorem IsThick.sum {𝒢} {Z : ∀ b, ℚ → Submodule Λ (A b).V} (h : ∀ b, (A b).IsThick G Y 𝒢 (m b) (Z b)) : (sum A).IsThick G Y 𝒢 (∑ b, m b) fun t => pi .univ (Z · t) := by
  classical
  refine ⟨⟨⟨⟨fun _ _ => map_add .., fun _ _ => map_mul ..⟩, fun _ _ _ m _ k b i => (h b).1.1.2 m _ (k b i), by simp [SubquotientModule₂.Stable]⟩, fun Ω _ Gen Rel t mem => ?_⟩,
    fun t => pi_mono fun b _ => (h b).le t⟩
  let φ : (Ω → ∀ b, (A b).V) →ₗ[Λ] ∀ b, Ω → (A b).V := .pi fun b => (LinearMap.proj b).compLeft _
  rw [← G.map_eq (f := φ) fun _ _ e => funext₂ fun ω b => congrFun₂ e b ω, ENNReal.coe_finset_sum, Finset.sum_mul]
  refine (G.mono (map_le_iff_le_comap.2 (iSup₂_le ?_)) (iSup_map_single.ge.trans (iSup_le fun b => map_le_iff_le_comap.2 (sup_le (iSup₂_le ?_) (pi_univ_bot.trans_le bot_le))))).trans
    ((G.pi ..).trans_le (Finset.sum_le_sum fun b _ => (h b).1.le t mem)) <;> rintro p i _ ⟨ξ, k, rfl⟩
  · exact fun b j => mem_iSup_of_mem p (mem_iSup_of_mem i ⟨_, k b j, rfl⟩)
  exact ⟨_, mem_sup_left (mem_iSup_of_mem p (mem_iSup_of_mem i ⟨_, le_comap_single_pi (Z · _) k, rfl⟩)), funext₂ fun a _ => by obtain rfl | ne := eq_or_ne a b <;> simp [φ, *]⟩

theorem IsFree.sum (h : ∀ b, (A b).IsFree G Y (m b)) : (sum A).IsFree G Y (∑ b, m b) := ⟨(IsThick.sum fun b => ⟨(h b).1, le_rfl⟩).1, fun t => by
  rw [ENNReal.coe_finset_sum, Finset.sum_mul, ← pi_univ_bot (φ := (A · |>.V)), G.pi]; exact Finset.sum_le_sum fun b _ => (h b).len t⟩
end Ambient

namespace Scheme.Input
variable {A : β → Ambient R Λ} {X : Scheme R k l} (I : ∀ b, X.Input (A b) T) (o : β) {𝓓 : Finset ℚ}

abbrev sum : X.Input (.sum A) T where
  toValues := .sum (I · |>.toValues)
  Z j t := pi .univ (I · |>.Z j t)
  Rel t := pi .univ (I · |>.Rel t)
  le j t := pi_mono fun b _ => (I b).le j t
  holds j t x _ m b i := (I b).holds j t x _ (m b i)
  shut t x l _ m b i := (I b).shut t x l _ (m b i)
  ker_le j := by rintro _ ⟨ξ, m, rfl⟩ b i; exact (I b).ker_le j ⟨⟨_, ξ.2 b i⟩, congrFun m b, rfl⟩
  mem := (I o).mem
  den := (I o).den
  few := (I o).few

theorem mem_rel {r : (Ambient.sum A).Line t} {U : ∀ b, Submodule Λ (Fin r.n → (A b).V)} {le : ∀ b, ∀ ξ ∈ U b, ∀ i, ξ i ∈ (A b).Γ t}
    {shut : ∀ b (x : consts R), Lies Layer.unshared x.1 → ∀ ξ ∈ U b, ((A b).act x <| ξ ·) ∈ U b} (V : ∀ b, (A b).Values t) (h : ∀ ξ, ξ ∈ r.U ↔ ∀ b, (ξ · b) ∈ U b) (ξ) :
    ξ ∈ (Ambient.Values.sum V).rel n r ↔ ∀ b, (ξ · b) ∈ (V b).rel n ⟨r.deg, r.q, r.mem, U b, le b, shut b⟩ := by
  have e (x : Fin r.n → (Ambient.sum A).Γ t) (i : Fin n) (b) : padded (fun i => (Ambient.Values.sum V).map ∘ₗ .proj (φ := fun _ => (Ambient.sum A).Γ t) i) i x b =
      padded (fun i => (V b).map ∘ₗ .proj (φ := fun _ => (A b).Γ t) i) i fun i => ⟨_, (x i).2 b trivial⟩ := by unfold padded; split_ifs <;> rfl
  refine ⟨fun ⟨x, m, k⟩ b => ⟨fun i => ⟨_, (x i).2 b trivial⟩, (h _).1 m b, funext fun i => (e x i b).symm.trans (congrFun₂ k i b)⟩, fun k => ?_⟩
  choose x m k using k
  exact ⟨fun i => ⟨(x · i), fun b _ => (x b i).2⟩, (h _).2 m, funext₂ fun i b => (e _ i b).trans (congrFun (k b) i)⟩

theorem rel_sum [Fintype β] (i : Index k 𝓓) (ξ) : ξ ∈ (sum I o).rel n ((sum I o).line i) ↔ ∀ b, (ξ · b) ∈ (I b).rel n ((I b).line i) := by
  classical
  have image {M N : β → Type} {α γ : Type} (p : α ≃ ∀ b, M b) (q : γ ≃ ∀ b, N b) {f : α → γ} {g : ∀ b, M b → N b} {U : Set α} {V : ∀ b, Set (M b)}
      (e : ∀ x b, q (f x) b = g b (p x b)) (h : ∀ x, x ∈ U ↔ ∀ b, p x b ∈ V b) (ξ) : ξ ∈ f '' U ↔ ∀ b, q ξ b ∈ g b '' V b := by
    simp only [Set.mem_image, h, ← q.injective.eq_iff, funext_iff, e, Classical.skolem, p.surjective.exists, forall_and]
  have values {l} (r : ProportionalRows R l) (Z : ∀ b, Submodule Λ (A b).V) : ∀ ξ, ξ ∈ X.values (.sum A) r (pi .univ Z) ↔ ∀ b, (ξ · b) ∈ X.values (A b) r (Z b) :=
    image (.piComm _) (.piComm _) (fun _ _ => rfl) fun _ => by simp [Ambient.row, forall_and, Function.swap, forall_comm (α := Fin l)]
  have plain (Z : ∀ b, Submodule Λ (A b).V) (ξ : Fin 1 → _) : (ξ ∈ pi .univ fun _ => pi .univ Z) ↔ ∀ b, (ξ · b) ∈ pi .univ fun _ => Z b := by simp
  obtain r | j | j | t | _ := i <;> refine mem_rel _ ?_ ξ
  exacts [image (.refl _) (.piComm _) (fun _ _ => rfl) (by simp), plain _, values _ _, values _ _, by
    suffices X.gens (.sum A) = pi .univ (X.gens <| A ·) from fun ξ => (Iff.of_eq (congrArg (fun U => ξ ∈ pi .univ fun _ => U) this)).trans (plain _ ξ)
    refine le_antisymm (iSup₂_le fun s m => ?_) (iSup_map_single.ge.trans (iSup_le fun b => map_le_iff_le_comap.2 (iSup₂_le fun s m => ?_))) <;> rintro _ ⟨ξ, k, rfl⟩
    exacts [fun b j => mem_iSup_of_mem s (mem_iSup_of_mem m ⟨_, k b j, rfl⟩),
      mem_iSup_of_mem s (mem_iSup_of_mem m ⟨_, le_comap_single_pi (A · |>.Γ _) k, funext fun a => by obtain rfl | ne := eq_or_ne a b <;> simp [*]⟩)]]

theorem isSum [Fintype β] {K : Type} [OpField K] {e l'} {Y : Blur.True.Polarised K Unit e} {A : β → Ambient Y.Lim Λ} {X : Scheme Y.Lim k l} (I : ∀ b, X.Input (A b) T)
    (S : Size k l l' 𝓓) (j) : IsSum (((sum I o).present S).side j) (fun b => ((I b).present S).side j) (.refl ..) := ⟨fun _ _ _ => rfl, fun _ => rel_sum I o _⟩
end Scheme.Input
end FormsAsCovers.Summit.Robustness
