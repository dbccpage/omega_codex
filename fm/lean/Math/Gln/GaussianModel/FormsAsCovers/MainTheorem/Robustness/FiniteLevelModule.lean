import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Subquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Defs

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open RamanujanBound
variable {G B S E E' Ω Ω' : Type} [AddCommGroup G] [Ring B] [SetLike S B] {k : ℕ}

abbrev Row.map (f : E → E') (x : Row E k Ω) : Row E' k Ω := ⟨x.src, x.deg, fun ω i => f (x.q ω i)⟩
abbrev Formal.map (f : E → E') (P : Formal E k) : Formal E' k := ⟨P.e, Row.map f '' P.gen, Row.map f '' P.rel⟩

@[simps] def Sub.pi {𝒜 : G → S} {R V : Type} [Ring R] [AddCommGroup V] [Module R V] {φ : B →+* Module.End R V} (A : Sub 𝒜 φ) (Ω : Type) : Sub 𝒜 (onColumns Ω φ) :=
  ⟨fun D => .pi .univ fun _ => A.row D, fun _ _ _ m _ h ω i => A.stable m (h ω i)⟩

structure Carrier (𝒜 : G → S) (R E : Type) [Ring R] [Ring E] (k : ℕ) where
  V : Type
  [group : AddCommGroup V]
  [module : Module R V]
  fn : B →+* Module.End R V
  fix : E →+* Module.End R V
  comm (a : E) : IsMap fn fn (fix a)
  lat : Option (Fin k) → Sub 𝒜 (onColumns (Fin k) fn)
  nil : Sub 𝒜 fn

attribute [instance] Carrier.group Carrier.module

namespace Carrier
variable {𝒜 : G → S} {R : Type} [Ring R] [Ring E] (T : Carrier 𝒜 R E k)

def mat [Fintype Ω] (q : Ω' → Ω → E) : (Ω → T.V) →ₗ[R] Ω' → T.V := .pi fun ω' => ∑ ω, T.fix (q ω' ω) ∘ₗ .proj ω

@[simp] theorem mat_apply [Fintype Ω] (q : Ω' → Ω → E) (ξ ω') : T.mat q ξ ω' = ∑ ω, T.fix (q ω' ω) (ξ ω) := by simp [mat]

theorem isMap_mat [Fintype Ω] (q : Ω' → Ω → E) : IsMap (onColumns Ω T.fn) (onColumns Ω' T.fn) (T.mat q) := fun x ξ => by
  ext; simp [T.comm _ _ _]

variable [Module ℝ G] (ω : G)

def span (e : ℚ) (A : Set (Row E k Ω)) : Sub 𝒜 (onColumns Ω T.fn) := .sum A fun x => ((T.lat x.src).twist (((e + x.deg : ℚ) : ℝ) • ω)).map (T.isMap_mat x.q)

abbrev top (P : Formal E k) := T.span ω P.e P.gen
abbrev bot (P : Formal E k) := T.span ω P.e P.rel ⊔ (T.nil.twist ((P.e : ℝ) • ω)).pi P.Ω

def len (ℓ : QuaternionForms.Gauge R) (P : Formal E k) (D : G) : ENNReal := ℓ ((T.top ω P).row D) ((T.bot ω P).row D)

variable {e e' : ℚ} {A C : Set (Row E k Ω)}

theorem span_union : T.span ω e (A ∪ C) = T.span ω e A ⊔ T.span ω e C := Sub.ext (funext fun _ => iSup_union)

theorem span_image {f : Row E k Ω → Row E k Ω'} {u} (m : IsMap (onColumns Ω T.fn) (onColumns Ω' T.fn) u) (src : ∀ x, (f x).src = x.src)
    (deg : ∀ x, e' + (f x).deg = e + x.deg) (eq : ∀ x, T.mat (f x).q = u ∘ₗ T.mat x.q) : T.span ω e' (f '' A) = (T.span ω e A).map m :=
  Sub.ext <| funext fun _ => by simp only [span, Sub.sum_row, Sub.map_row, iSup_image, Submodule.map_iSup, src, deg, eq, Submodule.map_comp]

theorem span_mul [Fintype Ω] (u : Ω' → Ω → E) : T.span ω e' ((fun x : Row E k Ω => ⟨x.src, e - e' + x.deg, fun ω' i => ∑ ω, u ω' ω * x.q ω i⟩) '' A) =
    (T.span ω e A).map (T.isMap_mat u) := T.span_image ω _ (fun _ => rfl) (fun _ => by ring) fun x => LinearMap.ext fun ξ => funext fun _ => by
  simpa using Finset.sum_comm

end Carrier
end FormsAsCovers.Summit.Robustness
