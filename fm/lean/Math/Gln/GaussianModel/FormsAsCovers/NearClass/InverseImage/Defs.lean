import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.IsomorphismClasses
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Defs

noncomputable section

namespace FormsAsCovers.Near.Inverse

open CategoryTheory RamanujanBound RamanujanBound.Axes Tests Filter Topology MeasureTheory
open scoped ENNReal

variable {P : Type}

def weights (u : P × ℝ → ℝ) : Set ℝ := {t | ∀ p, BddBelow (.range fun υ => u (p, υ) - t * υ)}

def slice (u : P × ℝ → ℝ) (t : ℝ) (p : P) : ℝ := ⨅ υ, u (p, υ) - t * υ

structure IsInverse (T : Objects P) (T' : Objects (P × ℝ)) (c : ℝ) (f : T.Ob → T'.Ob) : Prop where
  ext {A B C} : T.Ext A B C → T'.Ext (f A) (f B) (f C)
  div {u} : u ∈ T.Div → u ∘ Prod.fst ∈ T'.Div
  twist {u} : u ∈ T.Div → ∀ M, f (T.twist u M) = T'.twist (u ∘ Prod.fst) (f M)
  cone {D} : D ∈ T.Div → ∀ M, f (T.cone D M) = T'.cone (D ∘ Prod.fst) (f M)
  kills {D M} : T.Kills D M → T'.Kills (D ∘ Prod.fst) (f M)
  nonneg : 0 ≤ c
  mass (M) : T'.mass (f M) ≤ c * T.mass M

theorem IsInverse.liesOn {T : Objects P} {T' c f D M} (h : IsInverse T T' c f) (l : T.LiesOn D M) : T'.LiesOn (D ∘ Prod.fst) (f M) := l.imp fun _ => h.kills

theorem IsInverse.isTest {T : Objects P} {T' c f D k t} (h : IsInverse T T' c f) (s : T'.IsTest (T'.LiesOn (D ∘ Prod.fst)) k t) :
    T.IsTest (T.LiesOn D) (k * c) (t ∘ f) :=
  ⟨fun _ _ _ e a b c => s.additive (h.ext e) (h.liesOn a) (h.liesOn b) (h.liesOn c), mul_nonneg s.nonneg h.nonneg,
    fun l => (s.le (h.liesOn l)).trans ((mul_le_mul_of_nonneg_left (h.mass _) s.nonneg).trans (mul_assoc ..).ge)⟩

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜']
  {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'} [Module ℝ G] [Module ℝ G'] (K : Cox 𝔸 P) (K' : Cox 𝔸' (P × ℝ)) (γ : G)

def OnSlices (u : P × ℝ → ℝ) (Q : G → Prop) : Prop := ∀ t ∈ weights u, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∃ g,
  (∀ p, |K.ord g p - slice u t p| ≤ ε / 2 * |K.ord γ p|) ∧ Q (g + ε • γ)

structure Spread (R R' : Type) [Ring R] [BigLength R] [Ring R'] [BigLength R'] where
  deg : G →ₗ[ℝ] G'
  ord_deg (g) : K'.ord (deg g) = K.ord g ∘ Prod.fst
  U : G'
  ord_U : K'.ord U = Line.pt
  nef_U : U ∈ K'.nef
  T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R')
  [additive : T.Additive]
  [exact : T.PreservesHomology]
  null (N) : nullParts 𝒜 R N → nullParts 𝒜' R' (T.obj N)
  twist (g) : GrMod.twistF 𝒜 _ g ⋙ T ≅ T ⋙ GrMod.twistF 𝒜' _ (deg g)
  eqn (g N) : T.map ((toTwistF 𝒜 _ (K.form g).cen g).app N) ≫ (twist g).hom.app N = (toTwistF 𝒜' _ (K'.form (deg g)).cen (deg g)).app (T.obj N)
  good {a} : a ∈ K'.nef → ∀ i N, Inverts 𝔸.h (𝔸.x i) N → 𝔸'.Good (T.obj N) a
  le {a} (J : Finset ℤ) (N : ℤ → GrMod 𝒜 (ModuleCat.{0} R)) (c : ℝ) : a ∈ K'.nef → OnSlices K γ (K'.ord a) (fun g => ∑ j ∈ J, elen ((N j).obj g) ≤ .ofReal c) →
    ∑ j ∈ J, elen ((T.obj (N j)).obj a) ≤ volume (weights (K'.ord a)) * .ofReal c
  point {c : ℝ} (N : GrMod 𝒜 (ModuleCat.{0} R)) : 0 ≤ c → elen (N.obj 0) ≠ ∞ → Tendsto (fun ε : ℝ => elen (N.obj (ε • γ))) (𝓝[>] 0) (𝓝 (elen (N.obj 0))) →
    Tendsto (fun ε : ℝ => erank (N.act 0 (ε • γ) (K.form (ε • γ)).x)) (𝓝[>] 0) (𝓝 (elen (N.obj 0))) → elen ((T.obj N).obj (c • U)) = .ofReal c * elen (N.obj 0)

structure Sliced (x : ℕ) (Λ : ℝ) : Prop where
  one_le : 1 ≤ x
  nonneg : 0 ≤ Λ
  nonempty : (weights (K'.ord 𝔸'.h)).Nonempty
  degree : volume (weights (K'.ord 𝔸'.h)) ≤ .ofReal Λ
  gauge : x • 𝔸.h + γ ∈ K.nef ∧ x • 𝔸.h - γ ∈ K.nef
  slices : ∀ t ∈ weights (K'.ord 𝔸'.h), ∃ g, K.ord g = slice (K'.ord 𝔸'.h) t ∧ x • 𝔸.h + g ∈ K.nef ∧ x • 𝔸.h - g ∈ K.nef

end FormsAsCovers.Near.Inverse
