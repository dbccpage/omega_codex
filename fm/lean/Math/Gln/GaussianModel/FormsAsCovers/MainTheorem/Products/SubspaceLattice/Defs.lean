import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.LatticeIdeals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.TwistedEndomorphismSystems
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology
open Summit.Model (dim)
open Summit.Model.Over (mul loss IsPlain IsRegular)
open Transport (fixed mapRank)

variable {P ι : Type} [Divisors P] {d : ℕ} (X : Summit.Model P d) (H : (convex P).Convex)

variable (ι) in
structure Poly (n₀ r : ℕ) where
  deg : ι → Deg H
  vertex : ι → Fin (r + 1) → X.E n₀
  greatest (n p) : IsGreatest (.range fun j => X.val n₀ p (vertex n j)) ((deg n).1 p)

variable (ι) in
structure Frame where
  𝒰 : Ultrafilter ι
  count : ∃ f : ι → ℕ, Tendsto f 𝒰 atTop
  (n₀ r₁ r₂ : ℕ)
  one : Poly ι X H n₀ r₁
  two : Poly ι X H n₀ r₂
  (fast slow : Poly ι X H n₀ 1)
  (round rest : ι → Deg H)
  isConvex (n) : IsConvex (round n).1
  ample (n) : ∃ c > (0 : ℝ), IsConvex ((rest n).1 - c • H.1)
  big : X.IsBig H

inductive Dir | one | two | fast | slow | round | rest deriving DecidableEq

instance : Fintype Dir := ⟨{.one, .two, .fast, .slow, .round, .rest}, fun i => by cases i <;> simp⟩

abbrev Point := Dir → ℚ≥0

abbrev Dir.by (i : Dir) (t : ℚ≥0) : Point := Pi.single i t

variable {X H} (F : Frame ι X H)

namespace Frame

def dir : Dir → ι → Deg H
  | .one => F.one.deg | .two => F.two.deg | .fast => F.fast.deg | .slow => F.slow.deg | .round => F.round | .rest => F.rest

def deg (g : Point) (n : ι) : Deg H := ∑ i, (g i : ℝ) • F.dir i n

def Tiny (a : ι → Deg H) : Prop := ∀ θ > (0 : ℝ), ∀ᶠ n in F.𝒰, IsConvex (θ • F.deg 1 n + a n).1 ∧ IsConvex (θ • F.deg 1 n - a n).1

abbrev Near (g : Point) (a : ι → Deg H) : Prop := F.Tiny (a - F.deg g)

structure IsTame {Y : ι → X.Over} (unit : ι → ℝ) (M : ∀ n, (Y n).Mod H) : Prop where
  plain (n) : IsPlain (M n)
  regular (n) : IsRegular (M n)
  thick (n) : ∀ ε > 0, ∃ θ > (0 : ℝ), Model.Over.Kernels (M n) ((convex P).polar H) (θ • (convex P).polar H) ε
  bounded : ∃ C, ∀ᶠ n in F.𝒰, dim (M n) (F.deg 1 n) ≤ C * unit n
  tame : ∃ m : ℝ, ∃ κ > (0 : ℝ), ∀ᶠ n in F.𝒰, ∀ θ ∈ Set.Ioc (0 : ℝ) 1, Model.Over.Kernels (M n) (F.deg 1 n) (θ • F.deg 1 n) (m * θ ^ κ * unit n)
  linear : Tendsto (fun n => dim (M n) (F.deg (Function.update 1 .slow 0) n) / unit n) F.𝒰 (𝓝 0)

end Frame

structure Stage where
  Y : ι → X.Over
  unit : ι → ℝ
  M (n : ι) : (Y n).Mod H
  pos (n) : 0 < unit n
  isTame : F.IsTame unit M

variable {F}

namespace Stage

variable (E : Stage F) {e e' : Point}

abbrev Sub := ∀ n, GradedSubmodules (E.M n)

instance (priority := high) : CompleteLattice E.Sub := Pi.instCompleteLattice
instance (priority := high) : Lattice E.Sub := CompleteLattice.toLattice
instance (priority := high) : SemilatticeInf E.Sub := Lattice.toSemilatticeInf
instance (priority := high) : SemilatticeSup E.Sub := Lattice.toSemilatticeSup
instance (priority := high) : PartialOrder E.Sub := SemilatticeInf.toPartialOrder
instance (priority := high) : Preorder E.Sub := PartialOrder.toPreorder
instance (priority := high) : LE E.Sub := Preorder.toLE
instance (priority := high) : BoundedOrder E.Sub := CompleteLattice.toBoundedOrder
instance (priority := high) : OrderBot E.Sub := BoundedOrder.toOrderBot
instance (priority := high) : OrderTop E.Sub := BoundedOrder.toOrderTop

abbrev Part := Order.Ideal E.Sub

structure Endo (e : Point) where
  shift : ι → Deg H
  near : F.Near e shift
  u (n : ι) : Shifted (E.M n) (shift n)

def Scalar (e : Point) := {z : ∀ n, Subring.center (E.Y n).Ring // ∀ n, (z n).1 ∈ (E.Y n).all.sec (F.deg e n)}

theorem _root_.FormsAsCovers.Summit.Products.Lat.Poly.isConvex {n₀ r} (Q : Poly ι X H n₀ r) (n) : IsConvex (Q.deg n).1 := by
  convert Finset.sup'_induction (p := IsConvex (P := P)) Finset.univ_nonempty (fun j p => X.val n₀ p (Q.vertex n j))
    (fun _ a _ b => Divisors.sup_mem a b) fun j _ => Divisors.unit_mem (X.unit ..)
  ext p; rw [Finset.sup'_apply]
  exact (Q.greatest n p).isLUB.unique ⟨Set.forall_mem_range.2 fun j => Finset.le_sup' (fun j => X.val n₀ p (Q.vertex n j)) (Finset.mem_univ j),
    fun _ h => Finset.sup'_le _ _ fun j _ => h ⟨j, rfl⟩⟩

theorem _root_.FormsAsCovers.Summit.Products.Lat.Frame.convex_dir (F : Frame ι X H) (i n) : IsConvex (F.dir i n).1 := by
  obtain ⟨c, p, h⟩ := F.ample n
  cases i
  exacts [F.one.isConvex n, F.two.isConvex n, F.fast.isConvex n, F.slow.isConvex n, F.isConvex n,
    by simpa [Frame.dir] using! Divisors.add_mem h (Divisors.smul_mem p.le H.2)]

theorem _root_.FormsAsCovers.Summit.Products.Lat.Frame.convex_deg (F : Frame ι X H) (g n) : IsConvex (F.deg g n).1 := by
  rw [Frame.deg, Submodule.coe_sum]; exact (convex P).Convex.sum_mem fun i _ => Divisors.smul_mem (by positivity) (F.convex_dir i n)

theorem _root_.FormsAsCovers.Summit.Products.Lat.Frame.near_deg (F : Frame ι X H) (g) : F.Near g (F.deg g) :=
  fun _ p => .of_forall fun n => by simpa using! Divisors.smul_mem p.le (F.convex_deg 1 n)

variable {E}

def Scalar.endo (z : E.Scalar e) : E.Endo e := ⟨_, F.near_deg e, fun n => .central _ _ ((E.Y n).all.cen (F.deg e n) (z.1 n))⟩

def term (a : ι → Deg H) (N A : E.Sub) (n : ι) : ℝ := (Rk ((N n).1 (a n)) ((A n).1 (a n))).toReal / E.unit n

def Sub.size (N : E.Sub) (g : Point) : ℝ := limUnder F.𝒰 (term (F.deg g) N ⊥)

def Part.size (I : E.Part) (g : Point) : ℝ := Union.value (Sub.size · g) I

def exc (g : Point) (I J : E.Part) : ℝ := Part.size (I ⊔ J) g - J.size g

def Sub.IsTame (N : E.Sub) (g : Point) : Prop := ∀ ⦃a⦄, F.Near g a → Tendsto (term a N ⊥) F.𝒰 (𝓝 (N.size g))

namespace Endo

variable (u : E.Endo e)

def push (N : E.Sub) : E.Sub := fun n => (u.u n).map (N n)

def pull (N : E.Sub) : E.Sub := fun n => (u.u n).comap (N n)

theorem gc_push : GaloisConnection u.push u.pull := fun _ _ => forall_congr' fun n => (u.u n).gc _ _

def map : E.Part → E.Part := Union.image u.gc_push.monotone_l

def comap : E.Part → E.Part := Union.image u.gc_push.monotone_u

theorem gc : GaloisConnection u.map u.comap := Union.gc u.gc_push

end Endo

def span (e : Point) (I : E.Part) : E.Part := ⨆ z : E.Scalar e, z.endo.map I

def gap (g : Point) (I J : E.Part) : ℝ := exc g I J + exc g J I

def Sub.Spans (N : E.Sub) (g : Point) (I : E.Part) : Prop := ∀ e, gap (g + e) (.principal N) (span e I) = 0

def solve {α β : Type} [Fintype α] (s : ∀ n, System α β (E.M n)) (I : α → E.Part) (J : β → E.Part) (i : α) : E.Part :=
  ⨆ (N : ∀ i, I i) (A : ∀ j, J j), .principal fun n => (s n).solve (fun i => (N i).1 n) (fun j => (A j).1 n) i

end Stage

structure Copy (E E' : Stage F) where
  lim (n a b) : ((E.M n).obj a →ₗ[(E.Y n).Cᵐᵒᵖ] (E.M n).obj b) →+ (E'.M n).obj a →ₗ[(E'.Y n).Cᵐᵒᵖ] (E'.M n).obj b
  comp {n} {a b c : Deg H} : IsConvex a.1 → IsConvex b.1 → ∀ u v, lim n a c (v ∘ₗ u) = lim n b c v ∘ₗ lim n a b u
  rank {n} {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} (u : ∀ j i, (E.M n).obj (a i) ⟶ (E.M n).obj (b j)) :
    (∀ i, IsConvex (a i).1) → (∀ j, IsConvex (b j).1) →
    mapRank (V := ((E'.M n).obj <| a ·)) (W := ((E'.M n).obj <| b ·)) (fun j i => ModuleCat.ofHom (lim n _ _ (u j i).hom)) / E'.unit n = mapRank u / E.unit n
  scalar {n} {a b : Deg H} {φ : X.E F.n₀} : IsConvex a.1 → IsConvex b.1 → (∀ p, X.val F.n₀ p φ ≤ (b - a).1 p) →
    lim n a b (mul (E.M n) a b (fixed _ ((X.chart F.n₀).x φ))).hom = (mul (E'.M n) a b (fixed _ ((X.chart F.n₀).x φ))).hom ∘ₗ lim n a a .id
  hom {n s} : Shifted (E.M n) s → Shifted (E'.M n) s
  app {n s} (u : Shifted (E.M n) s) {a : Deg H} : IsConvex a.1 → IsConvex (a + s).1 → (hom u).app a (a + s) = lim n _ _ (u.app a (a + s))

structure Family (W : Stage F) where
  base : W.Sub
  low : Point
  Op ⦃e : Point⦄ : W.Endo e → Prop
  Atom : Point → W.Part → Prop

namespace Family

variable {W : Stage F} (𝒟 : Family W)

def Has (g : Point) : Prop := ∀ i, 𝒟.low i < g i

def bot : W.Part := .principal 𝒟.base

structure IsSystem {α β : Type} (s : ∀ n, System α β (W.M n)) (a : α → Point) (b : β → Point) (i₀ : α) : Prop where
  left (i) : a i .slow = 0 ∧ F.Near (a i) fun n => (s n).a i
  right (j) : b j .slow = 0 ∧ F.Near (b j) fun n => (s n).b j
  zero : a i₀ = 0 ∧ ∀ n, (s n).a i₀ = 0
  op (j i) : (∀ n, ((s n).u j i).app = 0) ∨ ∃ (e : Point) (v : W.Endo e), 𝒟.Op v ∧ ∀ n, v.shift n = (s n).b j - (s n).a i ∧ (v.u n).app = ((s n).u j i).app

inductive Def : Point → W.Part → Prop
  | top {g} : 𝒟.Has g → Def g ⊤
  | bot {g} : 𝒟.Has g → Def g 𝒟.bot
  | atom {g I} : 𝒟.Has g → 𝒟.Atom g I → Def g (I ⊔ 𝒟.bot)
  | sSup {g} {s : Set W.Part} : s.Nonempty → (∀ I ∈ s, Def g I) → Def g (sSup s)
  | inf {g I J} : Def g I → Def g J → Def g (I ⊓ J)
  | map {g e I} {u : W.Endo e} : e .slow = 0 → 𝒟.Op u → Def g I → Def (g + e) (u.map I ⊔ 𝒟.bot)
  | comap {g e I} {u : W.Endo e} : e .slow = 0 → 𝒟.Op u → 𝒟.Has g → Def (g + e) I → Def g (u.comap I)
  | solve {α β : Type} [Fintype α] [Fintype β] {g s I J i₀} {a : α → Point} {b : β → Point} : 𝒟.IsSystem s a b i₀ →
    (∀ i, Def (g + a i) (I i)) → (∀ j, Def (g + b j) (J j)) → Def g (Stage.solve s I J i₀ ⊔ 𝒟.bot)

def span (e : Point) (I : W.Part) : W.Part := Stage.span e I ⊔ 𝒟.bot

def kernel (g e : Point) (I J : W.Part) : ℝ := ⨅ s : Finset (W.Scalar e), Stage.exc g (J ⊓ s.inf fun z => z.endo.comap (𝒟.span e I)) I

end Family

end FormsAsCovers.Summit.Products.Lat
