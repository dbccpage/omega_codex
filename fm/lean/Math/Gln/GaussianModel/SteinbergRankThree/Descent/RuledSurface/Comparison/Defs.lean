import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Identification
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Defs

noncomputable section
namespace SteinbergRankThree.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
open RankTwoForms (Fun Surf)
variable {G : HaarGroup} (B : Base G) (T : Surf B.k) {ι : Type} [Finite ι]

structure Iso where
  emb : PartialFieldEmb B.V.field (Fun B.k)
  emb_const {ι : Type} [Finite ι] (X : B.k.Sub ι) : emb (B.const X) = Fun.const _ X
  field_iff {ι : Type} [Finite ι] {Y : (Fun B.k).Sub ι} : T.V.field Y ↔ ∃ X, B.V.field X ∧ emb X = Y

namespace Iso
variable {B T} (σ : Iso B T) {X Y : Sys B.Ω}

theorem const_iff (Y : (Fun B.k).Sub ι) : T.V.const Y ↔ ∃ X, B.V.const X ∧ σ.emb X = Y := by
  rw [T.const_eq, show B.V.const = _ from B.const_eq]; simp [σ.emb_const]

theorem const {A : B.Ω.Sub ι} (a : B.V.const A) : T.V.const (σ.emb A) := (σ.const_iff _).2 ⟨A, a, rfl⟩
theorem field {A : B.Ω.Sub ι} (a : B.V.field A) : T.V.field (σ.emb A) := σ.field_iff.2 ⟨A, a, rfl⟩

protected abbrev sys (X : Sys B.Ω) : Sys (Fun B.k) := X.map σ.emb.toPPoint

theorem sys_sys {N A} (n : B.V.const N) (a : B.V.field A) : σ.sys (sys N A) = sys (σ.emb N) (σ.emb A) := Sys.map_sys _ (B.V.le n) a

theorem exists_sys (Y : Sys (Fun B.k)) : ∃ X : Sys B.Ω, Y.Over T.V.const T.V.field → X.Over B.V.const B.V.field ∧ σ.sys X = Y := by
  by_cases y : Y.Over T.V.const T.V.field; swap; · exact ⟨1, y.elim⟩
  obtain ⟨N, n, e⟩ := (σ.const_iff _).1 y.source
  obtain ⟨A, a, f⟩ := σ.field_iff.1 y.kernel
  exact ⟨sys N A, fun _ => ⟨Sys.over_sys.2 ⟨n, a, by rw [← σ.emb.exc_apply_apply (B.V.le n) a, e, f]; exact y.pos⟩, by rw [σ.sys_sys n a, e, f, Y.sys_source]⟩⟩

variable (x : X.Over B.V.const B.V.field)
include x

theorem «over» : (σ.sys X).Over T.V.const T.V.field := x.map _ B.V.le (fun _ => σ.const) fun _ => σ.field
theorem hull (Λ) : (σ.sys X).hull T.V.const Λ = X.hull B.V.const Λ := Sys.hull_map _ B.V.le σ.const_iff x Λ
theorem sys_mul (y : Y.Over B.V.const B.V.field) : σ.sys (X * Y) = σ.sys X * σ.sys Y := Sys.map_mul _ B.V.le x y
theorem sys_pow (m : ℕ) : σ.sys (X ^ m) = σ.sys X ^ m := Sys.map_pow _ B.V.le x m

end Iso

def late : Filter (Sys B.Ω × ℝ) := ⨆ (Y) (_ : B.V.Finite Y) (η > 0), (B.V.pads η).map fun p => (p.1 * Y, 2 * p.2)

theorem eventually_iff_forall_finite_eventually_pads {B : Base G} {Q : Sys B.Ω × ℝ → Prop} :
    (∀ᶠ P in late B, Q P) ↔ ∀ Y, B.V.Finite Y → ∀ η > 0, ∀ᶠ p in B.V.pads η, Q (p.1 * Y, 2 * p.2) := by
  simp only [late, eventually_iSup, eventually_map]

theorem eventually_finite_and_pos : ∀ᶠ P in late B, B.V.Finite P.1 ∧ 0 < P.2 := eventually_iff_forall_finite_eventually_pads.2 fun _ y η n =>
  (B.V.pad_width.choose_spec η n).mono fun _ p => ⟨.mul (.of_width p.1) y, mul_pos two_pos p.2⟩

structure Link extends Iso B T where
  N : Fin 2 → B.SurfaceClass
  N_dot (i j) : N i ⬝ N j = if i = j then 0 else 1
  Old : Sys B.Ω → Prop
  finite {X} : Old X → B.V.Finite X
  degree {X} : Old X → ∀ i, (T.cls (toIso.sys X)).1 i = N (1 - i) ⬝ B.V.cls X
  width {X w} : B.V.Width X w → Old X
  dense (i) : ∃ X : ℕ → _, (∀ n, Old (X n)) ∧ Tendsto (fun n => B.V.cls (X n)) atTop (𝓝 (N i))
  pad {a : Fin 2 → ℝ} {X : Sys B.Ω} {Q : ℕ → Sys B.Ω × ℝ → Prop} : (∀ i, 0 < a i) → X.Over B.V.const B.V.field → (∀ n, ∀ᶠ P in late B, Q n P) →
    ∃ P : ℕ → _, (∀ n, Q n (P n)) ∧ Tendsto (fun n => B.V.cls (P n).1) (hyperfilter ℕ) (𝓝 (∑ i, a i • N i)) ∧
      Tendsto (fun n => (P n).1.hull B.V.const (a 0 * a 1 * (P n).2) / (P n).2) (hyperfilter ℕ) (𝓝 (a 0 * a 1)) ∧
        ∀ Λ ≥ 0, Tendsto (fun n => ((P n).1 * X).hull B.V.const (Λ * (P n).2) / (P n).2) (hyperfilter ℕ) (𝓝 (T.V.hull (toIso.sys X) a Λ))

end SteinbergRankThree.Descent.Compare
