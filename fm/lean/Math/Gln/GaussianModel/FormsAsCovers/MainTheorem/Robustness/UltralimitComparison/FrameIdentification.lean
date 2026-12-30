import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.ThickModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.Defs

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Submodule FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply)
open QuaternionForms (Gauge consts)
open Grand.Variety (ev od late)
open scoped ENNReal
variable {Λ V V' Ω R K : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] {G : Gauge Λ} {A B C D : Submodule Λ V} {k d J : ℕ}

variable (G) in
structure Same (A B : Submodule Λ V) : Prop where
  le : G A B = 0
  ge : G B A = 0

namespace Same
theorem of_eq (e : A = B) : Same G A B := ⟨G.eq_zero e.le, G.eq_zero e.ge⟩
theorem closure (A : Submodule Λ V) : Same G A (G.closure A) := ⟨by simp, by simp⟩
theorem symm (h : Same G A B) : Same G B A := ⟨h.2, h.1⟩
theorem trans (h : Same G A B) (k : Same G B C) : Same G A C := ⟨G.zero_trans h.1 k.1, G.zero_trans k.2 h.2⟩
theorem map (h : Same G A B) (f : V →ₗ[Λ] V') : Same G (A.map f) (B.map f) := ⟨bot_unique ((G.map_le ..).trans h.1.le), bot_unique ((G.map_le ..).trans h.2.le)⟩

theorem sup (h : Same G A B) (k : Same G C D) : Same G (A ⊔ C) (B ⊔ D) :=
  ⟨by simpa [h.1, k.1] using G.sup_sup A C B D, by simpa [h.2, k.2] using G.sup_sup B D A C⟩

theorem inf (h : Same G A B) (k : Same G C D) : Same G (A ⊓ C) (B ⊓ D) :=
  ⟨by simpa [h.1, k.1] using G.inf_inf A C B D, by simpa [h.2, k.2] using G.inf_inf B D A C⟩

theorem iSup {ι : Sort*} {A B : ι → Submodule Λ V} (h : ∀ i, Same G (A i) (B i)) : Same G (⨆ i, A i) (⨆ i, B i) :=
  ⟨G.iSup_eq_zero.2 fun i => G.zero_trans (h i).1 (G.eq_zero (le_iSup ..)), G.iSup_eq_zero.2 fun i => G.zero_trans (h i).2 (G.eq_zero (le_iSup ..))⟩

theorem closure_eq (h : Same G A B) : G.closure A = G.closure B := le_antisymm (by simp [G.le_closure_iff, h.1]) (by simp [G.le_closure_iff, h.2])
theorem eq (h : Same G A B) (k : Same G C D) : G A C = G B D := by simpa using congr(G $h.closure_eq $k.closure_eq)
end Same

theorem map_pi {ι : Type} (f : V →ₗ[Λ] V') (A : Submodule Λ V) : (pi .univ fun _ : ι => A).map (f.compLeft ι) = pi .univ fun _ => A.map f := by
  ext; simp [funext_iff, Classical.skolem, forall_and]

variable (G) in
structure Covers [Sections R] (𝓡 : Graded ℚ R) (τ : ℚ) (N N' : SubquotientModule₂ ℚ R Λ) (f : ℚ → N.V →ₗ[Λ] N'.V) : Prop where
  src : N.Over 𝓡
  comm {a b s} : s ∈ 𝓡.sec (b - a) → a ≤ τ → b ≤ τ → ∀ ξ, N'.act a b s (f a ξ) = f b (N.act a b s ξ)
  top {t} : t ≤ τ → Same G ((N.top t).map (f t)) (N'.top t) ∧ (N.top t).map (f t) ≤ N'.top t
  bot {t} : t ≤ τ → Same G ((N.bot t).map (f t)) (N'.bot t)
  ker {t ξ} : t ≤ τ → f t ξ = 0 → N.act t t 1 ξ ∈ N.bot t

namespace Covers
variable [Sections R] {𝓡 : Graded ℚ R} {τ t : ℚ} {N N' : SubquotientModule₂ ℚ R Λ} {f} (h : Covers G 𝓡 τ N N' f) (l : t ≤ τ)
include h l

theorem map_part : (N.part t).map (f t) = ((N.top t).map (f t)).map (N'.act t t 1) := by
  simp only [SubquotientModule₂.part, ← map_comp]; exact congrArg (map · _) (LinearMap.ext (h.comm (𝓡.one_mem' t) l l)).symm

theorem part : Same G ((N.part t).map (f t)) (N'.part t) := h.map_part l ▸ (h.top l).1.map _

theorem eq {A B} (a : A ≤ N.part t) (b : B ≤ N.part t) : G (A.map (f t)) (B.map (f t) ⊔ N'.bot t) = G A (B ⊔ N.bot t) := by
  rw [← (Same.of_eq rfl).eq ((Same.of_eq rfl).sup (h.bot l)), ← Submodule.map_sup, G.map_map]
  refine (G.anti_right le_sup_left).antisymm (le_trans (G.anti_right ?_) (G.self_inf A _).le)
  rintro ξ ⟨x, m⟩
  obtain ⟨_, m, z, k, e⟩ := mem_sup.1 m
  obtain ⟨u, i, v, j, rfl⟩ := mem_sup.1 m
  rw [← h.src.eq_of_part (a x), ← e, map_add, map_add, h.src.eq_of_part (b i), add_assoc]
  exact add_mem_sup i (add_mem (h.src.bot (𝓡.one_mem' t) _ j) (h.ker l k))

theorem len : N'.len G t = N.len G t := ((h.part l).eq (.of_eq rfl)).symm.trans (by simpa using! h.eq l le_rfl bot_le)
end Covers

theorem over_copies [Sections R] {𝓡 : Graded ℚ R} {N : SubquotientModule₂ ℚ R Λ} (h : N.Over 𝓡) (J) : (copies J N).Over 𝓡 :=
  ⟨⟨fun x y => by simp only [h.add x y]; rfl, fun x y => by simp only [h.mul x y]; rfl⟩, fun _ _ _ m _ x i k => h.top m _ (x i k), fun _ _ _ m _ x i k => h.bot m _ (x i k)⟩

theorem len_copies [Sections R] (N : SubquotientModule₂ ℚ R Λ) (t) : (copies J N).len G t = J * N.len G t := by simp [SubquotientModule₂.len, SubquotientModule₂.part, map_pi]

structure Onto [Sections R] (M M' : Presentation R Λ k) (p : M.W →ₗ[Λ] M'.W) : Prop where
  onto : Function.Surjective p
  const (c ξ) : p (M.const c ξ) = M'.const c (p ξ)
  rel (r) : (M.rel r).map (p.compLeft _) = M'.rel r

theorem Onto.spans [Sections R] {M M' : Presentation R Λ k} {p} (h : Onto M M' p) (π) (A : Set (Row R k Ω)) (t) : (spans M π A t).map (p.compLeft Ω) = spans M' π A t := by
  have src : ∀ r : Option (Fin k), (r.elim ⊤ (coeffs M)).map (p.compLeft _) = r.elim ⊤ (coeffs M')
    | none => by simpa using LinearMap.range_eq_top.2 (show Function.Surjective (p.compLeft (Fin k)) from h.onto.comp_left)
    | some r => by simp only [Option.elim, coeffs, Submodule.map_iSup, ← h.rel, ← map_comp]; congr! 5; exact LinearMap.ext fun _ => funext fun _ => h.const ..
  simp only [Submodule.map_iSup, Robustness.spans, Row.span, ← src, ← map_comp]; congr! 5
  exact LinearMap.ext fun _ => funext fun _ => by simp [lin_apply, h.const]

variable [OpField K] {X : Polarised K Unit d}

variable (X Λ k) in
structure Body where
  V : Type
  [group : AddCommGroup V]
  [module : Module Λ V]
  act : X.Lim →+* Module.End Λ V
  lat : Option (Fin k) → ℚ → Submodule Λ (Fin k → V)
  nil : ℚ → Submodule Λ V

attribute [instance] Body.group Body.module

namespace Body
variable (Y : Body Λ k X) (G)

def mat (q : Ω → Fin k → X.Lim) : (Fin k → Y.V) →ₗ[Λ] Ω → Y.V := .pi fun ω => ∑ i, Y.act (od (q ω i)) ∘ₗ .proj i

def span (A : Set (Row X.Lim k Ω)) (t : ℚ) : Submodule Λ (Ω → Y.V) := ⨆ x ∈ A, (Y.lat x.src (t - x.deg)).map (Y.mat x.q)

abbrev limitModule₂ (P : Formal X.Lim k) : SubquotientModule₂ ℚ X.Lim Λ := ⟨P.Ω → Y.V, fun _ _ s => (Y.act (ev s)).compLeft _, fun t => G.closure (Y.span P.gen (t - P.e)),
  fun t => G.closure (Y.span P.rel (t - P.e) ⊔ pi .univ fun _ => Y.nil (t - P.e))⟩

structure IsDirectSumOfModel (M : Presentation X.Lim Λ k) (Z : Submodule Λ M.W) (μ : ScaledLengthModel X) (φ : ℚ → Fin J → M.W →ₗ[Λ] Y.V) : Prop where
  comm {a b z} : z ∈ μ.𝓡.sec (b - a) → a ≤ μ.τ → b ≤ μ.τ → ∀ l ξ, Y.act z (φ a l ξ) = φ b l (M.const (μ.π a b z) ξ)
  lat (r : Option (Fin k)) {t} : t ≤ μ.τ → Same G (⨆ l, (r.elim ⊤ (coeffs M)).map ((φ t l).compLeft _)) (Y.lat r t)
  nil {t} : t ≤ μ.τ → Same G (⨆ l, Z.map (φ t l)) (Y.nil t)
  ker {t} {ξ : Fin J → M.W} : t ≤ μ.τ → ∑ l, φ t l (ξ l) = 0 → ∀ l, M.const (μ.π t t 1) (ξ l) = 0
end Body

variable (Ω) in
def total (φ : Fin J → V →ₗ[Λ] V') : (Fin J → Ω → V) →ₗ[Λ] Ω → V' := ∑ l, (φ l).compLeft Ω ∘ₗ .proj l

@[simp] theorem total_apply (φ : Fin J → V →ₗ[Λ] V') (ξ ω) : total Ω φ ξ ω = ∑ l, φ l (ξ l ω) := by simp [total]

theorem map_total (φ : Fin J → V →ₗ[Λ] V') (A : Submodule Λ (Ω → V)) : (pi .univ fun _ => A).map (total Ω φ) = ⨆ l, A.map ((φ l).compLeft Ω) := by
  simp only [← iSup_map_single, Submodule.map_iSup, ← map_comp]; congr! 3 with l
  exact LinearMap.ext fun ξ => funext fun ω => by rw [LinearMap.comp_apply, total_apply, Fintype.sum_eq_single l (by simp +contextual)]; simp

namespace Body.IsDirectSumOfModel
variable [NeZero d] {Y : Body Λ k X} {M M' : Presentation X.Lim Λ k} {p : M.W →ₗ[Λ] M'.W} {μ : ScaledLengthModel X} {φ : ℚ → Fin J → M.W →ₗ[Λ] Y.V} (h : Y.IsDirectSumOfModel G M p.ker μ φ)
  {P : Formal X.Lim k} {t : ℚ}
include h

theorem span {A : Set (Row X.Lim k Ω)} (mem : ∀ x ∈ A, 0 ≤ x.deg ∧ x.In μ.𝓡) (l : t ≤ μ.τ) :
    Same G (⨆ i, (spans M μ.π A t).map ((φ t i).compLeft Ω)) (Y.span A t) := by
  simp only [spans, iSup_image, Submodule.map_iSup, iSup_comm (ι := Fin J)]
  refine .iSup fun x => .iSup fun m => have k := (sub_le_self t (mem x m).1).trans l; .trans (.of_eq ?_) ((h.lat x.src k).map _)
  simp only [Row.span, Submodule.map_iSup, ← map_comp]; congr! 3
  refine LinearMap.ext fun ξ => funext fun ω => ?_
  simp [Body.mat, lin_apply, fun i => h.comm ((mem x m).2.od μ.full t ω i) k l]

theorem exists_covers (o : Onto M M' p) (mem : ∀ x ∈ P.gen ∪ P.rel, 0 ≤ x.deg ∧ x.In μ.𝓡) :
    ∃ N f g, Covers G μ.𝓡 (μ.τ + P.e) N (copies J (P.presentationModule M' μ.π)) f ∧ Covers G μ.𝓡 (μ.τ + P.e) N (Y.limitModule₂ G P) g := by
  let Z : Submodule Λ (P.Ω → M.W) := pi .univ fun _ => p.ker
  have src := over_copies ((Formal.over (M := M) (μ := μ) fun x m => (mem x m).2).quot (A := fun _ => Z) fun _ _ _ _ ξ m ω i =>
      (o.const ..).trans ((congrArg _ (m ω i)).trans (map_zero _))) J
  have le {t} (l : t ≤ μ.τ + P.e) := sub_le_iff_le_add.2 l
  refine ⟨_, fun _ => (p.compLeft P.Ω).compLeft _, fun t => total P.Ω (φ (t - P.e)), ⟨src, fun _ _ _ ξ => funext₂ fun _ _ => (o.const ..).symm, fun _ => ?_, fun _ => .of_eq ?_,
    fun _ z i _ => mem_sup_right fun ω _ => (o.const ..).trans ((congrArg _ (congrFun₂ z i ω)).trans (map_zero _))⟩, src, fun {a b s} m la lb ξ => funext fun ω => ?_,
    fun l => ?_, fun l => ?_, fun l z i _ => Set.mem_of_eq_of_mem (y := (0 : P.Ω → M.W))
      (funext fun ω => by simpa using! h.ker (le l) ((total_apply ..).symm.trans (congrFun z ω)) i) (Submodule.zero_mem _)⟩
  · simp only [map_pi, o.spans]; exact ⟨.of_eq rfl, le_rfl⟩
  · simp [map_pi, o.spans, Z, show p.ker.map p = ⊥ from LinearMap.le_ker_iff_map.1 le_rfl, -Submodule.map_iSup, -Set.mem_image]
  · simp [h.comm (a := a - P.e) (b := b - P.e) (z := ev s) (by rw [sub_sub_sub_cancel_right]; exact μ.full.move _ m) (le la) (le lb)]
  · have := (Same.of_eq (map_total ..)).trans (h.span (fun x m => mem x (.inl m)) (le l))
    exact ⟨this.trans (.closure _), G.le_closure_iff.2 this.1⟩
  refine .trans (.of_eq ?_) (((h.span (fun x m => mem x (.inr m)) (le l)).sup (C := pi .univ fun _ => ⨆ i, p.ker.map (φ _ i))
    ⟨by rw [G.pi, Finset.sum_eq_zero fun _ _ => (h.nil (le l)).1], by rw [G.pi, Finset.sum_eq_zero fun _ _ => (h.nil (le l)).2]⟩).trans (.closure _))
  classical
  refine (map_total ..).trans ?_
  simp only [Pi.sup_apply, Submodule.map_sup, iSup_sup_eq, Z, map_pi]
  exact congrArg _ (by simp only [← iSup_map_single, Submodule.map_iSup]; exact iSup_comm)

theorem len (o : Onto M M' p) (mem : ∀ x ∈ P.gen ∪ P.rel, 0 ≤ x.deg ∧ x.In μ.𝓡) (l : t ≤ μ.τ + P.e) :
    G (Y.span P.gen (t - P.e)) (Y.span P.rel (t - P.e) ⊔ pi .univ fun _ => Y.nil (t - P.e)) = J * (P.presentationModule M' μ.π).len G t := by
  obtain ⟨N, f, g, a, b⟩ := h.exists_covers o mem
  rw [← len_copies, a.len l, ← b.len l]
  simp [SubquotientModule₂.len, SubquotientModule₂.part, show (1 : Module.End Λ Y.V).compLeft P.Ω = .id from rfl]
end Body.IsDirectSumOfModel
end FormsAsCovers.Summit.Robustness.Bridge
