import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.Ultralimit.ModuleLimit
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.FlatLine
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open Filter Function
open LinearMap (funLeft)
open scoped UpperHalfPlane
variable {I R S W ι α β : Type} [Ring R] [Algebra ℂ R] [HasDim R] [Ring S] [Algebra ℂ S] [HasDim S] [AddCommGroup W] [Module S W] [Module ℂ W]
  [IsScalarTower ℂ S W] {τ : Bool → ℍ} {𝒰 : Filter I} {a : I → Near R ι τ} [Finite α] [Finite β]

variable (S W 𝒰 a) in
structure NearLimit extends ModLimit R (fun i => (a i).M) 𝒰 S W

namespace NearLimit
variable (Λ : NearLimit S W 𝒰 a) {f f' : Bool} {s s' : ι → ℤ} {c c' : ℂ} {y : α → ℂ} {w w' : α → W} {φ : ℂ → W}

def code (f : Bool) (s : ι → ℤ) (d : ℤ) (c : ℂ) (y : α → ℂ) : Submodule S (α → W) := Λ.lim fun i => (a i).F.code (a i).M f s d c y

def Γ (f : Bool) (s : ι → ℤ) : Layers.Line S W := fun d c => ⨅ (α : Type) (_ : Finite α) (y : α → ℂ), (Λ.code f s d c y).comap (funLeft S W y)

variable {Λ}

theorem mem_Γ {d} : φ ∈ Λ.Γ f s d c ↔ ∀ (α : Type) [Finite α] (y : α → ℂ), φ ∘ y ∈ Λ.code f s d c y := by
  simp only [Γ, Submodule.mem_iInf]; rfl

theorem restrict {d} (m : w ∈ Λ.code f s d c y) (k : β → α) : w ∘ k ∈ Λ.code f s d c (y ∘ k) :=
  (Λ.lim_comap k _).le <| Λ.mono (fun i _ m =>
    let ⟨φ, m, e⟩ := ((a i).F.mem_code _).1 m; ((a i).F.mem_code _).2 ⟨φ, m, fun j => e (k j)⟩) m

theorem transfer {d d'} (g u : ℂ → ℂ) (h : ∀ i, ∀ φ ∈ (a i).F.Γ f s d c, (fun y => g y • φ (u y)) ∈ (a i).F.Γ f' s' d' c')
    (m : φ ∈ Λ.Γ f s d c) : (fun y => g y • φ (u y)) ∈ Λ.Γ f' s' d' c' := mem_Γ.2 fun α _ y => by
  classical
  have := Fintype.ofFinite α
  have := (Λ.lim_matrix (.diagonal (g ∘ y)) fun i => (a i).F.code (a i).M f' s' d' c' y).le <| Λ.mono (fun i w m => by
    obtain ⟨φ, m, e⟩ := ((a i).F.mem_code _).1 m
    exact ((a i).F.mem_code _).2 ⟨_, h i φ m, fun j => by rw [matLin_apply, matAct_diagonal]; exact congrArg _ (e j)⟩) (mem_Γ.1 m α (u ∘ y))
  rwa [Submodule.mem_comap, matLin_apply, matAct_diagonal] at this

theorem automorphic {d} (m : φ ∈ Λ.Γ f s d c) : Automorphic (τ f) d c φ := fun p y => by
  have := (Λ.lim_matrix (.of fun _ : Unit => ![1, -multiplier (τ f) d c p y]) fun _ => ⊥).le <| Λ.mono (fun i w m => by
    obtain ⟨φ, m, e⟩ := ((a i).F.mem_code _).1 m
    refine (Submodule.mem_bot R).2 (funext fun _ => Subtype.ext ?_)
    simp [← e, (a i).F.automorphic m p y]) (mem_Γ.1 m _ ![y + period (τ f) p, y])
  simpa [funext_iff, add_neg_eq_zero] using this

theorem scale {d} {n : ℤ} (z : n ≠ 0) (m : φ ∈ Λ.Γ f s d c) : (fun y => φ (n * y)) ∈ Λ.Γ f (n • s) (n ^ 2 * d) (n * c) := by
  simpa only [one_smul] using transfer (fun _ => 1) (n * ·) (fun i _ m => by simpa only [one_smul] using (a i).F.scale z m) m

theorem shift {d} (m : φ ∈ Λ.Γ f s d c) (b : ℂ) : (fun y => φ (y + b)) ∈ Λ.Γ f s d (c + d * b) := by
  simpa only [one_smul] using transfer (fun _ => 1) (· + b) (fun i _ m => by simpa only [one_smul] using (a i).F.shift b m) m

variable [Fintype ι] [DecidableEq ι] {e : Bool ↪ ι} (h : Converges 𝒰 a e) (z : s ≠ 0) {d : ℕ}
include h z

theorem code_ext (m : w ∈ Λ.code f s d c y) (n : w' ∈ Λ.code f s d c y) (k : Fin d → α) (ap : Apart (τ f) (y ∘ k)) (q : w ∘ k = w' ∘ k) : w = w' := by
  have := Λ.le_of_near (X := fun i => (a i).F.code (a i).M f s d c y ⊓ .comap (funLeft R _ k) ⊥) (Y := fun _ => ⊥) fun ε p =>
    (h.line f c y k z ap ε p).mono fun i l => by simpa using l.1
  rw [Λ.lim_inf, Λ.lim_comap k fun _ => ⊥, Λ.lim_bot, Λ.lim_bot] at this
  exact sub_eq_zero.1 (this ⟨Submodule.sub_mem _ m n, sub_eq_zero.2 q⟩)

variable (Λ) in
theorem code_onto (c) (y : α → ℂ) (k : Fin d → α) (ap : Apart (τ f) (y ∘ k)) (v : Fin d → W) : ∃ w ∈ Λ.code f s d c y, w ∘ k = v := by
  have := Λ.le_of_near (Y := fun i => ((a i).F.code (a i).M f s d c y).map (funLeft R _ k)) (X := fun _ => ⊤) fun ε p =>
    (h.line f c y k z ap ε p).mono fun i l => by simpa using l.2
  rw [Λ.lim_top, Λ.lim_map] at this
  exact this (x := v) trivial

variable (Λ) in
theorem exists_section (c) {u : Fin d → ℂ} (ap : Apart (τ f) u) (v : Fin d → W) : ∃ φ ∈ Λ.Γ f s d c, φ ∘ u = v := by
  choose b m q using fun x => Λ.code_onto h z c (Option.elim · x u) some ap v
  have key {α : Type} [Finite α] (y : α → ℂ) : (b · none) ∘ Sum.elim u y ∈ Λ.code f s d c (Sum.elim u y) ∧ (b · none) ∘ u = v := by
    obtain ⟨w, n, r⟩ := Λ.code_onto h z c (Sum.elim u y) .inl ap v
    have : (b · none) ∘ Sum.elim u y = w := funext fun j => congrFun (code_ext h z (w' := w ∘ (Option.elim · j .inl)) (m (Sum.elim u y j))
      (by convert restrict n (Option.elim · j .inl) with o; cases o <;> rfl) some ap ((q _).trans r.symm)) none
    exact ⟨this ▸ n, r ▸ this ▸ rfl⟩
  exact ⟨(b · none), mem_Γ.2 fun α _ y => restrict (key y).1 .inr, (key u).2⟩

theorem code_eq (k : Fin d → α) (ap : Apart (τ f) (y ∘ k)) : Λ.code f s d c y = (Λ.Γ f s d c).map (funLeft S W y) :=
  le_antisymm (fun w m => let ⟨φ, n, q⟩ := Λ.exists_section h z c ap (w ∘ k); ⟨φ, n, code_ext h z (mem_Γ.1 n α y) m k ap q⟩)
    (Submodule.map_le_iff_le_comap.2 fun _ m => mem_Γ.1 m α y)

variable (Λ) in
theorem isFlat (f : Bool) : Layers.IsFlat (τ f) (Λ.Γ f s) where
  automorphic := automorphic
  shift := shift
  mul g := transfer _ id fun i _ => (a i).F.mul g
  eval {d u} c v ap := by
    obtain ⟨φ, m, q⟩ := Λ.exists_section h z c ap v
    exact ⟨φ, ⟨m, congrFun q⟩, fun ψ n => funext fun x => congrFun (code_ext h z (mem_Γ.1 n.1 _ (Option.elim · x u)) (mem_Γ.1 m _ _) some ap
      ((funext n.2).trans q.symm)) none⟩
