import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.Ultralimit.FlatLines
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.NearLimit
open Filter Function
open LinearMap (funLeft)
open Layers (plane)
open scoped UpperHalfPlane
variable {I R S W ι α β : Type} [Ring R] [Algebra ℂ R] [HasDim R] [Ring S] [Algebra ℂ S] [HasDim S] [AddCommGroup W] [Module S W] [Module ℂ W]
  [IsScalarTower ℂ S W] {τ : Bool → ℍ} {𝒰 : Filter I} {a : I → Near R ι τ} [Finite α] [Finite β] (Λ : NearLimit S W 𝒰 a) {q : Pair ι} {d : ℕ}

def grid (q : Pair ι) (d : ℤ) (y : α → ℂ) : Submodule S (α × α → W) := Λ.lim fun i => (a i).F.grid (a i).M q d y

theorem mem_grid {d} {y : α → ℂ} {w} : w ∈ Λ.grid q d y ↔ (∀ j, w ∘ (·, j) ∈ Λ.code q.f q.s d 0 y) ∧ (∀ j, w ∘ (j, ·) ∈ Λ.code q.f' q.t d 0 y) ∧
    (q.f = q.f' → ∀ b, w ∘ Subtype.val ∈ Λ.code q.f (q.s + q.t) (d + d) (d * y b) fun p : {p : α × α // y p.1 = y p.2 + y b} => y p.1.2) := by
  by_cases e : q.f = q.f'
  · simp only [grid, Invariant.grid, iInf_pos e, Λ.lim_inf, Λ.lim_iInf, Λ.lim_comap, Submodule.mem_inf, Submodule.mem_iInf, and_assoc, imp_iff_right e]; rfl
  · simp only [grid, Invariant.grid, iInf_neg e, inf_top_eq, Λ.lim_inf, Λ.lim_iInf, Λ.lim_comap, Submodule.mem_inf, Submodule.mem_iInf]
    simp only [e, false_imp_iff, and_true]; rfl

theorem restrict_grid {d} {y : α → ℂ} {w} (m : w ∈ Λ.grid q d y) (k : β → α) : w ∘ Prod.map k k ∈ Λ.grid q d (y ∘ k) :=
  have m := Λ.mem_grid.1 m
  Λ.mem_grid.2 ⟨fun j => restrict (m.1 (k j)) k, fun j => restrict (m.2.1 (k j)) k, fun e b =>
    restrict (m.2.2 e (k b)) fun p : {p : β × β // y (k p.1) = y (k p.2) + y (k b)} => ⟨p.1.map k k, p.2⟩⟩

def values (q : Pair ι) (u u' : Fin d → ℂ) (Y : Finset ℂ) : Submodule S (Fin d × Fin d → W) := Λ.lim fun i =>
  ((a i).F.grid (a i).M q d (Sum.elim (Sum.elim u u') ((↑) : Y → ℂ))).map (funLeft R _ (Prod.map (.inl ∘ .inl) (.inl ∘ .inr)))

variable {u u' : Fin d → ℂ}

theorem mem_values {Y : Finset ℂ} {v} : v ∈ Λ.values q u u' Y ↔
    ∃ w ∈ Λ.grid q d (Sum.elim (Sum.elim u u') ((↑) : Y → ℂ)), w ∘ Prod.map (.inl ∘ .inl) (.inl ∘ .inr) = v := by
  rw [values, Λ.lim_map]; rfl

theorem values_antitone : Antitone (Λ.values q u u') := fun Y Z l v n => by
  obtain ⟨w, m, rfl⟩ := Λ.mem_values.1 n
  let k : (Fin d ⊕ Fin d) ⊕ Y → (Fin d ⊕ Fin d) ⊕ Z := Sum.map id fun y => ⟨y, l y.2⟩
  exact Λ.mem_values.2 ⟨w ∘ Prod.map k k, by convert Λ.restrict_grid m k using 2; ext (_ | _) <;> rfl, rfl⟩

variable [Fintype ι] [DecidableEq ι] {e : Bool ↪ ι} (h : Converges 𝒰 a e)
include h

theorem extend_values (zs : q.s ≠ 0) (zt : q.t ≠ 0) (ap : Apart (τ q.f) u) (ap' : Apart (τ q.f') u') {v} (m : ∀ Y, v ∈ Λ.values q u u' Y) :
    ∃ Φ ∈ plane (Λ.Γ q.f q.s d 0) (Λ.Γ q.f' q.t d 0), (q.f = q.f' → ∀ b, (fun y => Φ (y + b) y) ∈ Λ.Γ q.f (q.s + q.t) (d + d) ((d : ℤ) * b)) ∧
      ∀ p, Φ (u p.1) (u' p.2) = v p := by
  choose ψ mψ eψ using fun j => Λ.exists_section h zs 0 ap fun i => v (i, j)
  choose Φ mΦ eΦ using fun y => Λ.exists_section h zt 0 ap' (ψ · y)
  have key {α : Type} [Finite α] (y : α → ℂ) : (fun p => Φ (y p.1) (y p.2)) ∈ Λ.grid q d y := by
    obtain ⟨w, n, rfl⟩ := Λ.mem_values.1 (m (Set.finite_range y).toFinset)
    have g := Λ.mem_grid.1 n
    have row j := code_ext h zs (mem_Γ.1 (mψ j) _ _) (g.1 (.inl (.inr j))) (.inl ∘ .inl) ap (eψ j)
    have col i := code_ext h zt (mem_Γ.1 (mΦ _) _ _) (g.2.1 i) (.inl ∘ .inr) ap' ((eΦ _).trans (funext fun j => congrFun (row j) i))
    convert Λ.restrict_grid n fun j => .inr ⟨y j, by simp⟩ using 1
    · rfl
    · exact funext fun p => congrFun (col (.inr ⟨y p.1, by simp⟩)) (.inr ⟨y p.2, by simp⟩)
  exact ⟨Φ, ⟨fun z => mem_Γ.2 fun α _ y => restrict ((Λ.mem_grid.1 (key (Option.elim · z y))).1 none) some, mΦ⟩,
    fun e b => mem_Γ.2 fun α _ y => restrict ((Λ.mem_grid.1 (key (Option.elim · b (Sum.elim (y · + b) y)))).2.2 e none)
      fun j => ⟨(some (.inl j), some (.inr j)), rfl⟩, fun p => (congrFun (eΦ _) p.2).trans (congrFun (eψ p.2) p.1)⟩

theorem exists_plane (k : Compatible q.f q.s q.f' q.t) (zs : q.s ≠ 0) (zt : q.t ≠ 0) (c c' : ℂ) (w : W) :
    ∃ Φ ∈ plane (Λ.Γ q.f q.s 1 c) (Λ.Γ q.f' q.t 1 c'), (q.f = q.f' → (fun y => Φ y y) ∈ Λ.Γ q.f (q.s + q.t) 2 (c + c')) ∧ Φ 0 0 = w := by
  have ap {t} (x : ℂ) : Apart t fun _ : Fin 1 => x := Subsingleton.pairwise
  have A := Λ.isFlat h zs q.f
  have B := Λ.isFlat h zt q.f'
  obtain ⟨φ, ⟨mφ, eφ⟩, -⟩ := A.eval 0 (fun _ => w) (ap c)
  obtain ⟨ψ, ⟨mψ, eψ⟩, -⟩ := B.eval 0 (fun _ => φ 0) (ap c')
  obtain ⟨Φ, m, g, v⟩ := Λ.extend_values h zs zt (ap 0) (ap 0) (v := fun _ => ψ 0) fun Y => by
    let y := Sum.elim (Sum.elim (fun _ : Fin 1 => 0) fun _ : Fin 1 => 0) ((↑) : Y → ℂ)
    have := Λ.le_of_near fun ε p => (h.plane q y (.inl ∘ .inl) k rfl ε p).mono fun i l => l.trans_eq (by rw [realDim_top])
    rw [Λ.lim_top, Λ.lim_map] at this
    obtain ⟨w, m, v⟩ := this (x := fun _ => ψ 0) trivial
    refine Λ.mem_values.2 ⟨w, m, funext fun p => ?_⟩
    obtain ⟨χ, -, e⟩ := (code_eq h zt (.inl ∘ .inl) (y := y) (ap 0)).le ((Λ.mem_grid.1 m).2.1 (.inl (.inl p.1)))
    exact (congrFun e (.inl (.inr p.2))).symm.trans ((congrFun e (.inl (.inl p.2))).trans (congrFun v p))
  refine ⟨fun y z => Φ (y + c) (z + c'), ⟨fun z => by simpa using shift (m.1 (z + c')) c, fun y => by simpa using shift (m.2 (y + c)) c'⟩, fun e => ?_, ?_⟩
  · convert shift (g e (c - c')) c' using 2 <;> push_cast <;> ring_nf
  · have := B.ext (m.2 0) mψ (ap 0) (by simp) fun _ => v (0, 0)
    have := A.ext (m.1 c') mφ (ap 0) (by simp) fun _ => this ▸ eψ 0
    simpa [← this] using eφ 0
