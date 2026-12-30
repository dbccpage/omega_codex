import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.LineBundleTwist
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.OperatorModules
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.LineSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Tensor
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.TwistMixture
open GaussianFoundations GaussianFoundations.Laurent Function Submodule
open scoped UpperHalfPlane

section
variable {R H ι α : Type} [Ring R] [Algebra ℂ R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H] {τ : Bool → ℍ} [Fintype ι]

theorem mem_span_of {A B : Set H} {v} (T : H →ₗ[R] H) (m : v ∈ span R A) (h : ∀ v ∈ A, T v ∈ B) : T v ∈ span R B :=
  (span_le (p := (span R B).comap T)).2 (fun v m => subset_span (h v m)) m

variable (R H) in
def mixture (τ : ℍ) (θ : ℂ → α → ℂ) (d : α → ℤ) (c : α → ℂ) : Submodule R (ℂ → α → H) :=
  span R {φ | ∃ (g : α → ℂ → ℂ) (v : H), (∀ a, g a ∈ Sec τ (d a) (c a)) ∧ φ = fun y a => (g a y / θ y a) • v}

def subsheaf (L : α → Bundle τ ι) (F : (Bool → ι → ℂ) → Submodule R (α → H)) (p : ∀ {x x'}, Same τ x x' → F x' = F x) : Presheaf R (α → H) τ ι :=
  let A f x s d c := mixture R H (τ f) (fun y a => (L a).θ (x + along f s y)) (fun a => deg (L a) f s + d) fun a => par (L a) f x s + c
  { fibre := F
    Γ f x s d c := A f x s d c ⊓ pi .univ fun y => F (x + along f s y)
    fibre_eq := p
    periodic f s d c h := by
      simp only [p (same_add h _)]; congr 1
      refine periodic_of_le (Γ := (A f · s d c)) h fun x x' h => span_mono ?_
      rintro _ ⟨g, v, m, rfl⟩
      refine ⟨_, v, fun a => Sec.cast (Sec.mul (ratio_mem (L a) h f s) (m a)) (zero_add _) (by ring), ?_⟩
      ext y a; congr 1; field_simp [(L a).ne_zero]
    mem_fibre y m := m.2 y trivial
    automorphic {f x s d c φ} m := by
      refine span_induction ?_ .zero (fun _ _ _ _ => .add) (fun r _ _ h p y => by simp [h p y, smul_comm r]) m.1
      rintro _ ⟨g, v, m, rfl⟩ p y; ext a
      simp only [((m a).2.div ((L a).automorphic f x s)).cast (d' := d) (c' := c) (by ring) (by ring) p y, smul_assoc, Pi.smul_apply]
    shift {f x s d c φ} b m := ⟨mem_span_of (.funLeft R _ (· + b)) m.1 <| by
      rintro _ ⟨g, v, m, rfl⟩
      exact ⟨_, v, fun a => Sec.cast (Sec.shift (m a) b) rfl (by simp only [par_along, Int.cast_add]; ring), by simp only [along_shift]; rfl⟩,
      fun y _ => by simpa only [along_shift] using m.2 _ trivial⟩
    scale {f x s d c φ k} _ m := ⟨mem_span_of (.funLeft R _ ((k : ℂ) * ·)) m.1 <| by
      rintro _ ⟨g, v, m, rfl⟩
      exact ⟨_, v, fun a => Sec.cast (Sec.scale (m a) k) (by simp only [deg_smul, mul_add]) (by simp only [par_smul, mul_add]), by simp only [along_smul]; rfl⟩,
      fun y _ => by simpa only [along_smul] using m.2 _ trivial⟩
    mul {f x s d c d' c' φ k} h m := ⟨mem_span_of (times R k) m.1 <| by
      rintro _ ⟨g, v, m, rfl⟩
      exact ⟨_, v, fun a => Sec.cast (Sec.mul h (m a)) (by ring) (by ring), by ext; simp [smul_smul, mul_div_assoc]⟩,
      fun y _ => smul_of_tower_mem _ _ (m.2 y trivial)⟩ }

end

variable {K : Lin} [Scalars K] {α : Type} [Fintype α] {θ : ℂ → α → ℂ} {S : Sheaf.FunctionSpace K ℂ α}

def cols (θ : ℂ → α → ℂ) (S : Sheaf.FunctionSpace K ℂ α) : Submodule (Op K)ᵐᵒᵖ (ℂ → α → Op K) where
  carrier := {ψ | ∀ w, (fun y a => θ y a • ψ y a w) ∈ S}
  zero_mem' _ := by convert S.zero_mem; simp
  add_mem' a b w := by convert S.add_mem (a w) (b w); simp
  smul_mem' c _ h w := h (c.unop w)

theorem mem_cols {ψ} : ψ ∈ cols θ S ↔ ∀ w, (fun y a => θ y a • ψ y a w) ∈ S := .rfl

theorem cols_all (n : ∀ y a, θ y a ≠ 0) (τ d c) : cols θ (Sheaf.allSections K τ d c) = mixture _ _ τ θ d c := by
  classical
  refine le_antisymm (fun ψ m => ?_) (span_le.2 ?_)
  · choose q g h _ e using fun a => Sheaf.exists_nodes (Sec τ (d a) (c a))
    have : ψ = ∑ a, ∑ j, fun y b => ((if b = a then g a j else 0) y / θ y b) • θ (q a j) a • ψ (q a j) a := by
      funext y b
      simp only [Finset.sum_apply]
      rw [Fintype.sum_eq_single b fun a n => by simp [n.symm]]
      refine smul_right_injective _ (n y b) ?_
      ext w
      simpa [Finset.smul_sum, smul_smul, ← mul_assoc, mul_div_cancel₀ _ (n y b)] using Sheaf.eq_sum_of_tensor (m w) fun f m => e b f m y
    rw [this]
    exact sum_mem fun a _ => sum_mem fun j _ => subset_span ⟨_, _, fun b => by split; exacts [‹b = a› ▸ h a j, zero_mem _], rfl⟩
  · rintro _ ⟨g, v, m, rfl⟩ w
    exact subset_span ⟨g, v w, m, by simp [smul_smul, mul_div_cancel₀ _ (n _ _)]⟩

variable [Ranked K] [Complete K] [∀ (ι : Type) [Finite ι], ComplementedLattice (K.Sub ι)]

theorem dim_cols (n : ∀ y a, θ y a ≠ 0) (h : Sheaf.IsSpace S) : dim (cols θ S) = .ofReal (Sheaf.dim S) := by
  obtain ⟨t, i⟩ := h.exists_separating
  let T : (ℂ → α → Op K) →ₗ[(Op K)ᵐᵒᵖ] t × α → Op K := .pi fun p => θ p.1 p.2 • LinearMap.proj (φ := fun _ => Op K) p.2 ∘ₗ .proj p.1.1
  rw [h.dim_eq_rk (y := ((↑) : t → ℂ)) fun φ m k => i φ m fun q m => k ⟨q, m⟩, ← dim_columnsOf, ← dim_map_eq (f := T)]
  · congr 1
    refine le_antisymm (map_le_iff_le_comap.2 fun ψ m w => h.mem_values.2 ⟨_, m w, by simp [T]⟩) ?_
    obtain ⟨k, X, A, e⟩ := id h
    have : Sheaf.values S ((↑) : t → ℂ) = mapC (.of fun p : t × α => A p.1 p.2) X := by
      ext w; simp only [h.mem_values, e, mem_mapC, exists_exists_and_eq_and]; rfl
    rw [this, columnsOf_mapC]
    rintro _ ⟨v, m, rfl⟩
    exact ⟨fun y a => (θ y a)⁻¹ • matAct (A y) v a, fun w => (e _).2 ⟨_, m w, by ext; simp [n]⟩, funext fun p => by simp [T, n]⟩
  · intro ψ m e; ext y a w
    simpa [n] using congr($(i _ (m w) fun q k => funext fun a => by simpa [T] using congr($e (⟨q, k⟩, a) w)) y a)

theorem realDim_cols (n : ∀ y a, θ y a ≠ 0) (h : Sheaf.IsSpace S) : realDim (cols θ S) = Sheaf.dim S := by simp [realDim, dim_cols n h, Sheaf.dim_nonneg]
