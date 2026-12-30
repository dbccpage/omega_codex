import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.RankComparison

noncomputable section
namespace GaussianFoundations.Laurent.Converse
open Submodule MulOpposite LinearMap
variable {R : Type} [OpField R] {ι κ V : Type} [Finite ι] [Finite κ] [AddCommGroup V] [Module Rᵐᵒᵖ V] {N N' : Submodule Rᵐᵒᵖ V}
  {φ : V →ₗ[Rᵐᵒᵖ] R} {u v : V}

theorem exists_pivot (h : N.FG) (φ : V →ₗ[Rᵐᵒᵖ] R) : ∃ u ∈ N, ∀ v ∈ N, φ u * φ v = φ v := by
  induction N, h using fg_induction with
  | singleton v =>
    obtain ⟨y, r⟩ := OpField.regular (φ v)
    exact ⟨op y • v, smul_mem _ _ (mem_span_singleton_self v), by simp [mem_span_singleton, ← mul_assoc, r]⟩
  | sup N N' _ _ p q =>
    obtain ⟨u, m, p⟩ := p; obtain ⟨w, n, q⟩ := q
    obtain ⟨y, r⟩ := OpField.regular (φ w - φ u * φ w)
    refine ⟨u + op (y * (1 - φ u)) • (w - op (φ w) • u),
      add_mem (mem_sup_left m) (smul_mem _ _ (sub_mem (mem_sup_right n) (smul_mem _ _ (mem_sup_left m)))), fun _ h => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 h
    have k : φ (u + op (y * (1 - φ u)) • (w - op (φ w) • u)) = φ u + (φ w - φ u * φ w) * (y * (1 - φ u)) := by
      simp only [map_add, map_sub, map_smul, op_smul_eq_mul]
    rw [k, map_add, mul_add, ← q b hb, ← mul_assoc _ (φ w)]
    congr 2
    · simp [add_mul, mul_assoc, one_sub_mul, p a ha]
    · rw [add_mul, mul_assoc, mul_assoc, one_sub_mul, ← mul_assoc, r]; simp

@[simps] def along (u : V) : R →ₗ[Rᵐᵒᵖ] V where
  toFun a := op a • u
  map_add' _ _ := add_smul ..
  map_smul' a b := mul_smul a (op b) u

theorem fg_inf_ker (h : N.FG) (φ : V →ₗ[Rᵐᵒᵖ] R) : (N ⊓ ker φ).FG := by
  obtain ⟨u, m, p⟩ := exists_pivot h φ
  convert h.map (LinearMap.id - along u ∘ₗ φ)
  refine le_antisymm (fun v k => ⟨v, k.1, by simp [mem_ker.1 k.2]⟩) ?_
  rintro _ ⟨v, k, rfl⟩
  exact ⟨sub_mem k (smul_mem _ _ m), by simp [p v k]⟩

theorem exists_proj {N : Submodule Rᵐᵒᵖ (ι → R)} (h : N.FG) : ∃ p : Module.End Rᵐᵒᵖ (ι → R), IsProj N p := by
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ p : Module.End Rᵐᵒᵖ (ι → R), (∀ v, p v ∈ N) ∧ ∀ i ∈ s, ∀ v ∈ N, p v i = v i from
    (this .univ).imp fun p k => ⟨k.1, fun v m => funext fun i => k.2 i (by simp) v m⟩
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s _ k =>
    obtain ⟨p, m, e⟩ := k
    let φ : (ι → R) →ₗ[Rᵐᵒᵖ] R := proj i ∘ₗ (1 - p)
    obtain ⟨u, n, q⟩ := exists_pivot h φ
    refine ⟨p + along (u - p u) ∘ₗ φ, fun v => add_mem (m v) (smul_mem _ _ (sub_mem n (m u))), (Finset.forall_mem_cons ..).2 ⟨fun v k => ?_, fun j l v k => ?_⟩⟩
    · exact eq_sub_iff_add_eq'.1 (q v k)
    · simp [e j l u n, e j l v k]

@[simp] def commonKernel₂ : List (V →ₗ[Rᵐᵒᵖ] R) → Submodule Rᵐᵒᵖ V
  | [] => ⊤
  | φ :: l => ker φ ⊓ commonKernel₂ l

variable (R ι) in
def coords : List ((ι → R) →ₗ[Rᵐᵒᵖ] R) := (@Finset.univ ι (.ofFinite ι)).toList.map proj

theorem mem_commonKernel_iff {l : List (V →ₗ[Rᵐᵒᵖ] R)} : v ∈ commonKernel₂ l ↔ ∀ φ ∈ l, φ v = 0 := by induction l <;> simp [*]
@[simp] theorem kers_coords_eq_bot : commonKernel₂ (coords R ι) = ⊥ := by ext; simp [mem_commonKernel_iff, coords, funext_iff]

theorem fg_inf_ker_pi (h : N.FG) (f : V →ₗ[Rᵐᵒᵖ] ι → R) : (N ⊓ ker f).FG := by
  suffices ∀ l, (N ⊓ (commonKernel₂ l).comap f).FG by simpa using this (coords R ι)
  intro l
  induction l generalizing N with
  | nil => simpa
  | cons φ l k => simpa [inf_assoc, ker_comp] using k (fg_inf_ker h (φ ∘ₗ f))

theorem fg_inf_comap {Y : Submodule Rᵐᵒᵖ (ι → R)} (h : N.FG) (k : Y.FG) (f : V →ₗ[Rᵐᵒᵖ] ι → R) : (N ⊓ Y.comap f).FG := by
  obtain ⟨p, e⟩ := exists_proj k
  convert fg_inf_ker_pi h (p ∘ₗ f - f) using 2
  ext v; simp [sub_eq_zero, e.mem_iff_map_id]

def lead (N : Submodule Rᵐᵒᵖ V) (φ : V →ₗ[Rᵐᵒᵖ] R) : ℝ := ⨆ v : N, ‖φ v‖

theorem lead_le {c : ℝ} : lead N φ ≤ c ↔ ∀ v ∈ N, ‖φ v‖ ≤ c :=
  (ciSup_le_iff ⟨1, Set.forall_mem_range.2 fun _ => rank_le_one _⟩).trans Subtype.forall

theorem le_lead (φ : V →ₗ[Rᵐᵒᵖ] R) (h : v ∈ N) : ‖φ v‖ ≤ lead N φ := lead_le.1 le_rfl v h

theorem lead_eq (m : u ∈ N) (p : ∀ v ∈ N, φ u * φ v = φ v) : lead N φ = ‖φ u‖ :=
  (lead_le.2 fun v k => p v k ▸ rank_mul_le_left ..).antisymm (le_lead φ m)

@[simp] theorem lead_bot : lead ⊥ φ = 0 := by simpa using lead_eq (N := ⊥) (φ := φ) (zero_mem _)

theorem lead_swap_le (h : N.FG) (φ ψ : V →ₗ[Rᵐᵒᵖ] R) : lead N φ + lead (N ⊓ ker φ) ψ ≤ lead N ψ + lead (N ⊓ ker ψ) φ := by
  obtain ⟨u, m, p⟩ := exists_pivot h φ
  obtain ⟨w, n, q⟩ := exists_pivot (fg_inf_ker h φ) ψ
  obtain ⟨z, o, r⟩ := exists_pivot h ψ
  have A := rank_mul_le_left ((1 - ψ w) * ψ z) (ψ u)
  rw [rank_one_sub_mul (q w n) (r w n.1), mul_assoc, r u m, one_sub_mul] at A
  generalize e : ψ u - ψ w * ψ u = a at A
  obtain ⟨y, k⟩ := OpField.regular a
  have B := le_lead φ (show op (1 - y * a) • (u - op (ψ u) • w) ∈ N ⊓ ker ψ from ⟨smul_mem _ _ (sub_mem m (smul_mem _ _ n.1)), mem_ker.2 <| by
    simp only [map_smul, map_sub, op_smul_eq_mul, e, mul_one_sub, ← mul_assoc, k, sub_self]⟩)
  simp only [map_smul, map_sub, op_smul_eq_mul, mem_ker.1 n.2, zero_mul, sub_zero, mul_one_sub, ← mul_assoc] at B
  rw [lead_eq m p, lead_eq n q, lead_eq o r]
  linarith [norm_sub_norm_le (φ u) (φ u * y * a), rank_mul_le_right (φ u * y) a]

@[simp] def leads (N : Submodule Rᵐᵒᵖ V) : List (V →ₗ[Rᵐᵒᵖ] R) → ℝ
  | [] => 0
  | φ :: l => lead N φ + leads (N ⊓ ker φ) l

def dim (N : Submodule Rᵐᵒᵖ (ι → R)) : ℝ := leads N (coords R ι)

variable {N N' : Submodule Rᵐᵒᵖ (ι → R)}

theorem dim_mono (h : N ≤ N') : dim N ≤ dim N' := by
  unfold dim
  induction coords R ι generalizing N N' with
  | nil => rfl
  | cons φ l k => exact add_le_add (lead_le.2 fun _ m => le_lead φ (h m)) (k (inf_le_inf_right _ h))

theorem dim_le {c : ℝ} (h : ∀ v ∈ N, ∀ i, ‖v i‖ ≤ c) : dim N ≤ Nat.card ι * c := by
  let _ := Fintype.ofFinite ι
  suffices ∀ l : List ι, leads N (l.map proj) ≤ l.length * c from (this _).trans (by simp)
  intro l
  induction l generalizing N with
  | nil => simp
  | cons i l k => exact (add_le_add (lead_le.2 fun v m => h v m i) (k (N := N ⊓ ker (proj i)) fun v m => h v m.1)).trans (by simp; linarith)

theorem dim_eq_lead (h : N.FG) (φ : (ι → R) →ₗ[Rᵐᵒᵖ] R) : dim N = lead N φ + dim (N ⊓ ker φ) := by
  suffices ∀ l, leads N l + lead (N ⊓ commonKernel₂ l) φ = lead N φ + leads (N ⊓ ker φ) l by simpa [dim] using this (coords R ι)
  intro l
  induction l generalizing N with
  | nil => simp
  | cons ψ l k =>
    simp only [leads, commonKernel₂, ← inf_assoc, inf_right_comm N (ker φ)]
    linarith [k (fg_inf_ker h ψ), lead_swap_le h φ ψ, lead_swap_le h ψ φ]

theorem dim_exact (h : N.FG) (f : (ι → R) →ₗ[Rᵐᵒᵖ] κ → R) : dim (N ⊓ ker f) + dim (N.map f) = dim N := by
  suffices ∀ l, dim (N ⊓ (commonKernel₂ l).comap f) + leads (N.map f) l = dim N by simpa [dim] using this (coords R κ)
  intro l
  induction l generalizing N with
  | nil => simp
  | cons φ l k =>
    have : lead (N.map f) φ = lead N (φ ∘ₗ f) := eq_of_forall_ge_iff (by simp [lead_le])
    rw [dim_eq_lead h (φ ∘ₗ f), ← k (fg_inf_ker h _), leads, this, map_inf_eq_map_inf_comap, ker_comp, commonKernel₂, comap_inf, inf_assoc]; ring

theorem norm_le_dim (h : N'.FG) (l : N ≤ N') {φ : (ι → R) →ₗ[Rᵐᵒᵖ] R} (k : ∀ v ∈ N, φ v = 0) {v} (m : v ∈ N') : ‖φ v‖ + dim N ≤ dim N' :=
  dim_eq_lead h φ ▸ add_le_add (le_lead φ m) (dim_mono (le_inf l k))

theorem dim_lt (h : N.FG) (k : N'.FG) (l : N < N') : dim N < dim N' := by
  obtain ⟨p, e⟩ := exists_proj h
  refine lt_of_not_ge fun g => l.not_ge fun v m => e.mem_iff_map_id.2 (funext fun i => ?_)
  have := (norm_le_dim k l.le (φ := proj i ∘ₗ (p - 1)) (fun v m => by simp [e.map_id v m]) m).trans g
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (add_le_iff_nonpos_left.1 this))

end GaussianFoundations.Laurent.Converse
