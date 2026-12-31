import Gln.GaussianModel.RationalPoints.Height.DoublingFormula
import Gln.GaussianModel.RationalPoints.Scalars.Matrix
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Sums

noncomputable section
namespace GaussianFoundations.Points.Height
open Submodule
variable {k : Type} [Field k] {ι κ : Type} {U U' : Submodule k (M k → k)} {σ : ι → M k → k}

def ray (σ : ι → M k → k) (p : M k) : Submodule k (ι → k) := k ∙ (σ · p)

theorem mem_ray {p v} : v ∈ ray σ p ↔ ∃ c : k, (fun i => c * σ i p) = v := mem_span_singleton

structure Free (U : Submodule k (M k → k)) : Prop where
  le : ∃ j, U ≤ sections k j
  ne (p) : ∃ f ∈ U, f p ≠ 0

theorem Free.fg (h : Free U) : U.FG := by
  obtain ⟨j, l⟩ := h.le
  have b (j) : (binary k j).FG := (fg_span (Set.toFinite _)).pow j
  have c : ∀ j, (sections k j).FG | 0 | 1 => b _ | _ + 2 => (b _).sup ((fg_span_singleton _).mul (b _))
  exact (c j).of_le l

theorem Free.exists_ne (h : Free (span k (Set.range σ))) (p) : ∃ i, σ i p ≠ 0 := by
  obtain ⟨f, m, n⟩ := h.ne p
  by_contra! z
  exact n (span_le (p := LinearMap.ker (LinearMap.proj p)).2 (Set.range_subset_iff.2 z) m)

theorem s_pow_mem (j : ℕ) : s ^ j ∈ binary k j := pow_mem_pow _ (subset_span (by simp)) j
theorem t_pow_mem (j : ℕ) : t ^ j ∈ binary k j := pow_mem_pow _ (subset_span (by simp)) j

theorem free_of_pair {S T : M k → k} {j} (l : U ≤ sections k j) (hS : S ∈ U) (hT : T ∈ U) (h : ∀ p, S p ≠ 0 ∨ T p ≠ 0) : Free U :=
  ⟨⟨j, l⟩, fun p => (h p).elim (⟨S, hS, ·⟩) (⟨T, hT, ·⟩)⟩

theorem free_of_le {j} (l : binary k j ≤ U) (l' : U ≤ sections k j) : Free U :=
  free_of_pair l' (l (s_pow_mem j)) (l (t_pow_mem j)) fun p => (s_or_t p).imp (pow_ne_zero j) (pow_ne_zero j)

theorem free_binary (j) : Free (binary k j) := free_of_le le_rfl (binary_le j)
theorem free_sections (j) : Free (sections k j) := free_of_le (binary_le j) le_rfl

theorem pencil_eq₂ (p : M k) : pen p = ![s p, t p] := by cases p <;> rfl

theorem isForm_iff {j} {f : M k → k} : IsForm (X := M k) (.single () j) f ↔ f ∈ sections k j := by
  constructor
  · suffices ∀ d, IsForm (X := M k) d f → f ∈ sections k (d ()) by simpa using this (.single () j)
    intro d h
    induction h with
    | const c => convert smul_mem _ c (binary_le _ (one_mem (k := k))); simp
    | zero => exact zero_mem _
    | pen j a => cases j; simp only [pencil_eq₂, Finsupp.single_eq_same]; fin_cases a; exacts [s_mem, t_mem]
    | y j => cases j; simpa using coord_mem (k := k) 3
    | add _ _ h h' => exact add_mem h h'
    | mul _ _ h h' => exact sections_mul h h' rfl
  have b {j} {f : M k → k} (h : f ∈ binary k j) : IsForm (X := M k) (.single () j) f := by
    induction h using Submodule.pow_induction_on_right' with
    | algebraMap r => rw [Finsupp.single_zero]; exact .const r
    | add _ _ _ _ _ h h' => exact h.add h'
    | mul_mem i f _ h g m =>
      obtain ⟨a, b, rfl⟩ := mem_span_pair.1 m
      convert h.mul (((IsForm.const a).mul (.pen () 0)).add ((IsForm.const b).mul (.pen () 1))) <;> simp [pencil_eq₂]
  intro h
  obtain h | ⟨j, rfl, u, hu, v, hv, rfl⟩ := mem_sections h
  · exact b h
  · refine (b hu).add ?_; convert (b hv).mul (.y ()) <;> simp [coord_eq, mul_comm]

variable [Ground k] [Finite ι] [Finite κ] {E K : M k → Submodule k (ι → k)} {F : M k → Submodule k (κ → k)}

theorem Free.subbundle (h : Free (span k (Set.range σ))) : Subbundle (ray σ) :=
  let ⟨_, l⟩ := h.le
  .span ⟨_, fun i => isForm_iff.2 (l (subset_span ⟨i, rfl⟩))⟩ fun p => Function.ne_iff.2 (h.exists_ne p)

theorem Free.isBundle (h : Free (span k (Set.range σ))) : IsBundle (ray σ) := isBundle_iff.2 h.subbundle

theorem isBundle_kernel (f : Matrix κ ι k) (h : IsBundle E) (h' : IsBundle F) (e : ∀ p, act f '' (E p : Set (ι → k)) = F p)
    (e' : ∀ p v, v ∈ K p ↔ v ∈ E p ∧ act f v = 0) : IsBundle K :=
  isBundle_iff.2 (((isBundle_iff.1 h).ker (isBundle_iff.1 h') f fun p => SetLike.coe_injective (e p)).congr fun p => by ext; simp [e'])

variable {L : Lin} [World L] [Module k L.M] [Scalars k L] {P : Point k L}

theorem bundle_pull_of_line (h : Bdl (P line)) (E : M k → Submodule k (ι → k)) : Bdl (P E) := Point.mem h E

theorem pull_bot (P : Point k L) : P (fun _ => (⊥ : Submodule k (ι → k))) = ⊥ := P.toL.bot

end GaussianFoundations.Points.Height
