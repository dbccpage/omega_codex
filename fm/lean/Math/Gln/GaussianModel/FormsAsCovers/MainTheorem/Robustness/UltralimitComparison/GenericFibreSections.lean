import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.UniversalSystems

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Model.Over
open Submodule (span subset_span mem_sup mem_sup_left mem_sup_right)
open scoped Pointwise
variable {P ι : Type} [Divisors P] {d : ℕ} (X : Model P d)

structure Widths (far := false) where
  W : ℕ → P → ℝ
  low (j) : cond far 0 X.first ≤ W j
  mono : Monotone W
  convex (j) : IsConvex (W j)

namespace Widths
variable {X} {distant : Bool} (Z : Widths X distant) {ε δ η : ℝ} {D D' : ℕ → P → ℝ} {N N' : Set X.self.Fn} {U V U' V' : P → ℝ}
local notation "𝔽" => X.self.Fn

def Gen (ε : ℝ) (D : ℕ → P → ℝ) (N : Set 𝔽) : Prop := N.Finite ∧ ∀ᶠ j in atTop, X.self.IsCleared ε (ε • Z.W j) (D j + ε • Z.W j) N

theorem le (Z : Widths X) (j) : X.first ≤ Z.W j := Z.low j

theorem nonneg (j) : 0 ≤ Z.W j := le_trans (by cases distant; exacts [X.first_nonneg, le_rfl]) (Z.low j)

theorem of_cleared (Z : Widths X) (f : N.Finite) (h : X.self.IsCleared ε (ε • X.first) (0 + ε • X.first) N) : Z.Gen ε 0 N :=
  have p : 0 ≤ ε := let ⟨_, _, _, _, l, _⟩ := h; (norm_nonneg _).trans l
  ⟨f, .of_forall fun j => have l := smul_le_smul_of_nonneg_left (Z.le j) p; h.weaken le_rfl l (add_le_add le_rfl l)⟩

theorem gen_of_eventually_mem_sections (f : N.Finite) (h : ∀ a ∈ N, ∀ᶠ j in atTop, a ∈ X.self.secs (D j)) : Z.Gen 0 D N := ⟨f, (f.eventually_all.2 h).mono fun j h =>
  ⟨1, by simpa using emb_const_mem_sections (Y := X.self) 1, 0, by simp, by simp, fun a m => by simpa using! move_mem_sections_of_mem _ (h a m)⟩⟩

namespace Gen
variable {Z}

theorem nonneg (h : Z.Gen ε D N) : 0 ≤ ε := let ⟨_, _, _, _, _, l, _⟩ := h.2.exists; (norm_nonneg _).trans l

theorem mono (h : Z.Gen ε D N) (l : ε ≤ δ) (k : D ≤ D' := by exact le_rfl) : Z.Gen δ D' N :=
  h.imp_right (·.mono fun j h => have s := smul_le_smul_of_nonneg_right l (Z.nonneg j); h.weaken l s (add_le_add (k j) s))

theorem absorb (h : Z.Gen ε D N) (p : 0 ≤ δ) (k : ∀ j, D j ≤ D' j + δ • Z.W j) : Z.Gen (δ + ε) D' N := h.imp_right (·.mono fun j h =>
  h.weaken (by linarith) (smul_le_smul_of_nonneg_right (by linarith) (Z.nonneg j)) (by grw [k j, add_smul, add_assoc]))

theorem of_span (h : Z.Gen ε D N) (f : N'.Finite) (l : N' ⊆ span X.self.Cᵐᵒᵖ N) : Z.Gen ε D N' := ⟨f, h.2.mono fun _ => .of_span l⟩
theorem subset (h : Z.Gen ε D N) (l : N' ⊆ N) : Z.Gen ε D N' := h.of_span (h.1.subset l) (l.trans subset_span)
theorem copy (h : Z.Gen ε D N) (g : 𝔖) : Z.Gen ε D ((g • ·) '' N) := ⟨h.1.image _, h.2.mono fun _ => .image_smul g⟩
theorem congr (h : Z.Gen ε D N) (f : N'.Finite) {y : 𝔽} (l : ‖y‖ ≤ δ) (e : ∀ a ∈ N', ∃ b ∈ N, y ∣ a - b) : Z.Gen (ε + δ) D N' :=
  ⟨f, h.2.mono fun j h => have s := smul_le_smul_of_nonneg_right (le_add_of_nonneg_right (a := ε) ((norm_nonneg _).trans l)) (Z.nonneg j)
    (h.congr l e).weaken le_rfl s (add_le_add le_rfl s)⟩
theorem union (h : Z.Gen ε D N) (k : Z.Gen δ D N') : Z.Gen (ε + δ) D (N ∪ N') := ⟨h.1.union k.1, (h.2.and k.2).mono fun _ h => add_smul ε δ (Z.W _) ▸ h.1.sup h.2⟩

protected theorem tens (h : Z.Gen ε D N) (k : Z.Gen δ D' N') : Z.Gen (ε + δ) (D + D') (tens N N') :=
  ⟨(h.1.image _).mul (k.1.image _), (h.2.and k.2).mono fun j h => by rw [add_smul, Pi.add_apply, add_add_add_comm]; exact h.1.prod h.2⟩

theorem range [Fintype ι] {c : ι → 𝔽} (h : ∀ i, Z.Gen ε D {c i}) : Z.Gen (Fintype.card ι * ε) D (.range c) := by
  rw [← image_univ, ← Finset.coe_univ, ← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simpa using Z.gen_of_eventually_mem_sections finite_empty nofun
  | cons i s _ k => simpa [add_mul, image_insert_eq] using k.union (h i)

theorem mul_right [Fintype ι] {a c : ι → 𝔽} (h : Z.Gen ε D (.range a)) (k : Z.Gen δ 0 (.range c)) : Z.Gen (ε + (Fintype.card ι + 1) * δ) D (.range (a * c)) := by
  have p := k.nonneg
  have le : ε + δ ≤ ε + (Fintype.card ι + 1) * δ := by linarith [show 0 ≤ Fintype.card ι * δ by positivity]
  refine ⟨finite_range _, (h.2.and k.2).mono fun j ⟨h, k⟩ => ?_⟩
  have s := (add_smul ..).ge.trans (smul_le_smul_of_nonneg_right le (Z.nonneg j))
  obtain ⟨σ, m, y, big, small, h⟩ := h.exists_moved TestsBoundedBy.even
  obtain ⟨τ, m', z, big', small', k⟩ := k.exists_moved TestsBoundedBy.odd
  simp only [forall_mem_range, Submodule.mem_sup] at h k
  choose β mβ r mr h using h
  choose γ mγ t mt k using k
  obtain ⟨w, dw, nw⟩ := exists_dvd_all .univ fun i => β i * z
  obtain ⟨x, a₁, a₂, nx⟩ := exists_ideal_sup X.self.C y w
  refine IsCleared.weaken le_rfl s (add_le_add le_rfl s) ⟨ev σ * od τ, mul_mem_sections_add (move_mem_sections_of_mem _ m) (move_mem_sections_of_mem _ m'), x, ?_, ?_,
    forall_mem_range.2 fun i => mem_sup.2 ⟨β i * γ i, by simpa [add_assoc] using mul_mem_sections_add (mβ i) (mγ i), r i * (γ i + t i) + β i * t i,
      add_mem (a₁ (Dvd.dvd.mul_right (mr i) _)) (a₂ ((dw i (Finset.mem_univ _)).trans (mul_dvd_mul_left _ (mt i)))), ?_⟩⟩
  · rw [(evenEmbedding_apart_oddEmbedding ..).rank_mul, norm_hom, norm_hom]; nlinarith [Laurent.rank_le_one σ, Laurent.rank_le_one τ]
  · grw [nx, nw, small, Finset.sum_le_sum fun i _ => (rank_mul_le_right (β i) z).trans small']; simp; linarith
  · refine (show _ = (β i + r i) * (γ i + t i) by noncomm_ring).trans ?_
    rw [h, k, (evenEmbedding_apart_oddEmbedding ..).commute.symm.mul_mul_mul_comm, ← map_mul, ← map_mul]; rfl

theorem quotient {σ : 𝔽} (f : N.Finite) (h : Z.Gen ε D (tens N {σ})) (k : Z.Gen δ 0 {σ}) (unit : IsUnit σ) : Z.Gen (ε + 2 * δ) D N := by
  have p := k.nonneg
  refine ⟨f, (h.2.and k.2).mono fun j ⟨⟨ρ, m, y, big, small, h⟩, k⟩ => ?_⟩
  have s := (add_smul ..).ge.trans (smul_le_smul_of_nonneg_right (show ε + δ ≤ ε + 2 * δ by linarith) (Z.nonneg j))
  obtain ⟨T, -, count, lies⟩ := (OpField.lies σ).exists_countable
  obtain ⟨τ, m', off, z, big', small', k⟩ := k.fresh (countable_singleton _) count
  obtain ⟨β, mβ, _, ⟨r, rfl⟩, e⟩ := Submodule.mem_sup.1 (k σ rfl)
  have apart := off.apart lies disjoint_compl_left
  have nβ : 1 - 2 * δ ≤ ‖β‖ := by have := norm_add_le β (z * r); rw [e, apart.rank_mul, isUnit_iff_rank.1 unit] at this; linarith [rank_mul_le_left z r]
  obtain ⟨g, assoc⟩ := exists_assoc
  obtain ⟨x, a₁, a₂, nx⟩ := exists_ideal_sup X.self.C (g • y) (od (ev z))
  refine IsCleared.weaken le_rfl s (add_le_add le_rfl s) ⟨od ρ * ev β, mul_mem_sections_add (move_mem_sections_of_mem _ m) (move_mem_sections_of_mem _ (by simpa using mβ)), x, ?_, ?_, fun a i => ?_⟩
  · rw [(evenEmbedding_apart_oddEmbedding ..).symm.rank_mul, norm_hom, norm_hom]; nlinarith [Laurent.rank_le_one ρ, Laurent.rank_le_one β]
  · simp only [norm_hom, rank_smul] at nx; linarith
  obtain ⟨b, mb, t, mt, eq⟩ := Submodule.mem_sup.1 (IsCleared.copy_mem g (h _ ⟨_, ⟨a, i, rfl⟩, _, ⟨σ, rfl, rfl⟩, rfl⟩))
  rw [smul_mul', map_mul, smul_mul', (assoc a).1, (assoc σ).2.1, (assoc ρ).2.2] at eq
  have comm (s) : Commute (od (od ρ)) (od (ev s)) := (evenEmbedding_apart_oddEmbedding ..).commute.symm.map od
  refine Submodule.mem_sup.2 ⟨b * od (ev τ), add_assoc (D j) _ _ ▸ mul_mem_sections_add mb (move_mem_sections_of_mem _ (move_mem_sections_of_mem _ m')), t * od (ev τ) - od (ev z) * (ev a * od (od ρ) * od (ev r)),
    sub_mem (a₁ (Dvd.dvd.mul_right mt _)) (a₂ (dvd_mul_right ..)), ?_⟩
  rw [← add_sub_assoc, ← add_mul, eq, ← (((evenEmbedding_apart_oddEmbedding a _).commute).mul_left (comm z)).left_comm, eq_sub_of_add_eq e, apart.commute.eq, mul_assoc (ev a), ← (comm σ).eq]
  simp only [map_mul, map_sub]; noncomm_ring

theorem span {K F : Type} [OpField K] [OpField F] [Consts K F] (φ : F →ₒ 𝔽) (base : ∀ c : K, ∀ η > 0, Z.Gen η 0 {φ (emb K F c)}) {A B : Set F} {y : F}
    (h : Z.Gen ε D (φ '' A)) (f : B.Finite) (l : ∀ b ∈ B, b ∈ Submodule.span Kᵐᵒᵖ A ⊔ ideal K y) (lt : ε + ‖y‖ < δ) : Z.Gen δ D (φ '' B) := by
  have := f.fintype; have := (h.1.of_finite_image φ.injective.injOn).fintype
  simp only [Submodule.mem_sup, Subtype.forall'] at l
  choose s m r dvd sum using l
  choose c e using fun b => (Submodule.mem_span_range_iff_exists_fun Kᵐᵒᵖ).1 ((Subtype.range_coe (s := A)).symm ▸ m b)
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) ((Fintype.card (B × A) + 1) * Fintype.card (B × A))
  refine ((((h.subset (range_subset_iff.2 fun p : B × A => mem_image_of_mem φ p.2.2)).mul_right (.range fun i : B × A => base (c i.1 i.2).unop η p)).of_span
    (finite_range (φ <| s ·)) (range_subset_iff.2 fun b => ?_)).congr (f.image _) (φ.rank_map y).le
      (forall_mem_image.2 fun b i => ⟨_, ⟨⟨b, i⟩, rfl⟩, by rw [← map_sub, ← eq_sub_of_add_eq' (sum ⟨b, i⟩)]; exact map_dvd φ (dvd _)⟩)).mono (by linarith)
  rw [← e, map_sum]; exact sum_mem fun a _ => subset_span ⟨(b, a), (map_mul ..).symm⟩
end Gen
end Widths
end FormsAsCovers.Summit.Robustness.Bridge
