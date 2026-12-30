import Gln.Reciprocity.FontaineMazur.JetTransfer.Basic

open Finset Filter Topology MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {Λ : DepthSpace} {G : Ground Λ} {T : Type}

variable [Fintype T] [DecidableEq T] {δ : Λ} {a u ε σ : ℝ} {s : Finset T} {J : T → ℝ → G.Sub} {Γ : G.Sub} {A A' : T → G.Sub}

theorem generates_of_layers (hδ : 0 < δ) (hJ : IsJets a u J) (hσ : 0 < σ) (hε : 0 ≤ ε) {N : ℕ} (eq : N * σ = a)
    (le : ∀ γ ∈ s, A γ ≤ A' γ ∧ val (A' γ) ≤ 1 / 2 + ε)
    (thin : ∀ k < N, ∀ t ⊆ s, ∀ t' ⊆ s, Disjoint t t' →
      contact δ (s.inf fun γ => J γ (k * σ + if γ ∈ t then 0 else σ))
        (s.inf fun γ => J γ (k * σ + if γ ∈ t' then 0 else σ)) ≤ size δ * (u * (σ * ε)))
    (inside : ∀ k < N, ∀ γ ∈ s, relVal Γ (G.tensor.left (J γ (k * σ + σ)) ⊔
      G.tensor.left (J γ (k * σ)) ⊓ G.tensor.right (A' γ)) ≤ u * (k * σ / 2 + σ * ε))
    (onto : ∀ k < N, size δ * (u * (#s * (k * σ + σ) / 2 - σ * ε)) ≤
      lengthMod δ Γ (G.tensor.left (s.inf (J · (k * σ + σ))))) :
    Generates δ a u (2 * #s * (#s + 1) * a * ε) s J Γ A := by
  intro f c step
  have ha : 0 ≤ a := eq ▸ by positivity
  have hu := hJ.pos
  suffices ∀ k < N, f (s.inf (J · (k * σ + σ))) - f (s.inf (J · (k * σ))) ≤ u * σ * ∑ γ ∈ s, (c γ + 2 * (#s + 1) * ε) by
    have h := sum_le_sum fun k hk => this k (mem_range.1 hk)
    have e := sum_range_sub (fun k : ℕ => f (s.inf (J · (k * σ)))) N
    simp only [Nat.cast_succ, add_one_mul, Nat.cast_zero, zero_mul, hJ.eq_top ha _ le_rfl, Finset.inf_top] at e
    simp only [e, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
    subst eq
    linarith
  intro k hk
  specialize thin k hk
  specialize inside k hk
  specialize onto k hk
  have t0 : 0 ≤ k * σ := by positivity
  have ta : k * σ + σ ≤ a := by rw [← eq, ← add_one_mul]; gcongr; exact_mod_cast hk
  generalize k * σ = t at *
  let L (w : Finset T) := s.inf fun γ => J γ (t + if γ ∈ w then 0 else σ)
  have mono : Monotone L := fun w w' le => inf_mono_fun fun γ _ => hJ.antitone γ (by grind)
  have valL {w} (sub : w ⊆ s) : val (L w) = 1 - u * (#s * (t + σ) - #w * σ) := by
    rw [hJ.val_finset ha s _ fun γ => by grind,
      sum_congr rfl fun γ _ => show (t + if γ ∈ w then 0 else σ) = t + σ - if γ ∈ w then σ else 0 by grind]
    simp [sum_ite_mem, inter_eq_right.2 sub, mul_add]
  have low : s.inf (J · (t + σ)) = L ∅ := by simp [L]
  let M := s.inf fun γ => G.tensor.left (J γ (t + σ)) ⊔ G.tensor.left (J γ t) ⊓ G.tensor.right (A' γ)
  have fills : relVal (G.reduce hδ M) (G.reduce hδ Γ ⊔ G.reduce hδ (G.tensor.left (L ∅))) ≤ u * σ * ((2 * #s + 1) * ε) := by
    have below : G.tensor.left (L ∅) ≤ M := by rw [← low, map_finset_inf]; exact inf_mono_fun fun _ _ => le_sup_left
    have h1 : relVal M (G.tensor.left (L ∅)) ≤ ∑ _ ∈ s, u * σ * (1 / 2 + ε) := by
      rw [← low, map_finset_inf]
      refine (relVal_finset_inf_le_sum ..).trans (sum_le_sum fun γ hγ => (relVal_mono (inf_le hγ) le_rfl).trans ?_)
      rw [Function.comp_apply, sup_comm, relVal_sup_eq_of_le le_rfl, Tensor.relVal_inf_left,
        relVal_of_ge (hJ.antitone γ (by linarith)), hJ.val_eq γ t0 (by linarith), hJ.val_eq γ (by linarith) ta]
      linear_combination u * σ * (le γ hγ).2
    have h2 := (Bundle.relVal_reduce_le hδ Γ M).trans ((relVal_finset_inf_le_sum ..).trans (sum_le_sum inside))
    rw [low, ← le_div_iff₀' (size_pos hδ), ← Bundle.relVal_reduce hδ] at onto
    rw [relVal_of_ge below] at h1
    simp only [relVal_eq_val_sup_sub, Bundle.val_reduce, sum_const, nsmul_eq_mul] at h1 h2 onto
    rw [← val_sup_sub (Bundle.reduce_mono hδ below)]
    linarith
  rw [low, show s.inf (J · t) = L s from inf_congr rfl fun γ h => by simp [h]]
  refine induction_on' (motive := fun w => f (L ∅) - f (L w) ≤ u * σ * ∑ γ ∈ w, (c γ + 2 * (#s + 1) * ε)) s (by simp) ?_
  intro γ w hγ hw out ih
  have one := singleton_subset_iff.2 hγ
  have v := valL (insert_subset hγ hw)
  rw [card_insert_of_notMem out, Nat.cast_succ] at v
  have span : L {γ} ⊔ L w = L (insert γ w) := by
    refine eq_of_le_of_val_le (sup_le (mono (by simp)) (mono (by simp))) ?_
    have : L {γ} ⊓ L w ≤ L ∅ := Finset.le_inf fun β hβ => by
      by_cases e : β = γ
      · exact inf_le_right.trans ((inf_le hβ).trans (by simp [e, out]))
      · exact inf_le_left.trans ((inf_le hβ).trans (by simp [e]))
    have h1 := (val_mono this).trans_eq (valL (empty_subset s))
    have h2 := valL one
    simp only [card_empty, card_singleton, Nat.cast_zero, Nat.cast_one] at h1 h2
    linarith [val_sup_add_val_inf (L {γ}) (L w), valL hw]
  have part : G.tensor.left (L {γ}) ⊓ G.tensor.right (A γ) ≤ M := Finset.le_inf fun β hβ => by
    obtain rfl | e := eq_or_ne β γ
    · exact le_sup_of_le_right (inf_le_inf (G.tensor.left_mono ((inf_le hβ).trans (by simp))) (G.tensor.right_mono (le β hβ).1))
    · exact le_sup_of_le_left (inf_le_left.trans (G.tensor.left_mono ((inf_le hβ).trans (by simp [e]))))
  have small : miss δ Γ (A γ) (L (insert γ w)) (L w) ≤ u * (σ * ε) + u * σ * ((2 * #s + 1) * ε) := by
    rw [miss_eq hδ, ← span]
    refine (relVal_triangle _ (G.tensor.redLeft hδ (G.reduce hδ (L {γ}) ⊔ G.reduce hδ (L w)) ⊓
      G.reduce hδ (G.tensor.right (A γ))) _).trans (add_le_add ?_ ?_)
    · rw [relVal_inf_eq_of_le inf_le_right]
      refine (relVal_mono inf_le_left le_rfl).trans ?_
      rw [Tensor.reduce_left, IsDimensionScalingReading.relVal_map, G.dim_eq, one_mul,
        relVal_of_ge (sup_le (Bundle.reduce_mono hδ le_sup_left) (Bundle.reduce_mono hδ le_sup_right)),
        Bundle.val_reduce_sup_reduce, Bundle.val_reduce, sub_sub_cancel, div_le_iff₀' (size_pos hδ)]
      exact thin _ one _ hw (by simpa)
    have d : Distributes (G.reduce hδ (G.tensor.right (A γ))) (G.tensor.redLeft hδ _) (G.tensor.redLeft hδ _) :=
      G.tensor.swap.distributes_reduce hδ (G.reduce hδ (L {γ})) (G.reduce hδ (L w)) (A γ)
    rw [SupHomClass.map_sup, inf_comm, d.inf_sup, ← Tensor.reduce_left, ← Tensor.reduce_left,
      relVal_sup_eq_of_le (inf_le_right.trans le_sup_right), inf_comm, ← reduce_left_inf]
    exact (relVal_mono (Bundle.reduce_mono hδ part)
      (sup_le_sup_left (Bundle.reduce_mono hδ (G.tensor.left_mono (mono (empty_subset w)))) _)).trans fills
  have := step γ hγ _ _ (mono (subset_insert γ w))
  rw [v, valL hw] at this
  rw [sum_insert out]
  linarith

omit [Fintype T] [DecidableEq T] in
theorem Generates.cod_le (h : Generates δ a u ε s J Γ A) (hδ : 0 < δ) (Y : G.Sub) :
    cod δ Γ (G.tensor.left (s.inf (J · a)) ⊔ G.tensor.right Y) ≤ u * (a * ∑ γ ∈ s, cod δ (A γ) Y + ε) := by
  refine (h (fun X => cod δ Γ (G.tensor.left X ⊔ G.tensor.right Y)) (fun γ => cod δ (A γ) Y) fun γ _ X X' le => ?_).trans
    (by simp [cod_eq hδ Γ])
  have le' := Bundle.reduce_mono hδ (G.tensor.left_mono le)
  have h1 := G.tensor.relVal_reduce_inf_redRight hδ ⊤ (G.reduce hδ (A γ) ⊔ G.reduce hδ Y) le
  rw [TopHomClass.map_top, inf_top_eq, relVal_of_ge le_top, val_red_top] at h1
  have h2 := relVal_le_split le' (le_sup_right (a := G.reduce hδ Γ ⊔ G.reduce hδ (G.tensor.right Y)))
    (G.tensor.redRight hδ (G.reduce hδ (A γ) ⊔ G.reduce hδ Y))
  rw [h1, ← val_sup_sub le', SupHomClass.map_sup, (G.tensor.distributes_reduce hδ _ _ X).inf_sup, ← Tensor.reduce_right,
    ← Tensor.reduce_right, relVal_sup_eq_of_le (inf_le_right.trans (le_sup_of_le_left le_sup_right))] at h2
  simp only [sup_right_comm _ (G.reduce hδ (G.tensor.right Y))] at h2
  grw [relVal_mono le_rfl le_sup_left] at h2
  simp only [cod_eq hδ, miss_eq hδ, reduce_left_sup, ← sup_assoc]
  linarith

end FontaineMazurTheory.Transfer
