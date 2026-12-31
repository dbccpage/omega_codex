import Gln.GaussianModel.MaassForms.RemoteFields.Field.Basic

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {I ι κ : Type} [Finite ι] [Finite κ] {𝒱 : Ultrafilter I} {x : I → PrimePlace L}
  {B C : ℕ → L.Sub ι}

namespace IsLow

theorem of_le {u : ℕ → ℝ} (b : ∀ n, Bdl (B n)) (l : ∀ n, ht (B n) ≤ u n) (t : Tendsto (fun i => u (win (x i))) 𝒱 (𝓝 0)) : IsLow 𝒱 x B :=
  ⟨b, squeeze_zero (fun _ => ht_nonneg (b _)) (fun _ => l _) t⟩

theorem of_neutral (n : ∀ n, Neutral (B n)) : IsLow 𝒱 x B := of_le (fun k => (n k).1) (fun k => (n k).2.le) tendsto_const_nhds

variable (b : IsLow 𝒱 x B)
include b

protected theorem inf (c : IsLow 𝒱 x C) : IsLow 𝒱 x fun n => B n ⊓ C n :=
  of_le (fun n => Bdl.inf (b.bdl n) (c.bdl n)) (fun n => ht_inf_le (b.bdl n) (c.bdl n)) (by simpa using b.tendsto.add c.tendsto)

protected theorem map (f : Mat ι κ) : IsLow 𝒱 x fun n => (B n).map f := of_le (fun n => Bdl.map (b.bdl n)) (fun n => ht_map_le f (b.bdl n)) b.tendsto

protected theorem comap (f : Mat κ ι) : IsLow 𝒱 x fun n => (B n).comap f :=
  of_le (fun n => Bdl.comap (b.bdl n)) (fun n => ht_comap_le f (b.bdl n)) b.tendsto

protected theorem perm (g) : IsLow 𝒱 x fun n => perm g (B n) := of_le (fun n => (subbundle_perm_iff g).2 (b.bdl n)) (fun n => (ht_perm g (b.bdl n)).le) b.tendsto

theorem mem : low 𝒱 x (ulim 𝒱 fun i => B (win (x i))) := SubField.sInf_apply.2 fun _ h => h _ _ b

end IsLow

theorem constants_le_low : (constants L).image (udiag 𝒱 L) ≤ low 𝒱 x := by
  rintro ι _ _ ⟨X, n, rfl⟩
  simpa using (IsLow.of_neutral (𝒱 := 𝒱) (x := x) fun _ => n).mem

theorem isClosed_range_ultralimit_window : IsClosed (Set.range fun B : ℕ → L.Sub ι => ulim 𝒱 fun i => B (win (x i))) := by
  let 𝒰 := 𝒱.map fun i => win (x i)
  have d (B C : ℕ → L.Sub ι) : dist (ulim 𝒱 fun i => B (win (x i))) (ulim 𝒱 fun i => C (win (x i))) = dist (ulim 𝒰 B) (ulim 𝒰 C) :=
    tendsto_nhds_unique (tendsto_dist_ultralimit 𝒱 _ _) ((tendsto_dist_ultralimit 𝒰 B C).comp tendsto_map)
  choose F _ e using exists_ultralimit_eq (𝒰 := 𝒰) (K := fun _ => L) (ι := ι)
  have i : Isometry fun Y => ulim 𝒱 fun i => F Y (win (x i)) := .of_dist_eq fun Y Z => by rw [d, e, e]
  convert i.isClosedEmbedding.isClosed_range using 1
  exact subset_antisymm (Set.range_subset_iff.2 fun B => ⟨ulim 𝒰 B, dist_eq_zero.1 (by rw [d, e, dist_self])⟩) (Set.range_subset_iff.2 fun Y => ⟨F Y, rfl⟩)

variable (w : Tendsto (fun i => win (x i)) 𝒱 atTop)
include w

theorem isClosed_isLow : IsClosed {Y | ∃ B : ℕ → L.Sub ι, IsLow 𝒱 x B ∧ (ulim 𝒱 fun i => B (win (x i))) = Y} := by
  refine isClosed_of_closure_subset fun Y m => ?_
  obtain ⟨X, rfl⟩ := closure_minimal (fun _ h => h.imp fun _ h => h.2) (isClosed_range_ultralimit_window (x := x)) m
  have ex (n : ℕ) : ∃ B, Bdl B ∧ ∀ C, Bdl C → dist (X n) B + ht B ≤ dist (X n) C + ht C + 1 / (n + 1) := by
    let f (B : {B : L.Sub ι // Bdl B}) := dist (X n) B + ht B.1
    obtain ⟨B, l⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf f) (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨B, B.2, fun C c => l.le.trans (add_le_add
      (ciInf_le (f := f) ⟨0, Set.forall_mem_range.2 fun B => add_nonneg dist_nonneg (ht_nonneg B.2)⟩ ⟨C, c⟩) le_rfl)⟩
  choose B b l using ex
  have t : Tendsto (fun i => dist (X (win (x i))) (B (win (x i))) + ht (B (win (x i)))) 𝒱 (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a n => .of_forall fun i => n.trans_le (add_nonneg dist_nonneg (ht_nonneg (b _))), fun ε p => ?_⟩
    obtain ⟨_, ⟨C, c, rfl⟩, d⟩ := Metric.mem_closure_iff.1 m ε p
    exact ((((tendsto_dist_ultralimit 𝒱 (fun i => X (win (x i))) fun i => C (win (x i))).add c.tendsto).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp w)).eventually_lt_const (by simpa using d)).mono fun i => (l _ _ (c.bdl _)).trans_lt
  exact ⟨B, .of_le (u := fun n => dist (X n) (B n) + ht (B n)) b (by simp) t,
    (ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => le_add_of_nonneg_right (ht_nonneg (b _))) t)).symm⟩

theorem low_iff {Y : (FieldUltrapower 𝒱 L).Sub ι} : low 𝒱 x Y ↔ ∃ B, IsLow 𝒱 x B ∧ (ulim 𝒱 fun i => B (win (x i))) = Y := by
  refine ⟨fun h => SubField.sInf_apply.1 h ⟨⟨fun Y => ∃ B, IsLow 𝒱 x B ∧ (ulim 𝒱 fun i => B (win (x i))) = Y, ?_, ?_, ?_, ?_⟩,
    fun _ _ => isClosed_isLow w, ?_⟩ fun _ _ B b => ⟨B, b, rfl⟩, fun ⟨_, b, e⟩ => e ▸ b.mem⟩
  · exact ⟨fun _ => ⊤, .of_neutral fun _ => Class.top _, ultralimit_top₂⟩
  · rintro _ _ _ _ ⟨B, b, rfl⟩ ⟨C, c, rfl⟩; exact ⟨_, b.inf c, ultralimit_inf _ _⟩
  · rintro _ _ _ _ f _ ⟨B, b, rfl⟩; exact ⟨_, b.map f, ultralimit_map₂ _ f⟩
  · rintro _ _ _ _ f _ ⟨B, b, rfl⟩; exact ⟨_, b.comap f, ultralimit_comap _ f⟩
  · rintro _ _ g _ ⟨B, b, rfl⟩; exact ⟨_, b.perm g, ultralimit_perm _ g⟩

theorem exists_small_of_low {Y : (FieldUltrapower 𝒱 L).Sub ι} (m : low 𝒱 x Y) :
    ∃ X : I → L.Sub ι, HasLim X ∧ (∀ i, Bdl (X i)) ∧ Tendsto (fun i => ht (X i)) 𝒱 (𝓝 0) ∧ ulim 𝒱 X = Y :=
  have ⟨B, b, e⟩ := (low_iff w).1 m
  ⟨_, hasLim_window x B, fun _ => b.bdl _, b.tendsto, e⟩

end Maass.Remote
