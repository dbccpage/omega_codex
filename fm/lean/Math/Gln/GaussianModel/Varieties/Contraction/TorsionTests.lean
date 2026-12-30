import Gln.GaussianModel.Varieties.Contraction.Sections

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function Finset Local Local.Value
open Jets (rlen)

section
variable {Λ M M' : Type} [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] (A : Submodule Λ M) (f : M →ₗ[Λ] M') (B : Submodule Λ M')

def far : ℝ := exc (A.map f) B + exc B (A.map f)

theorem far_nonneg : 0 ≤ far A f B := add_nonneg (lengthExcess_nonneg ..) (lengthExcess_nonneg ..)

variable [FinLen Λ A] [FinLen Λ B]

theorem lengthExcess_map_left : exc (A.map f) B = rlen Λ A - rlen Λ ↥(A ⊓ B.comap f) := by rw [← lengthExcess_comap, exc_eq_rlen_sub_rlen_inf]

theorem excess_map_right : exc B (A.map f) = rlen Λ B + rlen Λ ↥(A ⊓ f.ker) - rlen Λ ↥(A ⊓ B.comap f) := by
  rw [exc_eq_rlen_sub_rlen_inf, rlen_eq_rlen_inf_ker_add_rlen_map (A ⊓ B.comap f) f, inf_assoc, inf_eq_right.2 f.ker_le_comap, ← Submodule.map_inf_eq_map_inf_comap, inf_comm B]; ring

theorem far_eq : far A f B = rlen Λ A + rlen Λ B + rlen Λ ↥(A ⊓ f.ker) - 2 * rlen Λ ↥(A ⊓ B.comap f) := by rw [far, lengthExcess_map_left, excess_map_right]; ring

variable {A f B} in
theorem far_ker {A₂ : Submodule Λ M} {B₂ : Submodule Λ M'} [FinLen Λ A₂] [FinLen Λ B₂] {u v : End Λ M} {u' v' : End Λ M'} (hu : f ∘ₗ u = u' ∘ₗ f) (hv : f ∘ₗ v = v' ∘ₗ f)
    (le : A₂.map u ≤ A ⊓ v.ker) : far (A ⊓ v.ker) f (B ⊓ v'.ker) ≤ far A f B + (exc (B ⊓ v'.ker) (B₂.map u') + far A₂ f B₂) := by
  refine add_le_add (le_add_of_le_of_nonneg ((lengthExcess_mono ?_ le_rfl).trans (exc_inf_inf_le₂ _ _ _)) (lengthExcess_nonneg ..)) ((lengthExcess_triangle _ (B₂.map u') _).trans
    (add_le_add le_rfl (le_add_of_nonneg_of_le (lengthExcess_nonneg ..) ((lengthExcess_mono le_rfl ?_).trans (exc_map_le₂ _ _ u')))))
  · rintro _ ⟨m, ⟨a, b : _ = _⟩, rfl⟩; exact ⟨⟨m, a, rfl⟩, (LinearMap.congr_fun hv m).symm.trans (by simp [b])⟩
  · rw [← Submodule.map_comp, ← hu, Submodule.map_comp]; exact Submodule.map_mono le

end

namespace Layout
variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] [BigLength Λ] {S : Blocks}
  (L : Layout S G) (X : Variety A) [e : Embedded X S] {𝓑 : Bounds A fun _ : G.I => X.A}

def axes (M : G.Mod Λ 𝓑) (j : Fin (S.width + 1)) : End Λ M := M.smul fun i => (e.axes (L.u i)).val j

abbrev degreeDefect (M : G.Mod Λ 𝓑) (N : ℤ → Submodule Λ M) (a : ℤ) : ℝ := koszulHomologyLength₄ N (L.axes X M) (fun _ => 1) a

theorem adm_whole (n : ℤ) : (e.bounds L.u).Adm fun i => X.deg (n • e.unit (L.u i)) := L.between_add X 0 n ▸ L.adm_between X ..

theorem axis_mem (j i) : (e.axes (L.u i)).val j ∈ X.deg ((1 : ℤ) • e.unit (L.u i)) := by rw [one_smul]; exact (e.axes _).mem j

variable {L X} in
theorem axes_of_maps {M : G.Mod Λ 𝓑} {N : ℤ → Submodule Λ M} (a : 𝓑.Adm fun i => X.deg ((1 : ℤ) • e.unit (L.u i)))
    (h : ∀ a, M.Maps (fun i => X.deg ((1 : ℤ) • e.unit (L.u i))) (N a) (N (a + 1))) : Axes N (L.axes X M) fun _ => 1 :=
  ⟨fun j _ _ _ m q => q ▸ (h _).smul (L.axis_mem X j) m, fun i j => M.smul_act a a (L.axis_mem X i) (.diagonal (L.axis_mem X j)) fun _ _ _ => .all ..⟩

variable {L X} in
theorem Graded.axes {z M} {N : ℚ → Submodule Λ _} (h : L.Graded X z M N) : Axes (fun a : ℤ => N a) (L.axes X M) fun _ => 1 :=
  axes_of_maps (L.adm_whole X 1) fun a => by simpa only [between_add, Int.cast_add] using h.maps a (a + (1 : ℤ))

variable {L X} in
theorem Graded.degreeDefect_nonneg {z M} {N : ℚ → Submodule Λ _} (h : L.Graded X z M N) (a) : 0 ≤ L.degreeDefect X M (N ·) a := have := h.fin; h.axes.nonneg

abbrev Func := ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (M : G.Mod Λ (e.bounds L.u)), (ℚ → Submodule Λ M) → ℝ

structure IsTest (μ : L.Func X) (z : G.O) (w : ℕ) (C ε : ℝ) : Prop where
  bounded {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {N} : L.Graded X z M N → |μ M N| ≤ C * ∑ a ∈ range (w + S.width + 2), rlen Λ (N a)
  chain {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {M' : ℕ → G.Mod Λ _} {N : ℕ → _} {D : ∀ j, _} (f : ∀ j, M →ₗ[Λ] M' j) (m : ℕ) :
    (∀ j, L.Graded X z M (N j) ∧ L.Graded X z (M' j) (D j) ∧ M.Hom (M' j) (f j)) → N 0 = ⊥ →
    (∀ j < m, ∀ c, N j c = N (j + 1) c ⊓ (f j).ker ∧ N (j + 1) c ≤ (D j c).comap (f j)) → |μ M (N m) - ∑ j ∈ range m, μ (M' j) (D j)| ≤
      C * ∑ a ∈ range (w + 1), ∑ j ∈ range m, L.degreeDefect X (M' j) (D j ·) a +
        ∑ a ∈ range (w + S.width + 2), ((C + ε) * ∑ j ∈ range m, rlen Λ (D j a) - C * rlen Λ (N m a))

structure Adds (μ : L.Func X) (z : G.O) (s : Finset ℕ) (C ε : ℝ) : Prop where
  bounded {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {N} : L.Graded X z M N → |μ M N| ≤ C * ∑ a ∈ s, rlen Λ (N a)
  adds {Λ : Type} [Ring Λ] [BigLength Λ] {M M' : G.Mod Λ _} {N N' f} : L.Graded X z M N → L.Graded X z M' N' → M.Hom M' f →
    |μ M N - μ M (N · ⊓ f.ker) - μ M' N'| ≤ ∑ a ∈ s,
      (C * (L.degreeDefect X M (N ·) a + L.degreeDefect X M (N · ⊓ f.ker) a + L.degreeDefect X M' (N' ·) a + far (N a) f (N' a)) + ε * (2 * rlen Λ (N a) + rlen Λ (N' a)))

variable {L X} {μ : L.Func X} {z : G.O} {w k : ℕ} {C ε : ℝ} {s : Finset ℕ}

theorem IsTest.adds (t : L.IsTest X μ (z ^ (k + 1)) w C ε) (p : 0 ≤ C) (q : 0 ≤ ε) : L.Adds X μ z (range (w + S.width + 2)) C ε := by
  refine ⟨fun h => t.bounded (h.pow k), @fun Λ _ _ M M' N N' f h h' hom => ?_⟩
  replace h := h.pow k
  replace h' := h'.pow k
  have := h.fin; have := h'.fin
  have id : M.Hom M .id := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have a := t.chain (M' := fun _ => M) (N := Nat.rec ⊥ fun _ _ c => N c ⊓ (N' c).comap f) (D := fun _ => N) (fun _ => .id) 1
    (Nat.rec ⟨.bot, h, id⟩ fun _ _ => ⟨h.comap h' hom, h, id⟩) rfl (by simp)
  have b := t.chain (M := M) (M' := Nat.rec M fun _ _ => M') (N := Nat.rec ⊥ fun j _ => j.rec (N · ⊓ f.ker) fun _ _ c => N c ⊓ (N' c).comap f)
    (D := Nat.rec (N · ⊓ f.ker) fun _ _ => N') (Nat.rec .id fun _ _ => f) 2
    (by rintro (_ | _ | _); exacts [⟨.bot, h.ker hom, id⟩, ⟨h.ker hom, h', hom⟩, ⟨h.comap h' hom, h', hom⟩]) rfl (by
      rintro (_ | _ | _) l c
      exacts [⟨(inf_bot_eq _).symm, le_rfl⟩, ⟨((inf_assoc ..).trans (congrArg _ (inf_eq_right.2 f.ker_le_comap))).symm, inf_le_right⟩, by omega])
  simp only [sum_range_succ _ 1, sum_range_one] at a b
  have up {M : G.Mod Λ _} {N} (h : L.Graded X (z ^ (k + 1)) M N) := mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono (show w + 1 ≤ w + S.width + 2 by omega)) fun a _ _ => h.degreeDefect_nonneg a) p
  have le := mul_le_mul_of_nonneg_left (sum_le_sum fun (a : ℕ) (_ : a ∈ range (w + S.width + 2)) => realLength_mono (inf_le_left : N a ⊓ f.ker ≤ _)) q
  change |μ M (fun c => N c ⊓ (N' c).comap f) - (μ M (N · ⊓ f.ker) + μ M' N')| ≤ C * ∑ a ∈ _, (L.degreeDefect X M (N · ⊓ f.ker) (a : ℕ) + L.degreeDefect X M' (N' ·) a) +
    ∑ a ∈ _, ((C + ε) * (rlen Λ ↥(N (a : ℕ) ⊓ f.ker) + rlen Λ (N' a)) - C * rlen Λ ↥(N a ⊓ (N' a).comap f)) at b
  change |μ M (fun c => N c ⊓ (N' c).comap f) - _| ≤ _ + ∑ a ∈ _, (_ - C * rlen Λ ↥(N (a : ℕ) ⊓ (N' a).comap f)) at a
  simp only [far_eq, sum_add_distrib, sum_sub_distrib, ← mul_sum, abs_le] at a b ⊢
  constructor <;> linarith [up h, up h', up (h.ker hom)]

def Func.twist (μ : L.Func X) (b : ℕ) : L.Func X := fun M N => μ M fun c => N (c + b)

theorem degreeDefect_shift {M : G.Mod Λ 𝓑} (N : ℚ → Submodule Λ M) (b a : ℕ) : L.degreeDefect X M (fun c => N (c + b)) a = L.degreeDefect X M (N ·) (a + b : ℕ) :=
  defect_congr₂ fun _ => by simp [add_right_comm]

theorem Adds.twist (t : L.Adds X μ z s C ε) (b : ℕ) : L.Adds X (Func.twist μ b) z (s.map (addRightEmbedding b)) C ε := by
  refine ⟨fun h => (t.bounded (h.twist b)).trans_eq ?_, @fun Λ _ _ M M' N N' f h k hom => (t.adds (h.twist b) (k.twist b) hom).trans_eq ?_⟩ <;> rw [sum_map]
  · exact congrArg _ (sum_congr rfl fun a _ => by rw [← Nat.cast_add]; rfl)
  · exact sum_congr rfl fun a _ => by rw [degreeDefect_shift N, degreeDefect_shift N', degreeDefect_shift (N · ⊓ f.ker), ← Nat.cast_add]; rfl

end Layout
end GaussianVarieties.Contract
