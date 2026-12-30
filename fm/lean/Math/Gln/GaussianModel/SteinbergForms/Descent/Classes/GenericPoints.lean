import Gln.GaussianModel.SteinbergForms.Descent.Classes.RowsOfLegs
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Points

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology SteinbergRankThree.Constants SteinbergRankThree.Constants.Points

variable {L k K Ω : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} [Tensor k] [Complete k]
  [Tensor K] [Tensor Ω] {ι : Type} [Finite ι] {A : L.Sub ι}

theorem GenericOver.exists_emb [Complete Ω] {j : SitedFieldEmbedding k Ω} {ξ} (h : GenericOver N j.range ξ) (𝓔 : Enlargement N k K)
    (b : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → ξ X = j (𝓔.base X)) :
    ∃ i : SitedFieldEmbedding K Ω, i.comp 𝓔.const = j ∧ ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → i (𝓔.old A) = ξ A :=
  𝓔.exists_emb fun _ _ _ a X => tendsto_nhds_unique (tendsto_const_nhds.congr fun z => (h z a (j.range_self X)).symm) (𝓔.tendsto_test b a X)

omit [Integers.Large L] in
theorem genericOver_of_conjugate {j : SitedFieldEmbedding k Ω} {ξ : PartialFieldEmb N.field Ω}
    (h : ∀ z, ∃ ρ : SitedFieldEmbedding Ω Ω, ρ.comp j = j ∧ ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → ρ (ξ A) = ξ (N.act z A)) : GenericOver N j.range ξ := by
  rintro ι _ A _ z a ⟨X, -, rfl⟩
  obtain ⟨ρ, c, o⟩ := h z
  rw [← ρ.rk_eq (ξ A ⊓ _), Hom.map_inf, o _ _ a]; exact congr(rk (_ ⊓ $c X)).symm

omit [Integers.Large L] in
theorem enlargement_ext [Complete K] [Complete Ω] (𝓔 : Enlargement N k K) {σ τ : SitedFieldEmbedding K Ω} (c : σ.comp 𝓔.const = τ.comp 𝓔.const)
    (h : ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → σ (𝓔.old A) = τ (𝓔.old A)) : σ = τ :=
  have l : _ ≤ (σ.toPartialFieldEmb ⊤).equalizer (τ.toPartialFieldEmb ⊤) := 𝓔.generate.ge.trans <|
    sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ X => by simpa using congr($c X)) ((PartialFieldEmb.range_le _).2 fun _ _ _ a => by simpa using h _ _ a)
  SitedFieldEmbedding.ext fun _ _ X => by simpa using l (X := X) trivial

variable [IsRich k] [Complete K] {𝓔 : Enlargement N k K} {ξ : ℕ → PartialFieldEmb N.field k}

namespace Successive
variable (h : Successive N ξ) (o : ∀ n, 𝓔.Over (ξ n))
include h o

theorem exists_filter (s : Finset ℕ) : ∃ l : Filter (ℕ → Z), l.NeBot ∧ (∀ a ∈ s, Tendsto (· a) l (cocompact Z)) ∧
    (∀ᶠ z in l, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 < dist (z a) (z b)) ∧ ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, N.field X → N.field Y →
      Tendsto (fun z => rk (X ⊓ s.inf fun a => N.act (z a) Y)) l (𝓝 (rk (ξ 0 X ⊓ s.inf fun a => ξ (a + 1) Y))) := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨⊤, inferInstance, by simp, by simp, fun x _ => by simp [(ξ 0).rk_eq x]⟩
  | insert m s lt ih =>
  obtain ⟨l, _, far, spread, t⟩ := ih
  have ne {a} (i : a ∈ s) (z : ℕ → Z) (u) : Function.update z m u a = z a := Function.update_of_ne (lt a i).ne ..
  refine ⟨(cocompact Z).bind fun u => l.map (Function.update · m u), ?_, fun a i U n => ?_, eventually_bind.2 (.of_forall fun u => ?_), fun {_ _ X Y} x y => ?_⟩
  · simp [← frequently_true_iff_neBot, frequently_bind]
  · rw [Filter.mem_map, mem_bind']
    obtain rfl | i := Finset.mem_insert.1 i
    · filter_upwards [n] with u n using Filter.mem_map.2 (univ_mem' fun _ => by simpa)
    · exact univ_mem' fun u => show ∀ᶠ z in l, _ ∈ U from ((far a i).eventually_mem n).mono fun z k => by simpa [ne i] using k
  · rw [eventually_map]
    filter_upwards [spread, (eventually_all_finset s).2 fun a i => ((tendsto_dist_right_cocompact_atTop u).comp (far a i)).eventually_gt_atTop 2] with z p q
    simp +contextual only [Finset.forall_mem_insert, ne, Function.update_self]
    exact ⟨⟨by simp, fun b i _ => dist_comm u _ ▸ q b i⟩, fun a i => ⟨fun _ => q a i, p a i⟩⟩
  set W := ξ 0 X ⊓ s.inf fun a => ξ (a + 1) Y
  have w : (⨆ i < m + 1, (ξ i).range) W := Class.inf _ (SubField.mem_iSup 0 (SubField.mem_iSup m.succ_pos ((ξ 0).range_self x))) <|
    Class.finsetInf _ fun a i => SubField.mem_iSup (a + 1) (SubField.mem_iSup (Nat.succ_lt_succ (lt a i)) ((ξ _).range_self y))
  have g := (o 0).tendsto y W
  rw [← tendsto_nhds_unique (tendsto_const_nhds.congr fun z => (h (m + 1) z y w).symm) ((o _).tendsto y W)] at g
  rw [Finset.inf_insert, inf_left_comm]
  refine tendsto_nhds.2 fun U u i => mem_bind'.2 (mem_of_superset (g (u.mem_nhds i)) fun z i => ?_)
  have k := t (N.field.inf x (N.act.mem z y)) y
  rw [(ξ 0).map_inf x (N.act.mem z y), inf_assoc, inf_left_comm] at k
  refine (eventually_map (P := fun _ => _ ∈ U)).2 ((k.eventually_mem (u.mem_nhds i)).mono fun v i => ?_)
  simpa [inf_assoc, Finset.inf_congr rfl fun a i => congrArg (N.act · Y) (ne i v z)] using i

theorem presents {S n w m ε Γ} {B : L.Sub (Fin w)} (s : Small.Sums N S n m ε Γ B A) (e : Fin (n + 1) ↪ ℕ) :
    Presents Sᶜ m ε (ξ 0 Γ) (fun a => ξ (e a + 1) B) fun a => ξ (e a + 1) A := by
  obtain ⟨l, _, -, spread, t⟩ := h.exists_filter o (.map e .univ)
  have p : ∀ᶠ z in l, Presents Sᶜ m ε Γ (fun a => N.act (z (e a)) B) fun a => N.act (z (e a)) A :=
    spread.mono fun z p => s.presents fun a b n => p _ (by simp) _ (by simp) (e.injective.ne n)
  obtain ⟨z, q⟩ := p.exists
  have i {M : Lin} {κ : Type} [Finite κ] (f : ℕ → M.Sub κ) : (Finset.univ.map e).inf f = inter fun a => f (e a) := by ext; simp
  have g : N.field Γ := N.act.constants_le s.neutral
  have y : N.field (B.left ι ⊔ A.right (Fin w)) := N.field.sup (N.field.left s.kernel) (N.field.right s.mem)
  have v {M : Lin} [Tensor M] (σ : PartialFieldEmb N.field M) : σ (B.left ι ⊔ A.right (Fin w)) = (σ B).left ι ⊔ (σ A).right (Fin w) := by
    rw [σ.map_sup (N.field.left s.kernel) (N.field.right s.mem), σ.map_left s.kernel, σ.map_right s.mem]
  refine ⟨⟨q.pos, q.card, fun _ => (ξ _).on s.kernel s.off, fun a => ?_, ?_⟩, fun _ => by simpa using (ξ _).on s.mem s.on, ?_⟩
  · rw [← q.rk_eq a, (ξ _).rk_eq s.kernel, (N.act _).rk_eq s.kernel]
  · have := tendsto_nhds_unique (t N.field.top s.kernel) (tendsto_const_nhds (x := 0) |>.congr' (p.mono fun z p => by simp only [i, p.inter_eq]; simp))
    rw [i] at this; simpa using this
  have a := ((t N.field.top y).const_add (rk Γ)).sub ((t g y).const_mul 2)
  simp only [i, v, PHom.map_top, top_inf_eq] at a
  have d {M : Lin} [Tensor M] (X Y : M.Sub (Fin w × ι)) : dist X Y = rk X + rk Y - 2 * rk (X ⊓ Y) := by
    rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm]; ring
  rw [d, (ξ 0).rk_eq g]; exact le_of_tendsto a (p.mono fun z p => (d ..).ge.trans p.near)

theorem tendsto (a : N.field A) (X : k.Sub ι) : Tendsto (fun n => rk (ξ n A ⊓ X)) atTop (𝓝 (rk (𝓔.old A ⊓ 𝓔.const X))) := by
  refine (tendsto_add_atTop_iff_nat 1).1 (Metric.tendsto_nhds.2 fun ε p => ?_)
  obtain ⟨S, c, u⟩ := exists_on A; obtain ⟨T, d, v⟩ := exists_on X
  obtain ⟨_, -, -, served⟩ := Small.exists_kernels (N := N)
  obtain ⟨n, w, m, Γ, B, -, s⟩ := (served a _ (show 0 < ε / 3 by positivity)).exists_sums (c.union d) (On.inl u)
  have x : On (S ∪ T)ᶜᶜ X := by rw [compl_compl]; exact On.inr v
  set r := rk (ξ 0 Γ ⊓ X.right (Fin w)) / Nat.card (Fin w)
  have key (σ : ℝ) (one : |σ| = 1) : (∀ᶠ i in atTop, σ * (rk (ξ (i + 1) A ⊓ X) - r) ≤ ε / 3) ∧ σ * (rk (𝓔.old A ⊓ 𝓔.const X) - r) ≤ ε / 3 := by
    have sum {B A} (q : Presents (α := Fin (n + 1)) (S ∪ T)ᶜ m (ε / 3) (ξ 0 Γ) B A) : ∑ a, σ * (rk (A a ⊓ X) - r) ≤ (n + 1) * (ε / 3) := by
      rw [← Finset.mul_sum]; refine le_of_abs_le ?_; rw [abs_mul, one, one_mul]; exact (q.abs_sum_le x).trans (by simp)
    refine ⟨?_, le_of_tendsto ((((o 0).tendsto a X).sub_const r).const_mul σ) (eventually_le_of_spread fun z p =>
      sum ((s.presents p).map (ξ 0) (N.act.constants_le s.neutral) (fun _ => N.act.mem _ s.kernel) fun _ => N.act.mem _ a))⟩
    by_contra! f
    obtain ⟨φ, mono, l⟩ := extraction_of_frequently_atTop f
    refine (sum (h.presents o s ⟨fun a => φ a, mono.injective.comp Fin.val_injective⟩)).not_gt ?_
    exact lt_of_le_of_lt (by simp) (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => l _)
  filter_upwards [(key 1 abs_one).1, (key (-1) (by simp)).1] with i a b
  exact abs_lt.2 (by constructor <;> linarith [(key 1 abs_one).2, (key (-1) (by simp)).2])

theorem exists_values {𝒰 : Ultrafilter ℕ} (l : (𝒰 : Filter ℕ) ≤ atTop) : ∃ i : SitedFieldEmbedding K (FieldUltrapower 𝒰 k), i.comp 𝓔.const = udiag 𝒰 k ∧
    ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → i (𝓔.old A) = ulim 𝒰 fun n => ξ n A :=
  𝓔.exists_emb (ξ := .ulim 𝒰 ξ) fun _ _ A a X => by
    rw [PartialFieldEmb.ultralimit_apply, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf, rk_ultralimit_eq ((h.tendsto o a X).mono_left l)]

end Successive
end SteinbergForms.Legs
