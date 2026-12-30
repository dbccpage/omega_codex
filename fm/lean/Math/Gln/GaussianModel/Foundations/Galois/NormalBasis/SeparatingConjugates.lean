import Gln.GaussianModel.Foundations.Galois.NormalBasis.TameElements
import Gln.GaussianModel.Foundations.Galois.LinearAlgebra
import Gln.GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set
variable {L : Lin} [Tensor L] {T : Set Site} {π : ℕ → Equiv.Perm Site} {A B : L.Sub Unit} {s : Finset ℕ}

def power (π : ℕ → Equiv.Perm Site) (s : Finset ℕ) (A : L.Sub Unit) : L.Sub Unit := s.inf fun i => perm (π i) A

theorem rk_power (c : Copies ∅ T π) (o : On T A) : rk (power π s A) = rk A ^ s.card := by
  simp [power, rk_finsetInf_indep ((c.indep o o).set_pairwise _)]

theorem on_power (o : On T A) : On (⋃ i ∈ s, π i '' T) (power π s A) :=
  (On _).finsetInf fun i m => On.mono (On.image o _) (subset_iUnion₂ (s := fun i _ => π i '' T) i m)

theorem rk_inf_inf_sup_le {X Y X' Y' : L.Sub Unit} (x : On T X) (y : On T Y) (x' : On Tᶜ X') (y' : On Tᶜ Y') :
    rk (X ⊓ X' ⊓ (Y ⊔ Y')) ≤ rk (X ⊓ Y) * rk X' + rk (X' ⊓ Y') * rk X := by
  have e (Y : L.Sub Unit) : (Y.left Unit).reindex (.prodPUnit _) = Y := by ext; simp
  have := excess_tensor₂ x y x' y'
  rw [← excess_reindex _ _ (.prodPUnit _), tens_unit, reindex_sup, ← pow_eq_right, e, pow_unit, pow_unit, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂,
    (On.indep_compl x x').rk_inf] at this
  linarith [mul_nonneg (rk_nonneg (X ⊓ Y)) (rk_nonneg (X' ⊓ Y'))]

namespace Action
variable [Complete L] {G : Type*} [Group G] [TopologicalSpace G] {ρ : Action G L} {U U' V V' V'' : Set G} {t : ℝ}

theorem span_power_le : ρ.span V (power π s A) ≤ power π s (ρ.span V A) := ρ.span_le_iff.2 fun g m => by
  simp only [power, Hom.map_finsetInf, SitedFieldEmbedding.map_perm]; exact Finset.inf_mono_fun fun _ _ => (perm _).mono (ρ.le_span m)

variable (ρ π A) in
def Separates (V V' : Set G) : Prop :=
  ∀ᶠ t in 𝓝[<] 1, ∃ C, ∀ s, rk (ρ.span V (power π s A) ⊓ ρ.span V' (power π s A)) ≤ C * (t * rk A) ^ s.card

theorem Separates.symm (h : ρ.Separates π A V V') : ρ.Separates π A V' V := by simpa only [Separates, inf_comm] using h

theorem Separates.subset (h : ρ.Separates π A V V') (l : U' ⊆ V') : ρ.Separates π A V U' :=
  h.mono fun _ h => h.imp fun _ h s => le_trans (by gcongr) (h s)

theorem separates_empty : ρ.Separates π A V ∅ := .of_forall fun _ => ⟨0, by simp⟩

variable [IsTopologicalGroup G] (c : Copies ∅ T π) (o : On T A) (tame : ρ.Tame A) (n : A ≠ ⊥)
include c o tame

theorem separates_nhds {g g' : G} (n : ρ g A ≠ ρ g' A) : ∃ V ∈ 𝓝 g, ∃ V' ∈ 𝓝 g', ρ.Separates π A V V' := by
  have d := dist_pos.2 n
  obtain ⟨O, m, r⟩ := tame.exists_nhds (ε := dist (ρ g A) (ρ g' A) / 5) (by positivity)
  have e (g : G) : (· * g⁻¹) ⁻¹' O ∈ 𝓝 g := (continuous_mul_const _).tendsto' _ _ (mul_inv_cancel g) m
  have l : rk (ρ g (ρ.span O A) ⊓ ρ g' (ρ.span O A)) < 1 * rk A := by
    have := dist_triangle4 (ρ g A) (ρ g (ρ.span O A)) (ρ g' (ρ.span O A)) (ρ g' A)
    rw [Emb.dist_eq, Emb.dist_eq, dist_comm _ A, dist_of_le (ρ.self_le_span (A := A) (mem_of_mem_nhds m))] at this
    rw [rk_inf_eq_dist, Emb.rk_eq, Emb.rk_eq]; linarith
  refine ⟨_, e g, _, e g', Eventually.filter_mono nhdsWithin_le_nhds <| ((tendsto_id.mul_const _).eventually_const_le l).mono fun t l => ⟨1, fun s => ?_⟩⟩
  grw [span_power_le, span_power_le, ← apply_span, ← apply_span]
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (rk_nonneg _) l _).trans (one_mul _).ge)
  rw [← rk_power c ((On T).inf ((ρ g).on (ρ.on_span o)) ((ρ g').on (ρ.on_span o)))]
  simp only [power, Hom.map_inf, ← Finset.inf_inf]; rfl

variable [CompactSpace G]
include n

theorem rk_span_power_le (t0 : 0 < t) (t1 : t < 1) : ∃ C, ∀ s V, rk (ρ.span V (power π s A)) ≤ C * (rk A / t) ^ s.card := by
  have p : 0 < rk A := by simpa using rk_strictMono n.bot_lt
  obtain ⟨O, m, r⟩ := tame.exists_nhds (ε := rk A / t - rk A) (by rw [sub_pos, lt_div_iff₀ t0]; nlinarith)
  obtain ⟨C, h⟩ := ρ.exists_rk_span_le m
  refine ⟨C, fun s V => ?_⟩
  have := rk_nonneg (ρ.span O A)
  grw [subset_univ V, h, span_power_le, rk_power c (ρ.on_span o), r, add_sub_cancel]

theorem Separates.mul_le (h : ρ.Separates π A V V') : ∀ᶠ t in 𝓝[<] 1, ∃ C, ∀ a b : Finset ℕ, b.card ≤ a.card + 1 →
    rk (ρ.span V (power π a A) ⊓ ρ.span V' (power π a A)) * rk (ρ.span V (power π b A)) ≤ C * (t * rk A) ^ (a.card + b.card) := by
  have I : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT one_pos
  have : Tendsto (fun t : ℝ => t ^ 3) (𝓝[<] 1) (𝓝[<] 1) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_pow 3).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds, mem_of_superset I fun t m => pow_lt_one₀ m.1.le m.2 three_ne_zero⟩
  filter_upwards [this.eventually h, I] with t ⟨C, h⟩ ⟨t0, t1⟩
  obtain ⟨D, k⟩ := rk_span_power_le c o tame n t0 t1
  have C0 : 0 ≤ C := by simpa using (rk_nonneg _).trans (h ∅)
  have D0 : 0 ≤ D := by simpa using (rk_nonneg _).trans (k ∅ V)
  have := rk_nonneg A
  refine ⟨C * D / t ^ 2, fun a b l => (mul_le_mul (h a) (k b V) (rk_nonneg _) (by positivity)).trans ?_⟩
  calc _ = C * D / t ^ 2 * (t * rk A) ^ (a.card + b.card) * (t ^ (a.card + 1) / t ^ b.card) ^ 2 := by rw [div_pow]; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (div_le_one_of_le₀ (pow_le_pow_of_le_one t0.le t1.le l) (by positivity)))

theorem Separates.union (h : ρ.Separates π A V V') (k : ρ.Separates π A V V'') : ρ.Separates π A V (V' ∪ V'') := by
  filter_upwards [h.mul_le c o tame n, k.mul_le c o tame n] with t ⟨C, h⟩ ⟨D, k⟩
  refine ⟨C + D, fun s => ?_⟩
  obtain ⟨a, l, e⟩ := s.exists_subset_card_eq (Nat.div_le_self _ 2)
  have card := Finset.card_sdiff_add_card_eq_card l
  have le {a} (l : a ⊆ s) V : ρ.span V (power π s A) ≤ ρ.span V (power π a A) := ρ.span_mono le_rfl (Finset.inf_mono l)
  have oa V := ρ.on_span (V := V) (on_power (π := π) (s := a) o)
  have ob V : On (⋃ i ∈ a, π i '' T)ᶜ (ρ.span V (power π (s \ a) A)) := ρ.on_span <| On.compl (on_power o) <|
    disjoint_iUnion₂_left.2 fun i m => disjoint_iUnion₂_right.2 fun j m' => c.pairwise (by grind)
  replace h := h a (s \ a) (by omega); replace k := k (s \ a) a (by omega)
  rw [add_comm] at h; rw [card] at h k
  refine (rk_mono (inf_le_inf (le_inf (le l V) (le Finset.sdiff_subset V))
    (ρ.span_union.trans_le (sup_le_sup (le l V') (le Finset.sdiff_subset V''))))).trans
      ((rk_inf_inf_sup_le (oa _) (oa _) (ob _) (ob _)).trans (by linarith))

theorem separates (k : IsCompact V) (k' : IsCompact V') (h : ∀ g ∈ V, ∀ g' ∈ V', ρ g A ≠ ρ g' A) : ρ.Separates π A V V' := by
  refine .symm <| k.induction_on separates_empty (fun _ _ l h => h.subset l) (fun _ _ => .union c o tame n) fun g m => ?_
  suffices ∃ U ∈ 𝓝 g, ρ.Separates π A U V' from this.imp fun _ h => ⟨mem_nhdsWithin_of_mem_nhds h.1, h.2.symm⟩
  refine k'.induction_on ⟨univ, univ_mem, separates_empty⟩ (fun _ _ l h => h.imp fun _ h => ⟨h.1, h.2.subset l⟩) ?_ fun g' m' => ?_
  · exact fun _ _ ⟨_, m, h⟩ ⟨_, m', h'⟩ =>
      ⟨_, inter_mem m m', .union c o tame n (h.symm.subset inter_subset_left).symm (h'.symm.subset inter_subset_right).symm⟩
  · obtain ⟨U, u, U', u', h⟩ := separates_nhds c o tame (h g m g' m')
    exact ⟨U', mem_nhdsWithin_of_mem_nhds u', U, u, h⟩

end Action
end GaussianFoundations.Galois
