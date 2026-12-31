import Gln.GaussianModel.RankTwo.Points.Line.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {Q : Width τ} {α κ : Type} [Finite κ] {e t v : ℝ} {z : Qbar} {S T : Finset α} {c : α → Qbar} {ε : α → ℝ}

section
variable {R : (τ → Qbar) → Prop} {L : Lin} (𝒜 : Acts Q R L) {X Y N : L.Sub Unit} {A : Qbar → L.Sub Unit} {x : κ → L.M}

@[simp] theorem mem_condition : x ∈ condition 𝒜 κ z e X ↔ 𝒜.jet κ z e x ∈ X.pow κ := Lin.Map.mem_preimage

theorem mem_conditions : x ∈ conditions 𝒜 κ A S c ε ↔ ∀ j ∈ S, 𝒜.jet κ (c j) (ε j) x ∈ (A (c j)).pow κ := by
  simp only [conditions, Lin.Sub.mem_finsetInf, mem_condition]

variable [Ranked L]

@[simp] theorem rankOn_empty : rankOn 𝒜 κ v N A ∅ c ε = 0 := by simp [rankOn, conditions]

theorem rankOn_nonneg : 0 ≤ rankOn 𝒜 κ v N A S c ε := exc_nonneg ..

theorem rankOn_mono (l : S ⊆ T) : rankOn 𝒜 κ v N A S c ε ≤ rankOn 𝒜 κ v N A T c ε := excess_mono₃ le_rfl (inf_mono l)

theorem rankOn_insert [DecidableEq α] (j) : rankOn 𝒜 κ v N A (insert j S) c ε =
    rankOn 𝒜 κ v N A S c ε + exc (𝒜.polys κ v ⊓ N.pow κ ⊓ conditions 𝒜 κ A S c ε) (condition 𝒜 κ (c j) (ε j) (A (c j))) := by
  simp only [rankOn, conditions, inf_insert, excess_eq_rank_sub_rank_inf₂]
  rw [inf_comm (condition ..), ← inf_assoc]; ring

variable [PolyClosed R] [Q.Linear] (p : Powers R z)
include p

theorem range_jet : (𝒜.jet κ z e).range = 𝒜.polys κ e := le_antisymm (Lin.Map.image_le_iff.2 fun x _ => by simpa using 𝒜.jet_mem_polys p e x)
  fun x m => Lin.Map.mem_image.2 ⟨𝒜.affine κ 1 (-z) x, trivial, by rw [𝒜.jet_eq p, 𝒜.affine_affine .one p .one p.neg]; simpa using 𝒜.mem_polys.1 m⟩

theorem rk_condition : rk (condition 𝒜 κ z e X) = Nat.card κ - exc (𝒜.polys κ e) (X.pow κ) := by rw [condition, Lin.Map.rk_preimage, range_jet 𝒜 p]

theorem condition_eq : condition 𝒜 κ z e X = (𝒜.jet κ z e).preimage (𝒜.polys κ e ⊓ X.pow κ) := by ext x; simp [𝒜.jet_mem_polys p]

theorem condition_anti (s : 𝒜.Stable X) (l : t ≤ e) : condition 𝒜 κ z e X ≤ condition 𝒜 κ z t X := fun x m => by
  rw [mem_condition] at m ⊢; rw [← 𝒜.cut_jet p l]; exact 𝒜.jet_mem .zero _ s m

omit p in
theorem rk_polys_le (o : 0 ≤ e) : rk (𝒜.polys κ e) ≤ e := (𝒜.rk_polys_eq_min o).trans_le inf_le_left

end

variable {L : Lin} [World L] {W : AllFields τ L} [Q.Linear] (F : Frame W Q) {X Y N : L.Sub Unit} {A : Qbar → L.Sub Unit} {V : L.Div} {K : L.Sub κ}

theorem indep_polys (o : On F.sitesᶜ X) : Indep (F.polys κ e) X := On.indep_compl F.on_polys o

theorem exc_polys_inf_pow_le (x : On F.sitesᶜ X) (y : On F.sitesᶜ Y) (o : 0 ≤ e) : exc (F.polys κ e ⊓ X.pow κ) (F.polys κ e ⊓ Y.pow κ) ≤ e * exc X Y := by
  rw [exc_inf_pow_eq_rk_mul (indep_polys F x) (indep_polys F y)]; exact mul_le_mul_of_nonneg_right (rk_polys_le _ o) (exc_nonneg ..)

theorem excess_condition_le (x : On F.sitesᶜ X) (y : On F.sitesᶜ Y) (o : 0 ≤ e) : exc (condition F.toActs κ z e X) (condition F.toActs κ z e Y) ≤ e * exc X Y := by
  grw [condition_eq _ (.adm z), condition_eq _ (.adm z), Lin.Map.excess_preimage_le₄, exc_polys_inf_pow_le F x y o]

theorem excess_condition_add_le (x : On F.sitesᶜ X) (o : 0 ≤ e) (p : 0 ≤ t) : exc (condition F.toActs κ z e X) (condition F.toActs κ z (e + t) X) ≤ t := by
  rw [excess_of_ge₂ (condition_anti _ (.adm z) (F.stable x) (by linarith))]
  simp only [rk_condition _ (Powers.adm z), exc_pow_eq_rk_mul_one_sub (indep_polys F x), F.rk_polys_eq_min o, F.rk_polys_eq_min (add_nonneg o p)]
  nlinarith [rk_nonneg X, rk_le_one X, show min (e + t) (Nat.card κ) ≤ min e (Nat.card κ) + t by grind]

theorem excess_condition_le_of_le_pow (n : On F.sitesᶜ N) (x : On F.sitesᶜ X) (o : 0 ≤ e) (l : K ≤ N.pow κ) : exc K (condition F.toActs κ z e X) ≤ e * exc N X :=
  (excess_mono₃ (fun _ m => (mem_condition _).2 (F.jet_mem (.adm z) _ (F.stable n) (l m))) le_rfl).trans (excess_condition_le F n x o)

theorem rankOn_union_le [DecidableEq α] (n : On F.sitesᶜ N) (a : ∀ z, On F.sitesᶜ (A z)) (o : ∀ j ∈ T, 0 ≤ ε j) :
    rankOn F.toActs κ v N A (S ∪ T) c ε ≤ rankOn F.toActs κ v N A S c ε + ∑ j ∈ T, ε j * exc N (A (c j)) := by
  induction T using Finset.induction with
  | empty => simp
  | insert j T m h =>
    rw [forall_mem_insert] at o
    grw [union_insert, rankOn_insert, h o.2, sum_insert m, excess_condition_le_of_le_pow F n (a _) o.1 (inf_le_left.trans inf_le_right)]; linarith

theorem rankOn_le_mass (n : On F.sitesᶜ N) (a : ∀ z, On F.sitesᶜ (A z)) (o : ∀ j ∈ S, 0 ≤ ε j) : rankOn F.toActs κ v N A S c ε ≤ ∑ j ∈ S, ε j * exc N (A (c j)) := by
  classical simpa using rankOn_union_le F (κ := κ) (v := v) (S := ∅) (c := c) n a o

variable [Reductions L] [Fact (W.infty ⊓ V = 0)]

theorem excess_mod_polys_le (x : On F.sitesᶜ X) (y : On F.sitesᶜ Y) (o : 0 ≤ e) :
    exc ((F.mod V).polys κ e ⊓ (red V X).pow κ) ((F.mod V).polys κ e ⊓ (red V Y).pow κ) ≤ e * exc (red V X) (red V Y) := by
  wlog l : e ≤ Nat.card κ generalizing e with h
  · have h := h (Nat.cast_nonneg _) le_rfl
    rw [Acts.polys_eq_top _ (by linarith)] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (exc_nonneg ..))
  rw [excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_left, show (red V X).pow κ ⊓ (red V Y).pow κ = (red V X ⊓ red V Y).pow κ by ext; simp [forall_and],
    F.rk_mod_polys_inf (On.redOn x) o l, F.rk_mod_polys_inf (Class.inf _ (On.redOn x) (On.redOn y)) o l, excess_eq_rank_sub_rank_inf₂, mul_sub]

theorem red_condition (p : Powers (W.Integral V) z) : red V (condition F.toActs κ z e X) ≤ condition (F.mod V) κ z e (red V X) := fun x m => by
  simpa using (F.reduces_jet p).mapsTo (fun _ => (mem_condition _).1) x m

end RankTwoForms.Points.Line
