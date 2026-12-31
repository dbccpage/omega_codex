import Gln.GaussianModel.MaassForms.AdicConstants.BoundedMatrices
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Size

noncomputable section
namespace Maass.Legs.Exact
open Filter Topology Matrix GaussianFoundations Set Module
open Fintype (card)

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {ι : τ → Type} {k : Lin} [Tensor k] (𝓜 : Matrices τ F Adic.Admissible k) (R : Chart ι)
  {a b : ∀ i, Matrix (ι i) (ι i) F} {x : Unit → k.M}

def op (a : ∀ i, Matrix (ι i) (ι i) F) : k.Map Unit Unit := 𝓜.act (R.kernel a)

open Classical in
def top : k.Sub Unit := (op 𝓜 R fun _ => 1).range

theorem top_eq [∀ i, DecidableEq (ι i)] : top 𝓜 R = (op 𝓜 R fun _ => 1).range := by unfold top; congr!

@[simp] theorem op_zero : op 𝓜 R (fun _ => 0) = 0 := by simpa [op] using 𝓜.act_add R .zero .zero

theorem op_congr (e : ∀ᶠ i in τ.𝒰, a i = b i) (h : Adic.Admissible a := by simp) : op 𝓜 R a = op 𝓜 R b := 𝓜.act_congr R h (h.congr e) e

theorem op_add (h : Adic.Admissible a) (h' : Adic.Admissible b) : (op 𝓜 R fun i => a i + b i) = op 𝓜 R a + op 𝓜 R b := 𝓜.act_add R h h'

theorem op_mem (h : Adic.Admissible a) {X : k.Sub Unit} (o : On (↑R.sites)ᶜ X) (m : x ∈ X) : op 𝓜 R a x ∈ X :=
  ((Adic.image_of_indep (On.indep_compl (𝓜.on_act R h) o)).le (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)).2

variable [∀ i, Fintype (ι i)]

theorem op_mul (h : Adic.Admissible a) (h' : Adic.Admissible b) : (op 𝓜 R fun i => a i * b i) = op 𝓜 R a * op 𝓜 R b := 𝓜.act_mul R h h'

theorem op_op (h : Adic.Admissible a) (h' : Adic.Admissible b) (x) : op 𝓜 R a (op 𝓜 R b x) = op 𝓜 R (fun i => a i * b i) x := by rw [op_mul _ _ h h']; rfl

theorem range_mul (h : Adic.Admissible a) (h' : Adic.Admissible b) : (op 𝓜 R fun i => a i * b i).range = (op 𝓜 R a).image (op 𝓜 R b).range := by
  rw [op_mul _ _ h h']; exact Lin.Map.image_comp ..

theorem range_mul_le (h : Adic.Admissible a) (h' : Adic.Admissible b) : (op 𝓜 R fun i => a i * b i).range ≤ (op 𝓜 R a).range :=
  (range_mul _ _ h h').trans_le (Lin.Map.image_mono _ le_top)

theorem rk_mul_le (h : Adic.Admissible a) (h' : Adic.Admissible b) : rk (op 𝓜 R fun i => a i * b i).range ≤ rk (op 𝓜 R b).range :=
  range_mul 𝓜 R h h' ▸ Lin.Map.rk_image_le ..

theorem tendsto_top : Tendsto (fun i => rk (top 𝓜 R) * (card (ι i) / card (ι i))) τ.𝒰 (𝓝 (rk (top 𝓜 R))) := by
  obtain h | h := τ.𝒰.em fun i => card (ι i) = 0
  · rw [top, op_congr (b := fun _ => 0) _ _ (h.mono fun i h => ext (Fintype.card_eq_zero_iff.1 h).elim)]; simp
  · exact tendsto_nhds_of_eventually_eq (h.mono fun i h => by simp [h])

variable (F) in
def coords {n : Type} [DecidableEq n] (s : Finset n) : Matrix n n F := diagonal fun u => if u ∈ s then 1 else 0

variable [∀ i, DecidableEq (ι i)] {s t : ∀ i, Finset (ι i)}

@[simp] theorem admissible_coords (s : ∀ i, Finset (ι i)) : Adic.Admissible fun i => coords F (s i) :=
  .of_zero_one fun _ _ _ => by rw [coords, diagonal_apply]; split_ifs <;> simp

theorem coords_mul {n : Type} [Fintype n] [DecidableEq n] (s t : Finset n) : coords F s * coords F t = coords F (s ∩ t) := by
  simp only [coords, diagonal_mul_diagonal]; congr; grind

private theorem rk_union (d : ∀ i, Disjoint (s i) (t i)) :
    rk (op 𝓜 R fun i => coords F (s i ∪ t i)).range = rk (op 𝓜 R fun i => coords F (s i)).range + rk (op 𝓜 R fun i => coords F (t i)).range := by
  have sum : (op 𝓜 R fun i => coords F (s i ∪ t i)) = (op 𝓜 R fun i => coords F (s i)) + op 𝓜 R fun i => coords F (t i) := by
    rw [← op_add _ _ (by simp) (by simp)]; congr; ext1 i; have := Finset.disjoint_left.1 (d i); simp only [coords, diagonal_add]; congr; grind
  rw [← rk_sup_add_inf, rk_eq_zero.2 (?_ : _ ⊓ _ = _), add_zero]
  · refine congrArg _ (le_antisymm (sum ▸ Lin.Map.image_add_le ..) (sup_le ?_ ?_))
    · simpa [coords_mul] using range_mul_le 𝓜 R (admissible_coords fun i => s i ∪ t i) (admissible_coords s)
    · simpa [coords_mul] using range_mul_le 𝓜 R (admissible_coords fun i => s i ∪ t i) (admissible_coords t)
  refine le_bot_iff.1 fun x m => ?_
  obtain ⟨⟨y, -, rfl⟩, z, -, e⟩ := m.imp Lin.Map.mem_image.1 Lin.Map.mem_image.1
  have z i : coords F (s i ∩ t i) = 0 := by simp [coords, Finset.disjoint_iff_inter_eq_empty.1 (d i)]
  simpa [op_op, coords_mul, z] using congrArg (op 𝓜 R fun i => coords F (s i)) e.symm

private theorem rk_le_of_card (e : ∀ᶠ i in τ.𝒰, (s i).card = (t i).card) :
    rk (op 𝓜 R fun i => coords F (s i)).range ≤ rk (op 𝓜 R fun i => coords F (t i)).range := by
  obtain ⟨g, e⟩ := skolem.1 (e.mono fun i => Equiv.Perm.exists_map_finset_eq _ _)
  have b := (Adic.Admissible.one (K := F) (ι := ι)).submatrix (fun i => g i) fun _ => Equiv.refl _
  have c := (Adic.Admissible.one (K := F) (ι := ι)).submatrix (fun _ => Equiv.refl _) fun i => g i
  grw [← range_mul_le 𝓜 R (admissible_coords t) c, ← rk_mul_le 𝓜 R b (by simpa only [mul_submatrix_one] using (admissible_coords t).submatrix _ _)]
  refine (congrArg (fun f : k.Map Unit Unit => rk f.range) (op_congr _ _ (e.mono fun i e => ?_))).le
  rw [mul_submatrix_one, one_submatrix_mul]; simp [coords, ← e, Function.comp_def]

theorem tendsto_coords (s : ∀ i, Finset (ι i)) :
    Tendsto (fun i => rk (top 𝓜 R) * ((s i).card / card (ι i))) τ.𝒰 (𝓝 (rk (op 𝓜 R fun i => coords F (s i)).range)) := by
  have (s : ∀ i, Finset (ι i)) : ∃ c, Tendsto (fun i => rk (top 𝓜 R) * ((s i).card / card (ι i))) τ.𝒰 (𝓝 c) :=
    ⟨_, (Adic.tendsto_ratio fun i => (s i).card_le_univ).const_mul _⟩
  choose d h using this
  let G s := |d s - rk (op 𝓜 R fun i => coords F (s i)).range|
  have compl (s : ∀ i, Finset (ι i)) : G (fun i => (s i)ᶜ) = G s := by
    have a : d s + d (fun i => (s i)ᶜ) = _ := tendsto_nhds_unique ((h _).add (h _)) (by simpa [← mul_add, ← add_div, ← Nat.cast_add] using tendsto_top 𝓜 R)
    have b := rk_union 𝓜 R fun i => disjoint_compl_right (a := s i)
    rw [show (fun i => coords F (s i ∪ (s i)ᶜ)) = fun _ => 1 by simp [coords], ← top_eq] at b
    exact abs_eq_abs.2 (.inr (by linarith))
  have double s : ∃ t, G t = 2 * G s := by
    wlog l : ∀ᶠ i in τ.𝒰, (s i).card ≤ (s i)ᶜ.card generalizing s
    · exact compl s ▸ this _ ((τ.𝒰.eventually_not.2 l).mono fun i l => by simpa using (not_le.1 l).le)
    choose t sub e using fun i => Finset.exists_subset_card_eq (min_le_right (s i).card (s i)ᶜ.card)
    replace e := l.mono fun i l => (e i).trans (min_eq_left l)
    have disj i : Disjoint (s i) (t i) := le_compl_iff_disjoint_left.1 (sub i)
    have a : d (fun i => s i ∪ t i) = 2 * d s := tendsto_nhds_unique_of_eventuallyEq (h _) ((h s).const_mul 2)
      (e.mono fun i e => by simp only [Finset.card_union_of_disjoint (disj i), e, Nat.cast_add]; ring)
    refine ⟨fun i => s i ∪ t i, ?_⟩
    simp only [G, a, rk_union 𝓜 R disj, (rk_le_of_card 𝓜 R e).antisymm (rk_le_of_card 𝓜 R (e.mono fun _ => .symm)), ← two_mul, ← mul_sub, abs_mul, abs_two]
  have small (n : ℕ) : ∀ s, G s ≤ 2⁻¹ ^ n := by
    induction n with
    | zero => exact fun s => abs_sub_le_of_nonneg_of_le (ge_of_tendsto' (h s) fun _ => mul_nonneg (rk_nonneg _) (by positivity)) (le_of_tendsto' (h s) fun i =>
        (mul_le_of_le_one_left (by positivity) (rk_le_one _)).trans (div_le_one_of_le₀ (Nat.cast_le.2 (s i).card_le_univ) (by simp))) (rk_nonneg _) (rk_le_one _)
    | succ n k => intro s; obtain ⟨t, e⟩ := double s; rw [pow_succ]; linarith [k t]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (by norm_num)) (small · s))) ▸ h s

theorem exists_chart (h : τ.Poly fun i => card (ι i)) (n : ∀ᶠ i in τ.𝒰, Nonempty (ι i)) {S : Set Site} (c : S.Countable) :
    ∃ R : Chart ι, Disjoint S R.sites ∧ op 𝓜 R (fun _ => 1) = 1 := by
  suffices ∃ R : Chart ι, Disjoint S R.sites ∧ top 𝓜 R = ⊤ from this.imp fun R => .imp_right fun e => Lin.Map.ext fun x => by
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 (((top_eq 𝓜 R).symm.trans e).ge (x := x) trivial)
    simp [op_op]
  obtain ⟨⟨j, h⟩, j', base⟩ := And.intro (Scale.Poly.N.mul h) τ.le_base
  obtain ⟨u, inj, new⟩ := Site.exists_new (Fin (j' * j)) c
  let T := Finset.univ.map ⟨u, inj⟩
  let d i := card (T → Fin (τ.base i))
  have e i : ι i × Fin (d i / card (ι i)) ↪ (T → Fin (τ.base i)) :=
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_div_le ..)).some
  have full : top 𝓜 (.full τ T) = ⊤ := by rw [top_eq, op, Chart.kernel_full_one, 𝓜.act_unit]; simp
  refine ⟨((Chart.full τ T).comap e).fst, by simpa [disjoint_right, T], eq_of_le_of_rk_le le_top ?_⟩
  have part : ((Chart.full τ T).comap e).kernel (fun _ => 1) = (Chart.full τ T).kernel fun i => coords F (Finset.univ.map (e i)) :=
    Chart.kernel_eq (fun i => e i) (fun _ _ _ _ _ => .rfl) (by simp [coords, diagonal_apply, one_apply]) (by simp +contextual [coords, diagonal_apply])
  rw [top_eq, op, Chart.kernel_fst_one, part, show rk (⊤ : k.Sub Unit) = 1 - 0 by simp]
  refine le_of_tendsto_of_tendsto (τ.tendsto_cast.inv_tendsto_atTop.const_sub 1) (tendsto_coords 𝓜 _ _) ?_
  filter_upwards [h, base, n] with i h base n
  have big : (τ.N i * card (ι i) : ℝ) ≤ d i := mod_cast h.trans (by simpa [d, T, pow_mul, -Finset.mem_map] using Nat.pow_le_pow_left base j)
  have div : (d i : ℝ) < card (ι i) * ((d i / card (ι i) : ℕ) + 1) := mod_cast Nat.lt_mul_div_succ _ Fintype.card_pos
  have p := τ.N_pos i
  rw [full, rk_top, Nat.card_unique, Nat.cast_one, one_mul, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    le_div_iff₀ (big.trans_lt' (by positivity))]
  rw [← le_inv_mul_iff₀ (by positivity)] at big
  change (1 - (τ.N i : ℝ)⁻¹) * _ ≤ _; linarith

end Maass.Legs.Exact
