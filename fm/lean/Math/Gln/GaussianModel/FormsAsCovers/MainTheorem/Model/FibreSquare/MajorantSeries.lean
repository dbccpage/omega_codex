import Gln.GaussianModel.FormsAsCovers.Period.Divisors.PlacesOverShtukas
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Main
import Gln.GaussianModel.TensorProducts.FibreProduct.Transfer.Null

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand Grand.Limit Grand.Place FormsAsCovers.Graph Filter Topology GaussianTensorProducts.Product.Transfer
open Chow (of)

variable {E : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {φ ψ : ℕ → E} {G : Val E} {S : Set (Val E)} {D Q Q' : Val E → ℝ}

def Converges (φ : ℕ → E) (G : Val E) : Prop := Summable fun i => |G (φ i)|

def total (φ : ℕ → E) (G : Val E) : ℝ := ∑' i, |G (φ i)|

theorem total_nonneg (φ : ℕ → E) (G) : 0 ≤ total φ G := tsum_nonneg fun _ => abs_nonneg _

def Major (Y : Numbers E m) (d : ℕ) (φ : ℕ → E) : Prop := ∃ Q, IsMajorant Y d Q φ

theorem exists_sizes (h : IsMajorant Y d Q φ) (q : IsPolytope Q') : ∃ N : ℕ → ℝ, 0 ≤ N ∧ Summable N ∧ ∀ i, Below Y d (Q + Q') (fun G => |G (φ i)|) (N i) :=
  let ⟨N, s, b⟩ := h.2
  ⟨(|N ·|), fun _ => abs_nonneg _, s.abs, fun i => ⟨(b i).1, fun p => (((b i).mono h.1 (le_abs_self _)).le p).trans <| mul_le_mul_of_nonneg_left
    (by simpa [Chow.of_add h.1.toric q.toric, add_mul] using num_nonneg' Y q (pow_mem (of_mem_nef p) d)) (abs_nonneg _)⟩⟩

theorem isMajorant_add (h : IsMajorant Y d Q φ) (q : IsPolytope Q') : IsMajorant Y d (Q + Q') φ := ⟨h.1.add q, (exists_sizes h q).imp fun _ => And.right⟩

theorem Major.exists_add : Major Y d φ → Major Y d ψ → ∃ χ, Major Y d χ ∧ ∀ {G}, Converges χ G → Converges φ G ∧ Converges ψ G ∧ total φ G + total ψ G = total χ G
  | ⟨Q, a⟩, ⟨Q', b⟩ => (Period.Over.exists_majorant (isMajorant_add a b.1) (add_comm Q' Q ▸ isMajorant_add b a.1)).imp fun _ h => ⟨⟨_, h.1⟩, fun s =>
    let ⟨_, _, x, y, e⟩ := h.2 _ _ s.hasSum; ⟨x.summable, y.summable, (congrArg₂ _ x.tsum_eq y.tsum_eq).trans e⟩⟩

theorem tail_le {u : ℕ → ℝ} (z : ∀ i, 0 ≤ u i) (x : Summable u) {n : ℕ → ℕ} {T} (y : HasSum (fun k : ℕ × ℕ => u (k.2 + n k.1)) T) {J M : ℕ}
    (le : ∀ j ∈ Finset.range J, n j ≤ M) : J * |∑ i ∈ .range M, u i - ∑' i, u i| ≤ T := by
  have tail (M) : HasSum (fun i => u (i + M)) (∑' i, u i - ∑ i ∈ .range M, u i) := (hasSum_nat_add_iff' M).2 x.hasSum
  have pos (M) := (tail M).nonneg fun _ => z _
  have all : HasSum (fun j => ∑' i, u i - ∑ i ∈ .range (n j), u i) T := y.prod_fiberwise fun j => tail (n j)
  rw [abs_sub_comm, abs_of_nonneg (pos M)]
  simpa using (Finset.card_nsmul_le_sum (.range J) _ (∑' i, u i - ∑ i ∈ .range M, u i) fun j i => sub_le_sub_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le j i)) fun _ _ _ => z _) _).trans (sum_le_hasSum _ (fun _ _ => pos _) all)

theorem Major.exists_weaker (h : Major Y d φ) : ∃ χ, Major Y d χ ∧ (∀ {G}, Converges χ G → total φ G ≤ total χ G) ∧
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ G, Converges χ G → |partialSum φ N G - total φ G| ≤ ε * total χ G := by
  obtain ⟨Q, j⟩ := id h
  obtain ⟨N, z, s, b⟩ := exists_sizes j .zero
  choose n l using fun j : ℕ => ((tendsto_sum_nat_add N).eventually_le_const (u := (1 / 2) ^ j) (by positivity)).exists
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ × ℕ) := ⟨Nat.pairEquiv.symm⟩
  have sum : Summable fun k : ℕ × ℕ => N (k.2 + n k.1) := by
    rw [summable_prod_of_nonneg fun k => by exact z _]; dsimp only
    exact ⟨fun j => (summable_nat_add_iff (f := N) (n j)).2 s, summable_geometric_two.of_nonneg_of_le (fun j => tsum_nonneg fun i => z (i + n j)) l⟩
  obtain ⟨χ, major, k⟩ := h.exists_add (ψ := fun k => φ ((e k).2 + n (e k).1)) ⟨_, j.1.add .zero, _, sum.comp_injective e.injective, fun _ => b _⟩
  refine ⟨χ, major, fun c => (le_add_of_nonneg_right (total_nonneg ..)).trans_eq (k c).2.2, fun ε p => ?_⟩
  obtain ⟨J, big⟩ := exists_lt_nsmul p 1
  filter_upwards [(eventually_all_finset (.range J)).2 fun j _ => eventually_ge_atTop (n j)] with M le G c
  obtain ⟨x, y, eq⟩ := k c
  have : J * |partialSum φ M G - total φ G| ≤ total (fun k => φ ((e k).2 + n (e k).1)) G :=
    tail_le (u := fun i => |G (φ i)|) (fun _ => abs_nonneg _) x (by rw [← e.hasSum_iff]; exact Summable.hasSum y) le
  rw [nsmul_eq_mul] at big
  nlinarith [abs_nonneg (partialSum φ M G - total φ G), total_nonneg φ G]

theorem Major.livesOn : Major Y d φ → m = d + 1 → LivesOn Y S → LivesOn Y {G ∈ S | Converges φ G}
  | ⟨_, j⟩, e, h => (h.summable j e).mono fun _ => .imp_right And.right

variable (φ S) in
def Separable : Prop := ∃ s : Set E, s.Countable ∧ ∀ ψ, ∀ ε > 0, ∃ χ ∈ s, ∀ G ∈ S, |G χ - G ψ| ≤ ε * total φ G

theorem Separable.exists_countable_inequalities (h : Separable φ S) {T : Set (Val E → ℝ)} (t : ∀ D ∈ T, IsToric D) (u := total φ) :
    ∃ C ⊆ T, C.Countable ∧ ∀ G ∈ S, (∀ D ∈ C, D G ≤ u G) → ∀ D ∈ T, D G ≤ u G := by
  obtain ⟨s, count, near⟩ := h
  have := count.to_subtype
  let f (G : S) := (total φ G, u G, fun χ : s => G.1 χ)
  let _ : TopologicalSpace S := .induced f inferInstance
  have : SecondCountableTopology S := TopologicalSpace.secondCountableTopology_induced _ _ f
  have c : Continuous f := continuous_induced_dom
  have cont (ψ) : Continuous fun G : S => G.1 ψ := continuous_of_locally_uniform_approx_of_continuousAt fun G u m => by
    obtain ⟨ε, o, m⟩ := Metric.mem_uniformity_dist.1 m
    obtain ⟨δ, p, l⟩ := exists_pos_mul_lt o (total φ G + 1)
    obtain ⟨χ, i, near⟩ := near ψ δ p
    exact ⟨_, (c.fst.tendsto G).eventually_le_const (lt_add_one _), (·.1 χ), (continuous_pi_iff.1 c.snd.snd ⟨χ, i⟩).continuousAt,
      fun y (k : total φ y ≤ total φ G + 1) => m (by rw [dist_comm, Real.dist_eq]; nlinarith [near y y.2])⟩
  obtain ⟨C, sub, count, e⟩ := TopologicalSpace.isOpen_biUnion_countable T (fun D => {G : S | u G < D G}) fun D m => isOpen_lt c.snd.fst ((t D m).continuous cont)
  refine ⟨C, sub, count, fun G m all D i => not_lt.1 fun lt => ?_⟩
  obtain ⟨x, m, lt⟩ := Set.mem_iUnion₂.1 ((Set.ext_iff.1 e ⟨G, m⟩).2 (Set.mem_biUnion i lt))
  exact (all x m).not_gt lt

theorem exists_toric {P : Type} [Divisors P] {val : P → Val E} {w u : P → ℝ} (h : ∀ {u}, IsConvex u → Measure.IsLimit val w u) {ε : ℝ} (p : 0 < ε) :
    IsDivisor u → ∃ D, IsToric D ∧ ∀ x, |u x - D (val x)| ≤ ε * w x
  | ⟨_, k⟩ => let ⟨_, a, x⟩ := h k.1 _ (half_pos p); let ⟨_, b, y⟩ := h k.convex _ (half_pos p)
    ⟨_, a.toric.sub b.toric, fun p => by have := x p; have := y p; dsimp at *; grind⟩

variable [Module ℝ E]

structure Spread (Y : Numbers E m) (d : ℕ) where
  dim : m = d + 1
  big : ∃ A, IsFree A ∧ 0 < top Y A
  S : Set (Val E)
  φ : ℕ → E
  major : Major Y d φ
  linear {G : Val E} : G ∈ S → ∀ (c : ℝ) ψ, G (c • ψ) = c * G ψ
  bound (ψ : E) : ∃ M, ∀ G ∈ S, |G ψ| ≤ M * total φ G
  lives : LivesOn Y S

namespace Spread
variable (W : Spread Y d)

def weaker : ℕ → E := W.major.exists_weaker.choose

structure Place where
  val : Val E
  mem : val ∈ W.S
  ne_zero : val ≠ 0
  converges : Converges W.weaker val

theorem livesOn_val : LivesOn Y (.range fun p : W.Place => p.val) :=
  (W.lives.summable W.major.exists_weaker.choose_spec.1.choose_spec W.dim).mono fun G m => ⟨⟨G, m.1, m.2.1, m.2.2⟩, rfl⟩

instance : Nonempty W.Place := not_isEmpty_iff.1 fun _ => by
  obtain ⟨_, ⟨H, p, o, rfl⟩, big⟩ := W.big
  have := W.livesOn_val (D := fun _ => H) (fun _ => p.toric) (fun _ => o) antitone_const (by simp) (pow_mem (of_mem_nef p) d)
  exact big.ne' (by simpa [← pow_succ', ← W.dim, top] using this)

theorem le_weaker (p : W.Place) : total W.φ p.val ≤ total W.weaker p.val := W.major.exists_weaker.choose_spec.2.1 p.converges

abbrev divisors : Divisors W.Place := Measure.divisors (val := Place.val) (h := (total W.φ ·.val))
  (fun p => (total_nonneg ..).lt_of_ne' fun z => p.ne_zero (AddMonoidHom.ext fun ψ => by simpa [z] using (W.bound ψ).choose_spec _ p.mem)) W.le_weaker (W.linear ·.mem)
  (fun ε e => let ⟨N, h⟩ := (W.major.exists_weaker.choose_spec.2.2 ε e).exists; ⟨_, isPolytope_partialSum W.φ N, fun p => (abs_sub_comm ..).trans_le (h _ p.converges)⟩)
  fun ψ => (W.bound ψ).imp fun _ h p => h _ p.mem

abbrev model : @Measure.Model E W.Place _ W.divisors m Y d W.major.exists_weaker.choose_spec.1.choose := letI := W.divisors
  ⟨Place.val, (total W.weaker ·.val), W.dim, .rfl, W.le_weaker, (·.1), W.livesOn_val, _, W.major.exists_weaker.choose_spec.1.choose_spec, fun _ _ s => s.tsum_eq.le⟩

@[irreducible] def limits : letI := W.divisors; W.model.Limits := letI := W.divisors; letI : Module ℚ E := .compHom _ (algebraMap ℚ ℝ); Classical.ofNonempty

instance : Meets d W.Place := letI := W.divisors; letI : Module ℚ E := .compHom _ (algebraMap ℚ ℝ); W.limits.meets

theorem computes : Computes Y fun p : W.Place => p.val := letI : Module ℚ E := .compHom _ (algebraMap ℚ ℝ); W.limits.computes

theorem majorant_eq (p : W.Place) : majorant p = total W.φ p.val := rfl

theorem unit (ψ) : (fun p : W.Place => p.val ψ) ∈ units W.Place := ⟨ψ, rfl⟩

theorem convex (h : IsPolytope D) : IsConvex fun p : W.Place => D p.val := W.model.convex h

theorem divisor (h : IsToric D) : IsDivisor fun p : W.Place => D p.val := W.model.divisor h

theorem livesOn (h : ∀ᶠ p in almost W.Place, p.val ∈ S) : LivesOn Y (W.S ∩ S) := letI : Module ℚ E := .compHom _ (algebraMap ℚ ℝ)
  (W.limits.livesOn h).mono (Set.image_subset_iff.2 fun p m => ⟨p.mem, m⟩)

theorem weakly : Tests.Weakly atTop (fun N (p : W.Place) => partialSum W.φ N p.val) majorant := fun ε e =>
  (W.major.exists_weaker.choose_spec.2.2 ε e).mono fun _ h p => h _ p.converges

theorem top_eq (h : IsToric D) : top Y (of D) = Tests.volume (fun p : W.Place => D p.val) * (d + 1).factorial := by
  rw [Tests.volume, div_mul_cancel₀ _ (by positivity)]
  simpa [top, ← W.dim] using (W.computes (j := m) fun _ => h).symm

theorem exists_gap {U V A : Val E → ℝ} (u : IsPolytope U) (v : IsPolytope V) (a : IsPolytope A) {ψ : E} (h : ∀ G ∈ W.S, G ψ ≤ 0 → V G ≤ U G + total W.φ G) {ε : ℝ}
    (pos : 0 < ε) : ∃ k N : ℕ, letI B := U + partialSum W.φ N + k • fun G => max (G ψ) 0; top Y (of (B ⊔ V + A)) < top Y (of (B + A)) + ε := by
  have c : IsConvex ((fun p : W.Place => (U + A) p.val) + majorant) := Divisors.add_mem (W.convex (u.add a)) Divisors.majorant_mem
  obtain ⟨k, lt⟩ := (((Tests.tendsto_volume_sup (W.unit ψ) c (W.convex (v.add a)) fun p l => by
    have := h _ p.mem l; simp only [Pi.add_apply, majorant_eq]; linarith).mul_const ((d + 1).factorial : ℝ)).eventually_lt_const (u := ε) (by simpa)).exists
  have z : IsPolytope (k • fun G : Val E => max (G ψ) 0) := .nsmul (by fun_prop) k
  have b (N) := (u.add (isPolytope_partialSum W.φ N)).add z
  replace c := Divisors.add_mem c (W.convex z)
  have lim : Tests.Weakly atTop (fun N (p : W.Place) => (U + partialSum W.φ N + (k • fun G : Val E => max (G ψ) 0) + A : Val E → ℝ) p.val)
      ((fun p : W.Place => (U + A) p.val) + majorant + k • ((fun p : W.Place => p.val ψ) ⊔ 0)) :=
    fun δ e => (W.weakly δ e).mono fun _ l p => le_of_eq_of_le (congrArg _ (by dsimp; ring)) (l p)
  obtain ⟨N, lt⟩ := ((((((Tests.Weakly.of_eq (.of_forall fun _ => rfl)).sup lim).volume (fun N => Divisors.sup_mem (W.convex (v.add a)) (W.convex ((b N).add a)))
    (Divisors.sup_mem (W.convex (v.add a)) c)).sub (lim.volume (fun N => W.convex ((b N).add a)) c)).mul_const _).eventually_lt_const lt).exists
  refine ⟨k, N, ?_⟩
  rw [W.top_eq (((b N).sup v).add a).toric, W.top_eq ((b N).add a).toric, ← sub_lt_iff_lt_add', ← sub_mul, sup_comm, sup_add]
  exact lt

end Spread
end FormsAsCovers.Summit.Square
