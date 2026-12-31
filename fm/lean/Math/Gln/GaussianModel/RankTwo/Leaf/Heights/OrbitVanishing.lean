import Gln.GaussianModel.RankTwo.Leaf.Heights.DirectImageRank
import Gln.GaussianModel.RankTwo.Leaf.Heights.GeneralConstants

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators

variable {τ : Scale} {F : Lin} [Tensor F] {ι : Type} [Finite ι] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {A : Pt → F.Sub Unit} {v : ℕ} {M c c' η : ℝ}

variable (𝓕) in
structure Base where
  d : ℕ
  T : Pt → F.Sub Unit
  label : IsLabel 𝓕 d (1 / d / d) T
  sites : Set Site
  countable : sites.Countable
  disjoint : Disjoint 𝒜.sites sites
  on (z) : On sites (T z)

namespace Base

theorem exists_seq {p : Finset Qbar → Qbar → Prop} (h : ∀ s, ∃ x ∉ s, p s x) : ∃ α : ℕ ↪ Qbar, ∀ j, p ((range j).map α) (α j) := by
  classical
  choose f n h using h
  let s (j : ℕ) : Finset Qbar := j.rec ∅ fun _ s => insert (f s) s
  have e j : (range j).image (fun j => f (s j)) = s j := by induction j <;> simp_all [range_add_one, s]
  exact ⟨⟨fun j => f (s j), .of_lt_imp_ne fun i j l c => n (s j) ((e j).le (mem_image.2 ⟨i, by simpa, c⟩))⟩, fun j => by simpa [map_eq_image, e] using h (s j)⟩

theorem exists_seq_eq {Z s : Finset Qbar} (d : Disjoint Z s) : ∃ α : ℕ ↪ Qbar, (∀ j, α j ∉ Z) ∧ (range #s).map α = s := by
  classical
  obtain ⟨α, h⟩ := exists_seq (p := fun t x => x ∉ Z ∧ (s ⊆ t ∨ x ∈ s)) fun t => by
    by_cases l : s ⊆ t
    exacts [by simpa [l] using (t ∪ Z).exists_notMem, (not_subset.1 l).imp fun x h => ⟨h.2, disjoint_right.1 d h.1, .inr h.1⟩]
  refine ⟨α, fun j => (h j).1, ?_⟩
  by_cases l : s ⊆ (range #s).map α
  · exact (eq_of_subset_of_card_le l (by simp)).symm
  · exact eq_of_subset_of_card_le (forall_mem_map.2 fun j m => (h j).2.resolve_left fun h => l (h.trans (by simpa using (mem_range.1 m).le))) (by simp)

theorem exists_off [LabelClaim] [Complete F] [IsRich F] (𝓕 : Functions 𝒜) (n : ℕ) {S : Set Site} (c : S.Countable) : ∃ b : Base 𝓕, n ≤ b.d ∧ Disjoint S b.sites :=
  let ⟨T, h, R, r, d, o⟩ := exists_label 𝓕 (δ := 1 / (n + 1 : ℕ) / (n + 1 : ℕ)) n.succ_pos (by positivity) (𝒜.countable.union c)
  ⟨⟨_, T, h, R, r, (Set.disjoint_union_left.1 d).1, o⟩, n.le_succ, (Set.disjoint_union_left.1 d).2⟩

variable (𝓕) in
def fine : Filter (Base 𝓕) := atTop.comap d

theorem tendsto_fine : Tendsto (fun b : Base 𝓕 => (1 / b.d : ℝ)) (fine 𝓕) (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_comap

section
variable (b : Base 𝓕)

theorem one_le : (1 : ℝ) ≤ b.d := Nat.one_le_cast.2 b.label.pos
theorem pos : (0 : ℝ) < b.d := one_pos.trans_le b.one_le

def Off (A : Pt → F.Sub ι) : Prop := ∀ z, On (𝒜.sites ∪ b.sites)ᶜ (A z)

def image (A : Pt → F.Sub ι) (x : Qbar) : F.Sub ι := direct b.d b.T A (0, x)

def kernel (A : Pt → F.Sub Unit) (v : ℕ) (ε : ℝ) (z : Pt) : F.Sub (Fin v) := 𝒜.zeros v z.2 ε ⊔ (A z ⊔ b.T z).pow _

theorem fn_kernel (a : 𝓕.Fn A) {ε} (p : 0 < ε) : 𝓕.Fn (b.kernel A v ε) := .sup (.zeros v p) (a.sup b.label.fn).pow
theorem off (z) : On 𝒜.sitesᶜ (b.T z) := On.compl (b.on z) b.disjoint

variable {b} {A : Pt → F.Sub ι} (o : b.Off A)
include o

theorem Off.line (z) : On 𝒜.sitesᶜ (A z) := On.mono (o z) (by simp)
theorem Off.label (z) : On b.sitesᶜ (A z) := On.mono (o z) (by simp)
theorem Off.indep (z w) : Indep (A z) (b.T w) := (On.indep_compl (b.on w) (o.label z)).symm
theorem Off.image (x) : On 𝒜.sitesᶜ (b.image A x) := on_direct o.line b.off _

end

theorem invariant (a : 𝓕.Fn A) (p : 0 < η) : ∀ᶠ b in fine 𝓕, b.Off A →
    ∀ᶠ z in generic, ∀ w : Pt, w.2 = z.2 → exc (direct b.d b.T A z) (A w ⊔ b.T w) ≤ η / b.d := by
  obtain ⟨ζ, q, small⟩ := exists_pos_mul_lt p (1 + 2 * overlap : ℝ)
  filter_upwards [tendsto_comap.eventually (a.eventually_arc q), tendsto_fine.eventually_le_const q] with b c l o
  refine (b.label.excess_directImage_sup_le o.indep c).mono fun z h w e => le_trans (b := (1 / b.d + overlap * ζ * (1 + 1 / b.d)) / b.d) ?_ ?_
  · convert h (w - z) (by simp [e]) using 1
    exacts [by simp, by simp; ring]
  · gcongr; linarith [mul_le_mul_of_nonneg_left (div_le_self zero_le_one b.one_le) (show 0 ≤ overlap * ζ by positivity)]

theorem le_expect_spot {g : Angle → ℝ} {d n : ℕ} (p : 0 < d) (q : 0 < n) (l : ∀ θ φ, ‖φ‖ ≤ Angle.mesh n → g (θ + φ) ≤ g θ + η)
    (h : ∀ θ, c ≤ ∑ i ∈ range d, g (θ + Angle.spot d i)) : c / d - η ≤ 𝔼 r ∈ range n, g (Angle.spot n r) := by
  have one (ψ) : ∑ r ∈ range n, g (Angle.spot n r + ψ) ≤ ∑ r ∈ range n, g (Angle.spot n r) + n * η := by
    obtain ⟨k, -, φ, m, rfl⟩ := Angle.exists_spot q ψ
    simpa [sum_add_distrib, sum_spot_add, ← add_assoc, add_comm _ (Angle.spot n k)] using sum_le_sum (s := range n) fun r _ => l (Angle.spot n k + Angle.spot n r) φ m
  have := (sum_le_sum (s := range n) fun r _ => h (Angle.spot n r)).trans (sum_comm.trans_le (sum_le_sum fun i _ => one _))
  simp only [sum_const, card_range, nsmul_eq_mul, expect_eq_sum_div_card] at this ⊢
  field_simp; linarith

theorem excess_zeros_sup_pow_le_mul {X Y : F.Sub Unit} (o : On 𝒜.sitesᶜ X) (o' : On 𝒜.sitesᶜ Y) {ε} (p : 0 ≤ ε) (x) :
    exc (𝒜.zeros v x ε ⊔ X.pow _) (𝒜.zeros v x ε ⊔ Y.pow _) ≤ ε * exc X Y := by
  refine (excess_sup_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 le_sup_left, zero_add, ← top_inf_eq (X.pow _), excess_inf_pow_sup_pow (Class.top _) (𝒜.on_zeros ..) o o']
  refine mul_le_mul_of_nonneg_right ?_ (exc_nonneg ..)
  obtain l | l := le_total ε v
  exacts [by simp [excess_of_ge₂ le_top, 𝒜.rk_zeros p l], (excess_le_rk₂ ⊤ (𝒜.zeros v x ε)).trans (l.trans' (by simp))]

theorem finsetInf_zeros_sup {X : ℕ → F.Sub Unit} {x ε} (o : ∀ i, On 𝒜.sitesᶜ (X i)) (s : Finset ℕ) :
    (s.inf fun i => 𝒜.zeros v x ε ⊔ (X i).pow _) ≤ 𝒜.zeros v x ε ⊔ (s.inf X).pow _ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    grw [inf_cons, inf_cons, ih]
    simpa only [top_inf_eq, pow_top, inf_top_eq] using (isProduct_inf_pow.flip.layer_inf (b := ⊤) Indep.top_left (On.indep_compl (𝒜.on_zeros v _ ε) (o _))
      Indep.top_left (On.indep_compl (𝒜.on_zeros v _ ε) (Class.finsetInf _ fun _ _ => o _)) le_top).ge

variable (𝓕 A v M c) in
def Thin : Prop := ∀ᶠ b in fine 𝓕, b.Off A → 𝒜.Bounded (fun z => A z ⊔ b.T z) v M (c / b.d)

variable (𝓕 A v M c) in
def DirectImageSectionBound : Prop := ∀ᶠ b in fine 𝓕, b.Off A → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Z : Finset Qbar, ∀ s, Disjoint Z s → #s * ε ≤ M → exc ⊤ (𝒜.relations v ε s (b.image A)) ≤ c

theorem thin_of_bounded (h : ∀ b B, 𝓕.Size b B → 𝒜.Factors A B → 𝒜.Bounded (fun z => A z ⊔ B z) v M (corank B * c + b)) (l : c < c') : Thin 𝓕 A v M c' := by
  filter_upwards [(tendsto_fine.mul_const (|c| + 1)).eventually_le_const (u := c' - c) (by simpa)] with b l o η p
  have : corank b.T * c + 1 / b.d / b.d ≤ c' / b.d := by
    linear_combination (le_abs_self _).trans ((abs_mul _ c).trans_le (mul_le_mul_of_nonneg_right b.label.corank_near (abs_nonneg c))) +
      div_le_div_of_nonneg_right l b.pos.le
  refine (h _ _ b.label.size ⟨_, _, by sites, by sites [b.disjoint], o, b.on⟩ η p).mono fun d h => h.mono fun ε ⟨Z, h⟩ => ⟨Z, fun k α Γ m i n a => ?_⟩
  linarith [h k α Γ m i n a]

theorem thin_of_size {n} (h : 𝓕.Size n A) (l : v * corank A + n < c) : Thin 𝓕 A v M c := thin_of_bounded (fun _ _ k f => 𝓕.bounded h k f v M) l

namespace Thin
variable (h : Thin 𝓕 A v M c) (a : 𝓕.Fn A)
include h a

theorem chain (l : c < c') : ∀ᶠ b in fine 𝓕, b.Off A → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Z : Finset Qbar, ∀ (k : ℕ) (α : ℕ ↪ Qbar) (f : ℕ → ℝ), k * ε ≤ M → (∀ j, α j ∉ Z) →
    (∀ j < k, ∀ θ, f j ≤ ∑ i ∈ range b.d, exc (𝒜.relations v ε ((range j).map α) (b.image A)) (b.kernel A v ε ((θ, α j) + arc b.d i))) →
      ∑ j ∈ range k, f j ≤ c' := by
  classical
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (2 * M + 1)
  filter_upwards [h, invariant a p] with b h inv o
  have pos := b.pos
  obtain ⟨n, n0, slow, h⟩ := ((eventually_gt_atTop 0).and (((a.sup b.label.fn).eventually_arc (div_pos p pos) 1).and (h o _ (div_pos p pos)))).exists
  obtain ⟨Z', inv⟩ := eventually_generic_iff.1 ((inv o).and slow)
  filter_upwards [h, eventually_mem_nhdsWithin] with ε ⟨Z, h⟩ (e : 0 < ε)
  refine ⟨Z ∪ Z', fun k α f m out le => ?_⟩
  simp only [mem_union, not_or] at out
  specialize h k α (fun j => 𝒜.relations v ε ((range j).map α) (b.image A)) m α.injective (fun j => (out j).1) fun _ _ l => inf_mono (by simpa)
  replace h := (sum_le_sum (f := fun j => f j / b.d - ε * (η / b.d) - ε * (η / b.d)) fun j m => ?_).trans h
  · simp only [← mul_div_assoc, ← sub_div, ← sum_div, ← add_div, div_le_div_iff_of_pos_right pos] at h
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h
    nlinarith
  refine le_trans ?_ (expect_le_expect (f := fun i : ℕ =>
    exc (𝒜.relations v ε ((range j).map α) (b.image A)) (b.kernel A v ε (Angle.spot n i, α j)) - ε * (η / b.d)) fun i _ => ?_)
  · rw [expect_sub_distrib, expect_const (by simp [n0.ne'])]
    gcongr ?_ - _
    refine le_expect_spot (g := fun θ => exc _ (b.kernel A v ε (θ, α j))) b.label.pos n0 (fun θ φ l => (excess_triangle₄ ..).trans (add_le_add le_rfl ?_))
      (by simpa [arc] using le j (mem_range.1 m))
    refine (excess_zeros_sup_pow_le_mul (Class.sup _ (o.line _) (b.off _)) (Class.sup _ (o.line _) (b.off _)) e.le (α j)).trans ?_
    grw [excess_le_dist₂, dist_comm, ← (inv _ (out j).2 θ).2 φ (by simpa)]; simp
  · refine sub_le_iff_le_add.2 ((excess_triangle₄ ..).trans (add_le_add le_rfl ?_))
    have := (excess_zeros_sup_pow_le_mul (v := v) (o.image (α j)) (Class.sup _ (o.line _) (b.off _)) e.le (α j)).trans
      (mul_le_mul_of_nonneg_left ((inv _ (out j).2 0).1 (Angle.spot n i, α j) rfl) e.le)
    refine (excess_sup_le₂ ..).trans ((add_le_add ((excess_mono₃ (sup_le ?_ le_sup_left) le_rfl).trans this) (excess_eq_zero₂.2 le_sup_right).le).trans (by simp))
    exact inf_le (by simp)

theorem directImageSectionBound_of_lt (l : c < c') : DirectImageSectionBound 𝓕 A v M c' := by
  classical
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (M + 1)
  filter_upwards [h.chain a (lt_add_of_pos_right c p), invariant a p] with b h inv o
  obtain ⟨Z', inv⟩ := eventually_generic_iff.1 (inv o)
  filter_upwards [h o, eventually_mem_nhdsWithin] with ε ⟨Z, h⟩ (e : 0 < ε)
  refine ⟨Z ∪ Z', fun s d m => ?_⟩
  obtain ⟨α, out, eq⟩ := exists_seq_eq d
  simp only [mem_union, not_or] at out
  let r j := exc ⊤ (𝒜.relations v ε ((range j).map α) (b.image A))
  specialize h _ α (fun j => r (j + 1) - r j - ε * η) m (fun j => (out j).1) fun j _ θ => by
    have : 𝒜.relations v ε ((range (j + 1)).map α) (b.image A) =
      𝒜.relations v ε ((range j).map α) (b.image A) ⊓ (𝒜.zeros v (α j) ε ⊔ (b.image A (α j)).pow _) := by simp [Line.relations, range_add_one, inf_comm]
    simp only [r, this, excess_inf_eq_add, add_sub_cancel_left, top_inf_eq]
    refine sub_le_iff_le_add.2 ((excess_triangle₄ _ (𝒜.zeros v (α j) ε ⊔ (direct b.d b.T A (θ, α j)).pow _) _).trans (add_le_add
      ((excess_mono₃ le_rfl ?_).trans (excess_finsetInf_le_sum₅ ..)) ((excess_zeros_sup_pow_le_mul (on_direct o.line b.off _) (o.image _) e.le _).trans ?_)))
    · simp only [direct, kernel, Prod.snd_add, arc_snd, add_zero, pow_unit]
      exact finsetInf_zeros_sup (fun i : ℕ => Class.sup _ (o.line ((θ, α j) + arc b.d i)) (b.off ((θ, α j) + arc b.d i))) (range b.d)
    · gcongr
      exact (excess_finsetInf_le_sum₅ ..).trans ((sum_le_card_nsmul _ _ (η / b.d) fun i _ => by simpa using inv _ (out j).2 θ _ (by simp)).trans
        (by simp [mul_div_cancel₀ _ b.pos.ne']))
  rw [sum_sub_distrib, sum_range_sub, show r 0 = 0 by simp [r, Line.relations]] at h
  simp only [r, eq, sum_const, card_range, nsmul_eq_mul] at h
  nlinarith

theorem exists_small {σ} (p : 0 < σ) (q : 0 < M) (l : c < σ * M / 4) : ∀ᶠ b in fine 𝓕, b.Off A → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : Finset Qbar,
    ∃ s, Disjoint Z s ∧ #s * ε ≤ M ∧ ∀ᶠ z in generic, exc (𝒜.relations v ε s (b.image A)) (b.kernel A v ε z) ≤ σ * (ε / b.d) := by
  filter_upwards [h.chain a l] with b h o
  filter_upwards [h o, Ioo_mem_nhdsGT (half_pos q)] with ε ⟨Z', h⟩ ⟨e, e'⟩ Z
  have pos := b.pos
  by_contra! n
  obtain ⟨α, k⟩ := exists_seq (p := fun s x => x ∉ Z ∧ x ∉ Z' ∧
      (Disjoint Z s → #s * ε ≤ M → ∀ θ, σ * (ε / b.d) / 2 ≤ exc (𝒜.relations v ε s (b.image A)) (b.kernel A v ε (θ, x)))) fun s =>
    (s.eventually_cofinite_notMem.and <| Z.eventually_cofinite_notMem.and <| Z'.eventually_cofinite_notMem.and <| by
      simp only [eventually_imp_distrib_left]
      have t := (Functions.Fn.const (𝒜.relations v ε s (b.image A))).tendsto_excess₂ (b.fn_kernel a e)
      exact fun d m => eventually_generic.1 (t.eventually_const_le ((half_lt_self (by positivity)).trans_le
        (ge_of_tendsto_of_frequently t ((n s d m).mono fun _ => le_of_lt))))).exists
  have m := (le_div_iff₀ e).1 (Nat.floor_le (div_pos q e).le)
  specialize h _ α (fun _ => σ * ε / 2) m (fun j => (k j).2.1) fun j l θ => le_trans (by simp; field_simp; rfl) (card_nsmul_le_sum _ _ (σ * (ε / b.d) / 2)
    fun i _ => by simpa [arc] using (k j).2.2 (disjoint_right.2 (forall_mem_map.2 fun j _ => (k j).1)) (le_trans (by gcongr; simpa using l.le) m) _)
  simp only [sum_const, card_range, nsmul_eq_mul] at h
  nlinarith [(div_lt_iff₀ e).1 (Nat.lt_floor_add_one (M / ε))]

end Thin
end Base
end RankTwoForms.Leaf
