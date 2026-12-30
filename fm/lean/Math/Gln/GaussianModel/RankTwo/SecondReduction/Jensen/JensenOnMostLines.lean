import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.PolynomialFactors
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.JensenOnLine
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.SlopeClasses

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Lattices Congruence
open Congruence.Rows (Factors Small line)

variable {K : Lin} [Tensor K] [ValuedField K] {p : RayPrime} {𝒰 : Ultrafilter ℝ} {𝓕 : ℝ → (Fld → K.Sub Unit) → Prop} {T : Set Site}
  {jets : G → K.Mod Unit → K.Mod Unit → ℝ} {r D l ϵ : ℝ} {R : Fld → K.Sub Unit}

variable (p) in
structure Spread (β : G → ℝ) (ρ : ℝ) (Λ : Lattices.Lat) (A : Finset G) (μ : G → ℝ) : Prop where
  good : ∀ g ∈ A, g ∈ line ρ Λ ∧ Affine p g ∧ β g < 1
  nonneg : ∀ g ∈ A, 0 ≤ μ g
  le : ∀ g ∈ A, μ g ≤ 4 / #(line ρ Λ)
  sum : ∑ g ∈ A, μ g = 1

variable (p) in
def Oscillation (A A' : Finset G) (μ μ' : G → ℝ) (Ω : ℝ) : Prop := ∃ (k : ℕ) (ω : ℕ → ℝ), ∑ i ∈ range k, ω i + 16 / p ^ (k + 1) ≤ Ω ∧
  ∀ i < k, ∃ x, ∀ c, p.abv c ≤ 1 → ∑ g ∈ A' with Cong p i c (Rows.slope g), μ' g - ∑ g ∈ A with Cong p i c (Rows.slope g), μ g - x ∈ Set.Icc 0 (ω i)


theorem filter_subset_disc {ρ Λ} {A : Finset G} (h : ∀ g ∈ A, g ∈ line ρ Λ ∧ Affine p g) (i c) : {g ∈ A | Cong p i c (Rows.slope g)} ⊆ Rows.disc p (i + 1) ρ Λ c :=
  fun g m => have ⟨m, k⟩ := mem_filter.1 m; mem_filter.2 ⟨(h g m).1, (h g m).2, cong_iff.1 k.symm⟩

variable (p) in
theorem eventually_card_le (i : ℕ) (s : ℝ) : ∀ᶠ ρ in atTop, ∀ Λ, altitude Λ ≤ s → ∀ c, p.abv c ≤ 1 → #(Rows.disc p i ρ Λ c) ≤ (#(line ρ Λ) / p ^ i : ℝ) := by
  have p0 : (0 : ℝ) < p := mod_cast p.2.pos
  filter_upwards [Rows.eventually_card_disc p i s (ε := 1 / (p + 1) / p ^ i) (by positivity), Rows.eventually_card_line s 1] with ρ h one Λ alt c int
  have := (abs_le.1 (h Λ alt c int)).2
  rwa [sub_le_iff_le_add', ← add_div, ← add_div, div_self (by positivity), div_le_iff₀' (one_pos.trans_le (one Λ alt)), mul_one_div] at this

theorem Oscillation.exists_le {A A' μ μ' Ω j} (h : Oscillation p A A' μ μ' Ω)
    (b : ∀ i < j, ∀ c, p.abv c ≤ 1 → ∑ g ∈ A with Cong p i c (Rows.slope g), μ g ∈ Set.Icc (0 : ℝ) (4 / p ^ (i + 1)))
    (b' : ∀ i < j, ∀ c, p.abv c ≤ 1 → ∑ g ∈ A' with Cong p i c (Rows.slope g), μ' g ∈ Set.Icc (0 : ℝ) (4 / p ^ (i + 1))) :
    ∃ x, ∀ c, p.abv c ≤ 1 → ∑ g ∈ A', μ' g * close p j c (Rows.slope g) - ∑ g ∈ A, μ g * close p j c (Rows.slope g) - x ∈ Set.Icc 0 Ω := by
  obtain ⟨k, ω, le, h⟩ := h
  have two : (2 : ℝ) ≤ p := mod_cast p.2.two_le
  have all (i) (m : i ∈ range j) : ∃ x, ∀ c, p.abv c ≤ 1 → ∑ g ∈ A' with Cong p i c (Rows.slope g), μ' g - ∑ g ∈ A with Cong p i c (Rows.slope g), μ g - x ∈
      Set.Icc 0 (if i < k then ω i else 2 * (4 / p ^ (i + 1))) := by
    split; exact h i ‹_›
    refine ⟨-(4 / p ^ (i + 1)), fun c int => ?_⟩
    obtain ⟨_, _⟩ := b i (mem_range.1 m) c int; obtain ⟨_, _⟩ := b' i (mem_range.1 m) c int
    constructor <;> linarith
  choose! x all using all
  refine ⟨∑ i ∈ range j, x i, fun c int => ?_⟩
  simp only [close, mul_sum, mul_boole, sum_comm (t := range j)]; simp only [← sum_filter, ← sum_sub_distrib]
  refine ⟨sum_nonneg fun i m => (all i m c int).1, (sum_le_sum fun i m => (all i m c int).2).trans ?_⟩
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (j.le_add_left k)) fun i _ _ => ?_).trans (le_trans ?_ le)
  · split; exacts [let ⟨_, h⟩ := h i ‹_›; (h c int).1.trans (h c int).2, by positivity]
  rw [sum_range_add, sum_ite_of_true (by simp), sum_ite_of_false (by simp), add_le_add_iff_left]
  calc _ = ∑ i ∈ range j, (8 / p ^ (k + 1) * (1 / p) ^ i : ℝ) := sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i ∈ range j, (8 / p ^ (k + 1) * (1 / 2) ^ i : ℝ) := by gcongr
    _ ≤ _ := by grw [← mul_sum, sum_geometric_two_le]; apply le_of_eq; ring

theorem exists_weight {A B : Finset G} {μ : G → ℝ} (s : A ⊆ B) (h : ∀ g ∈ A, 0 ≤ μ g) : ∃ w : Weight B, ∀ f : G → ℝ, (w fun z => f z) = ∑ g ∈ A, μ g * f g :=
  ⟨(Weight.ofFinset A.attach (μ ·) fun g _ => h g g.2).map fun g => ⟨g, s g.2⟩, fun f => by simpa using sum_attach A fun g => μ g * f g⟩

set_option maxHeartbeats 400000 in
theorem Bezout.jensen (b : Bezout p 𝒰 𝓕 T jets r D) (cT : T.Countable) (r0 : 0 < r) (rank : ∀ δ > 0, ∀ᶠ ρ in 𝒰, Small ρ δ fun g => |jets g (ball 0) (ball 1) - r|)
    (h : Proper 𝓕) (f : Factors 𝓕 l R) {W : ℝ} (W0 : 0 ≤ W) (s : ℝ) (pos : 0 < ϵ) :
    ∃ (S : Set Site) (d : Lattices.Lat → ℝ) (β : G → ℝ) (ρ₀ : ℝ), S.Countable ∧ Disjoint T S ∧ (∀ᶠ ρ in 𝒰, Small ρ D (d ·) ∧ Small ρ ϵ β) ∧
      ∀ {ρ ρ' Λ A A' μ μ' w H Ω M M'} (π), ρ₀ ≤ ρ → ρ₀ ≤ ρ' → altitude Λ ≤ s → d Λ ∈ Set.Icc 0 W → Spread p β ρ Λ A μ → Spread p β ρ' Λ A' μ' →
        Oscillation p A A' μ μ' Ω → Ω ≤ 1 → (∀ a, On (S ∪ T)ᶜ (perm π (R a))) → w ∈ Set.Icc 0 W → 0 ≤ H → Family p 2 S w Rows.slope M → Family p 2 S w Rows.slope M' →
        (∀ g, g ∈ A ∨ g ∈ A' → M g ≋ ball 0 ∧ M' g ∈ Set.Icc (twist H (M g)) (M g)) →
        ∑ g ∈ A', μ' g * jets g (M g) (M' g ⊔ sub (perm π (R (Rows.slope g)))) - ∑ g ∈ A, μ g * jets g (M g) (M' g ⊔ sub (perm π (R (Rows.slope g)))) ≤
          r * (1 - rk (R 0)) * ((d Λ + l + w) * Ω + ϵ * (1 + H)) := by
  classical
  obtain ⟨l0, ϱ, cont, ϱ0, eq, costs⟩ := cost_exists_factor_bounds p T jets h f
  obtain ⟨v, b, large, large'⟩ := (b.and_eventually ((eventually_ge_atTop (l + W + 2)).and (eventually_ge_atTop (l + W + 1 + (2 * W + l + 1) / (ϵ / 2))))).exists
  obtain ⟨δ, ⟨δ0, δ1⟩, tiny⟩ := Filter.Eventually.and (Ioc_mem_nhdsGT one_pos) (nhdsWithin_le_nhds
    (((continuous_mul_const (16 * (v - l) + 2 * (W + l) + 3)).tendsto 0).eventually_le_const (u := ϵ / 2) (by simpa))) |>.exists
  obtain ⟨ε, ⟨E, d, β, small, bound⟩, ⟨J, main⟩, ε0 : 0 < ε, near, twice⟩ := (b (δ * r * ϵ / 3) (by positivity)).and_eventually
    ((eventually_jensen (p := p) 4 (v := v - l) (W := W) (by linarith) ⟨δ0, δ1⟩).and (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
      (((Continuous.tendsto (f := fun ε => |ϱ ε - ϱ 0| * (v + W)) (by fun_prop) 0).eventually_le_const (u := ϱ 0 * δ) (by simp; positivity)).and
        ((cont.tendsto 0).eventually_le_const (u := 2 * ϱ 0) (by linarith)))))) |>.exists
  obtain ⟨ρ₀, even⟩ := ((range (J + 2)).eventually_all.2 fun i _ => eventually_card_le p i s).exists_forall_of_atTop
  refine ⟨E.sites, d, fun g => (δ * r)⁻¹ * (|jets g (ball 0) (ball 1) - r| + 2 * β g), ρ₀, E.countable, E.disjoint, ?_, ?_⟩
  · filter_upwards [small, rank (δ * r * ϵ / 3) (by positivity)] with ρ a b
    exact ⟨a.1, ((b.add (a.2.const_mul zero_le_two)).const_mul (by positivity)).mono (le_of_eq (by field))⟩
  intro ρ ρ' Λ A A' μ μ' w H Ω M M' π big big' alt ⟨d0, dW⟩ sp sp' osc Ω1 off wW H0 fam fam' mem
  have good (g) (m : g ∈ A ∪ A') : ↑g = Λ ∧ Affine p g ∧ |jets g (ball 0) (ball 1) - r| + 2 * β g < δ * r := by
    rw [← inv_mul_lt_one₀ (by positivity)]
    exact (mem_union.1 m).elim (fun m => (sp.good g m).imp_left (Rows.mem_line.1 · |>.2)) fun m => (sp'.good g m).imp_left (Rows.mem_line.1 · |>.2)
  have β0 := small.exists.choose_spec.2.nonneg
  have int (g : ↥(A ∪ A')) := Rows.padicNorm_slope p (good g g.2).2.1
  have u0 := E.pos
  have onLine : OnLine p E.sites ε (v - l) (d Λ + l + δ) δ (E.unit * r * ϱ 0) E.C (fun g : ↥(A ∪ A') => Rows.slope g) fun g => E.Z g ⊔ perm π (R (Rows.slope g)) := by
    refine ⟨by positivity, int, E.lies, E.lattice, fun g => ?_, _, _, E.interpolates (by linarith), E.on_V, fun g => le_sup_of_le_left (E.le (good g g.2).2.1), fun B inj => ?_⟩
    · obtain ⟨-, aff, lt⟩ := good g g.2
      have e := E.len_eq (M := ball 0) (M' := ball 1) aff (by simp) (by simp) (by simp)
      rw [ball_mul_eq, ball_mul_eq, twist_zero, len_twist_sup E.lattice zero_le_one, excess_of_ge₂ le_top] at e
      rw [excess_of_ge₂ le_top, (On.indep_compl (E.on_Z aff) (off _)).rk_sup]; simp only [rk_top, Nat.card_unique, Nat.cast_one, one_mul, Emb.rk_eq, eq] at e ⊢
      calc _ = |ε * E.unit * ϱ 0 * (jets g (ball 0) (ball 1) - r)| := by rw [e]; ring_nf
        _ ≤ _ := by rw [abs_mul, abs_of_pos (by positivity)]; linear_combination ε * E.unit * ϱ 0 * (lt + 2 * β0 g)
    have good' (g) (m : g ∈ B.image Subtype.val) := good g (by grind)
    have a := (costs E _ π (E.countable.union cT) Set.subset_union_left off)
    have c := a.2 (v - l) (B.image Subtype.val) Rows.slope E.Z (by linarith) (by simp) fun g m => ⟨E.on_Z (good' g m).2.1, E.le (good' g m).2.1⟩
    have ϱε := a.1
    grw [sub_add_cancel, bound Λ (B.image Subtype.val) (fun g m => ⟨(good' g m).1, (good' g m).2.1⟩) (by rw [coe_image]; exact .image_of_comp inj), inf_image,
      sum_le_card_nsmul _ _ (δ * r / 2) fun g m => by linarith [(good' g m).2.2, abs_nonneg (jets g (ball 0) (ball 1) - r)], nsmul_eq_mul, card_image_le] at c
    have : (ϱ ε - ϱ 0) * (v + d Λ) ≤ ϱ 0 * δ := (mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)).trans near
    exact c.trans (by linear_combination E.unit * r * this + E.unit * ε * #B * δ * r / 2 * twice)
  obtain ⟨ν, e⟩ := exists_weight (B := A ∪ A') subset_union_left sp.nonneg
  obtain ⟨ν', e'⟩ := exists_weight (B := A ∪ A') subset_union_right sp'.nonneg
  have : ν.IsMean := ⟨(e fun _ => 1).trans (by simpa using sp.sum)⟩
  have : ν'.IsMean := ⟨(e' fun _ => 1).trans (by simpa using sp'.sum)⟩
  have p1 : (1 : ℝ) ≤ p := mod_cast p.2.one_le
  have cls {ρ A μ β} (big : ρ₀ ≤ ρ) (sp : Spread p β ρ Λ A μ) (i) (le : i ≤ J) (c) (int : p.abv c ≤ 1) :
      ∑ g ∈ A with Cong p i c (Rows.slope g), μ g ∈ Set.Icc (0 : ℝ) (4 / p ^ (i + 1)) := by
    refine ⟨sum_nonneg fun g m => sp.nonneg g (mem_filter.1 m).1, ?_⟩
    grw [sum_le_card_nsmul _ _ _ fun g m => sp.le g (mem_filter.1 m).1, nsmul_eq_mul, filter_subset_disc fun g m => (sp.good g m).imp_right (·.1),
      even ρ big _ (by grind) Λ alt c int, div_mul_comm, div_right_comm, div_mul_comm, div_self_le_one, one_mul]
  have pull {M} (f : Family (K := K) p 2 E.sites w Rows.slope M) : Family p 2 E.sites w (fun g : ↥(A ∪ A') => Rows.slope g) (M ·) := by
    induction f with | base u l => exact .base u l | sup _ _ a b => exact a.sup b
  have main := main ν ν' onLine (by positivity) wW H0 (pull fam) (pull fam') (fun g => (mem g (mem_union.1 g.2)).1) (fun g => (mem g (mem_union.1 g.2)).2)
    (fun j le w m z => by
      refine le_trans (b := (4 : ℝ) / p ^ (j + 1)) ?_ (by gcongr; simp)
      rw [← mul_one (w.prob _), ← Weight.ite_const]
      obtain rfl | rfl : w = ν ∨ w = ν' := by simpa using m
      · exact (e fun g => if Cong p j (Rows.slope z) (Rows.slope g) then 1 else 0).trans_le (by simpa [sum_filter] using (cls big sp j le _ (int z)).2)
      · exact (e' fun g => if Cong p j (Rows.slope z) (Rows.slope g) then 1 else 0).trans_le (by simpa [sum_filter] using (cls big' sp' j le _ (int z)).2))
    fun j le => (osc.exists_le (j := j) (fun i _ => cls big sp i (by omega)) fun i _ => cls big' sp' i (by omega)).imp fun x h z => by
      rw [potential, potential, e fun g => close p j _ (Rows.slope g), e' fun g => close p j _ (Rows.slope g)]; exact h _ (int z)
  have val (g : ↥(A ∪ A')) : len (M g • E.C) (M' g • E.C ⊔ sub (E.Z g ⊔ perm π (R (Rows.slope g)))) = ε * E.unit * jets g (M g) (M' g ⊔ sub (perm π (R (Rows.slope g)))) := by
    have o := lies_sub.2 (On.mono (off (Rows.slope g)) (Set.compl_subset_compl.2 Set.subset_union_left))
    rw [← E.len_eq (good g g.2).2.1 (fam.lies _) (Class.sup _ (fam'.lies _) o) (.trans_le ⟨H, (mem g (mem_union.1 g.2)).2.1⟩ le_sup_left),
      sup_mul_eq (Apart.symm ⟨_, E.lies, fam'.lies _⟩) (Apart.symm ⟨_, E.lies, o⟩), sub_mul_eq, E.lattice.span_eq, span_ball, inf_top_eq, Hom.map_sup, sup_assoc, sup_comm (sub _)]
    rfl
  simp only [val, Weight.const_mul] at main
  rw [e fun g => jets g (M g) (M' g ⊔ sub (perm π (R (Rows.slope g)))), e' fun g => jets g (M g) (M' g ⊔ sub (perm π (R (Rows.slope g))))] at main
  have e₁ : (d Λ + l + δ + w) / (v - l - W - 1) ≤ ϵ / 2 := by
    rw [div_le_comm₀ (by linarith) (by positivity)]; exact le_trans (b := (2 * W + l + 1) / (ϵ / 2)) (by gcongr ?_ / _; linarith [wW.2]) (by linarith)
  have e₂ : δ * (1 + H + Ω) * (8 * (v - l) + (d Λ + l + δ)) ≤ δ * (2 * (1 + H)) * (8 * (v - l) + (W + l + 1)) := by gcongr <;> linarith
  refine le_of_mul_le_mul_left ?_ (mul_pos ε0 u0)
  rw [eq]; linear_combination main + ε * E.unit * r * ϱ 0 * (H * e₁ + e₂ + δ * Ω1 + (1 + H) * tiny + δ * H0 + pos.le / 2)

end RankTwoForms.Integers.Jensen
