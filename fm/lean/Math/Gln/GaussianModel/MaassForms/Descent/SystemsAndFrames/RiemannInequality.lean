import Gln.GaussianModel.MaassForms.Descent.SystemsAndFrames.SystemKernels

namespace Maass.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Finset

variable {G : HaarGroup} {S : Scene G} {R : Set Site} {w ε η γ t c m M : ℝ} {B W Y Y' : S.Ω.Sub Unit} {ψ : ℕ → Profile G}

theorem van_val (b : Bdl Y) (p : 0 < η) : ∀ᶠ β : Profile G in thin G, ∀ g : G,
    van (S.ord (β.about g)) Y (S.v.val (g • S.x) Y) ≤ η * β.mass ∧ van (S.ord (β.about g)) (S.v.val (g • S.x) Y) Y ≤ η * β.mass := by
  filter_upwards [S.W.distAt_val Y (mul_pos two_pos p)] with β h g
  have r := S.rational.smul g
  have n := S.W.neutral_iff.2 (S.v.const_val r (S.W.field Y))
  have e := Places.mul_distAt_eq (S.W.div_nonneg (β.about (g • S.x))) b n.1
  rw [S.W.divisorDegree_div (r.div β), Divisor.mass_about, (S.v.val _).rk_eq (S.W.field Y)] at e
  rw [van_eq (S.isIdeal _) b, van_eq (S.isIdeal _) n.1, sup_comm _ (Sheaf.sheaf Y), (S.v.val _).rk_eq (S.W.field Y), and_self, S.integral_ord,
    Divisor.mass_about, Scene.ord, Divisor.about_about]
  linarith [mul_le_mul_of_nonneg_left (h _ r) β.mass_nonneg]

theorem exists_cells {p : G → Prop} (h : ∃ᶠ g in farAt G S.x, p g) (b : Bdl Y) (b' : Bdl Y') (pM : 0 < M) (pη : 0 < η) :
    ∃ (n : ℕ) (m : ℝ) (ψ : ℕ → Profile G) (g : ℕ → G), 0 < m ∧ n * m = M ∧ (Pairwise fun i j => Disjoint ((ψ i).about S.x) ((ψ j).about S.x)) ∧
      (∀ j, p (g j)) ∧ (∀ j, (ψ j).mass = m) ∧ (∀ j, van (S.ord (ψ j)) Y (S.v.val (g j • S.x) Y) ≤ η * m) ∧
        ∀ j, van (S.ord (ψ j)) (S.v.val (g j • S.x) Y') Y' ≤ η * m := by
  have t : Tendsto (fun n : ℕ => M / n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_const_div_atTop_nhds_zero_nat M, (eventually_gt_atTop 0).mono fun n q => Set.mem_Ioi.2 (by positivity)⟩
  obtain ⟨n, q, β, ⟨v, v'⟩, e⟩ := ((eventually_gt_atTop 0).and (t.eventually (exists_thin_mass ((van_val b pη).and (van_val b' pη))))).exists
  obtain ⟨y, a, d⟩ := Divisor.exists_disjoint_cells β (frequently_comap.1 h)
  choose g f a using a
  exact ⟨n, β.mass, fun j => β.about (g j), g, by rw [e]; positivity, by rw [e]; field_simp, by simpa only [Divisor.about_about, f] using d, a,
    by simp, fun j => (v _).1, fun j => (v' _).2⟩

theorem van_cells (d : Pairwise fun i j => Disjoint ((ψ i).about S.x) ((ψ j).about S.x)) {n : ℕ} (h : ∀ j < n, van (S.ord (ψ j)) Y Y' ≤ c) :
    van (S.ord (∑ j ∈ range n, ψ j)) Y Y' ≤ n * c := by
  induction n with
  | zero => exact Eq.le (by simpa using van_ord_add (ψ := 0) (φ := 0) (by simp) Y Y')
  | succ n ih =>
    rw [sum_range_succ, van_ord_add (by rw [Divisor.about_sum, Divisor.disjoint_sum_left]; exact fun j m => d (mem_range.1 m).ne)]
    push_cast; linarith [ih fun j l => h j (by omega), h n (by omega)]

theorem excess_finsetInf_le_sum₃ (X : S.Ω.Sub Unit) (s : Finset ℕ) (Z : ℕ → S.Ω.Sub Unit) : exc X (s.inf Z) ≤ ∑ j ∈ s, exc X (Z j) := by
  induction s using Finset.cons_induction with
  | empty => exact Eq.le (by simp)
  | cons j s n ih => grw [inf_cons, sum_cons, excess_inf_le₂, ih]

def System.cut (σ : System S R w) (n : ℕ) (ψ : ℕ → Profile G) (Z : ℕ → S.Ω.Sub Unit) := (range n).inf fun j => σ.K (ψ j) ⊔ Z j

theorem cut_spec (pw : 0 < w) (n : ℕ) {Z : ℕ → S.Ω.Sub Unit} (z : ∀ j, Neutral (Z j)) (o : ∀ j, On Rᶜ (Z j)) (r : ∀ j, 1 - rk (Z j) ≤ c)
    (e : ∀ j, (ψ j).mass = m) (pm : 0 < m) (p : 0 < η) : ∀ᶠ σ in systems S R w, Neutral (σ.cut n ψ Z) ∧
      exc σ.N (σ.cut n ψ Z) ≤ n * m * (c / w + η) * rk σ.N ∧ ∀ j < n, van (S.ord (ψ j)) (σ.cut n ψ Z) (σ.A ⊔ Z j) ≤ η * m * (1 - rk σ.A) := by
  filter_upwards [(range n).eventually_all.2 fun j _ => le_rk_K S R w (mul_pos p pm) (ψ j),
    (range n).eventually_all.2 fun j _ => van_K S R pw (mul_pos p pm) (ψ j)] with σ h v
  have k (j) := Neutral.sup (σ.neutral_K (ψ j)) (z j)
  refine ⟨Neutral.finsetInf fun j _ => k j, ?_, fun j l => ?_⟩
  · refine (excess_finsetInf_le_sum₃ ..).trans ((sum_le_card_nsmul _ _ (m * (c / w + η) * rk σ.N) fun j l => ?_).trans (by simp [mul_assoc]))
    have := σ.rk_pos
    rw [excess_sup_eq_mul₂ (σ.le _) (On.indep_compl σ.on_N (o j)) (On.indep_compl (σ.on_K _) (o j))]
    have a := mul_le_mul_of_nonneg_right (h j l) (sub_nonneg.2 (rk_le_one (Z j)))
    rw [e] at a
    linear_combination a + m / w * rk σ.N * r j + η * m * rk σ.N * rk_nonneg (Z j)
  · have i := S.isIdeal (ψ j); have b := Bdl.sup σ.bdl (z j).1
    linarith [van_mono i (K := σ.cut n ψ Z) (k j).1 (inf_le (mem_range.2 l)) (σ.A ⊔ Z j), van_sup_le i (σ.neutral_K (ψ j)) (z j) (σ.A ⊔ Z j),
      van_of_le (J := S.ord (ψ j)) b le_sup_right, van_anti i b le_sup_left (σ.K (ψ j)), v j (mem_range.2 l)]

variable (R w) in
def ValuesContainedUpToRankCost (W Y : S.Ω.Sub Unit) (c : ℝ) : Prop := ∀ η > 0, ∀ᶠ σ in systems S R w, ∃ D, Neutral D ∧ D ≤ σ.N ⊓ W ∧
  exc (σ.N ⊓ W) D ≤ (c + η) * rk σ.N ∧ exc D (σ.A ⊔ Y) ≤ η * (1 - rk σ.A)

theorem ValuesContainedUpToRankCost.mono (h : ValuesContainedUpToRankCost R w W Y c) (l : c ≤ t) : ValuesContainedUpToRankCost R w W Y t := fun η p =>
  (h η p).mono fun σ ⟨D, n, d, a, b⟩ => ⟨D, n, d, a.trans (by gcongr; simp), b⟩

theorem ValuesContainedUpToRankCost.step (h : ValuesContainedUpToRankCost R w W Y c) (cR : R.Countable) (pw : 0 < w) (s : IsSubbundlePair Y' Y) (o' : On Rᶜ Y') (o : On Rᶜ Y) (sl : SlopesLe 0 Y' Y t)
    (pt : 0 ≤ t) (pγ : 0 < γ) : ValuesContainedUpToRankCost R w W Y' (c + (w + t + γ) * ((rk Y - rk Y') / w)) := fun η p => by
  obtain ⟨b', b, l⟩ := id s
  have pM : 0 < w + t + γ := by positivity
  obtain ⟨ε, pε, z⟩ := excess_le_of_zero_estimate pw s o' o sl (by positivity) pγ p
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (lt_min p pε) (1 + 4 * (w + t + γ))
  obtain ⟨s₁, s₂⟩ := lt_min_iff.1 small
  obtain ⟨n, m, ψ, g, pm, e, d, -, mass, v, v'⟩ := exists_cells (p := fun _ => True)
    (frequently_comap.2 ((Points.unbounded (G := G) S.x).mono fun _ ⟨g, e⟩ => ⟨g, e, trivial⟩)) b b' pM pδ
  have nv (j) (X : S.Ω.Sub Unit) := S.W.neutral_iff.2 (S.v.const_val (S.rational.smul (g j)) (S.W.field X))
  have ov (j) {X : S.Ω.Sub Unit} (o : On Rᶜ X) := (S.v.val (g j • S.x)).on (S.W.field X) o
  have lv (j) := (S.v.val (g j • S.x)).mono (S.W.field _) (S.W.field _) l
  choose Q nQ oQ cQ using fun j => S.v.rich.exists_isCompl_off (S.v.field_le_overfield_const (S.W.field _)) cR (ov j o)
  have nZ (j) := Neutral.sup (nv j Y') (S.W.neutral_iff.2 (nQ j))
  have oZ (j) := (On Rᶜ).sup (ov j o') (oQ j)
  have rZ (j) : 1 - rk (S.v.val (g j • S.x) Y' ⊔ Q j) ≤ rk Y - rk Y' := by
    have a := rk_sup_add_inf (S.v.val (g j • S.x) Y) (Q j)
    have a' := rk_sup_add_inf (S.v.val (g j • S.x) Y') (Q j)
    simp only [(cQ j).sup_eq_top, (cQ j).inf_eq_bot, ((cQ j).1.mono_left (lv j)).eq_bot, (S.v.val _).rk_eq (S.W.field _), rk_top, Nat.card_unique,
      Nat.cast_one] at a a'
    linarith
  filter_upwards [h δ pδ, z, cut_spec pw n nZ oZ rZ mass pm pδ] with σ ⟨D, nD, lD, rD, xD⟩ z ⟨nE, rE, vE⟩
  generalize σ.cut n ψ _ = E at nE rE vE
  have pa := σ.corankPos; have pN := σ.rk_pos; have q := mul_pos pM pδ
  have i {X : S.Ω.Sub Unit} (o : On Rᶜ X) := On.indep_compl σ.on_A o
  have nX := Neutral.inf nD nE
  have xX := (excess_mono₃ (inf_le_left (b := E)) le_rfl).trans xD
  refine ⟨D ⊓ E, nX, inf_le_left.trans lD, ?_, z _ (∑ j ∈ range n, ψ j) nX (by simpa [mass]) (xX.trans (by gcongr; linarith)) ?_⟩
  · rw [e] at rE
    linarith [excess_inf_le₂ (σ.N ⊓ W) D E, excess_mono₃ (inf_le_left : σ.N ⊓ W ≤ _) (le_refl E), mul_lt_mul_of_pos_right s₁ pN, mul_pos q pN]
  refine (van_cells d (c := m * (4 * δ * (1 - rk σ.A))) fun j lt => ?_).trans ?_
  · have J := S.isIdeal (ψ j)
    have h₁ := van_le_excess_mul_integral J nX.1 (Bdl.sup σ.bdl b)
    have h₂ := van_trans J σ.bdl b (nv j Y).1 (i o) (i (ov j o)) (D ⊓ E)
    have h₃ := (van_mono J nE.1 (inf_le_right (a := D)) _).trans (vE j lt)
    have h₄ := van_inf_le J σ.bdl (nZ j) (nv j Y) (i (oZ j)) (i (ov j o)) (D ⊓ E)
    have h₅ := van_trans J σ.bdl (nv j Y').1 b' (i (ov j o')) (i o') (D ⊓ E)
    rw [sup_inf_assoc_of_le _ (lv j), (cQ j).symm.inf_eq_bot, sup_bot_eq] at h₄
    rw [S.integral_ord, mass] at h₁
    linear_combination h₁ + h₂ + h₃ + h₄ + h₅ + m * xX + (1 - rk σ.A) * (v j + v' j)
  · rw [← mul_assoc, e, ← mul_assoc]; gcongr; linarith

theorem riemann (cR : R.Countable) (pw : 0 < w) (b : Bdl B) (n : Neutral W) (l : B ≤ W) (o : On Rᶜ B) (o' : On Rᶜ W) :
    ValuesContainedUpToRankCost R w W B (rk W - rk B + ht B / w) := fun η p => by
  have s : IsSubbundlePair B W := ⟨b, n.1, l⟩
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > 0, 4 * δ = η := ⟨η / 4, by positivity, by ring⟩
  have key (i : ℕ) : ValuesContainedUpToRankCost R w W (step B W (i * (δ * w))) ((1 + 2 * δ) * (rk W - rk (step B W (i * (δ * w)))) + ht (step B W (i * (δ * w))) / w) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero, zero_mul, (step_eq_right s).2 (slopesGe_neutral n B), n.2]
      exact fun η p => .of_forall fun σ => ⟨_, Neutral.inf σ.neutral n, le_rfl, by simp [p],
        (excess_eq_zero₂.2 (inf_le_right.trans le_sup_right)).trans_le (mul_pos p σ.corankPos).le⟩
    | succ i ih =>
      have u := subquotient_step_step_of_le s (a := i * (δ * w)) (b := (i + 1 : ℕ) * (δ * w)) (by gcongr; simp)
      refine (ih.step cR pw u (on_step s o o' _) (on_step s o o' _) (fun X x a c => slopesLe_step s _ X x a (c.trans (step_le s _)))
        (by positivity) (mul_pos pδ pw)).mono ?_
      have := slopesGe_zero.1 (slopesGe_step s _) _ u.1 (le_step s _) u.3
      generalize step B W (i * (δ * w)) = Y at this; generalize step B W ((i + 1 : ℕ) * (δ * w)) = Y' at this
      push_cast; field_simp; linarith
  obtain ⟨i, d⟩ := (Metric.tendsto_nhds.1 ((tendsto_step_atTop s).comp (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos pδ pw))) δ pδ).exists
  filter_upwards [key i δ pδ] with σ ⟨D, nD, lD, rD, xD⟩
  have r := rk_mono (le_step s (i * (δ * w)))
  refine ⟨D, nD, lD, rD.trans (mul_le_mul_of_nonneg_right ?_ σ.rk_pos.le), ?_⟩
  · have : ht (step B W (i * (δ * w))) / w ≤ ht B / w := by
      gcongr; exact (ht_step_le_left s _).trans (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.2 r)))
    nlinarith [rk_le_one W, rk_nonneg B]
  · have := excess_triangle₄ D (σ.A ⊔ step B W (i * (δ * w))) (σ.A ⊔ B)
    rw [excess_sup_indep (On.indep_compl σ.on_A (on_step s o o' _)) (On.indep_compl σ.on_A o)] at this
    have x : exc (step B W (i * (δ * w))) B < δ := (excess_le_dist₂ ..).trans_lt d
    nlinarith [σ.corankPos]

end Maass.Descent.Compare
