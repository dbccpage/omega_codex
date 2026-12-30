import Gln.GaussianModel.RankTwo.Leaf.Jensen.LatticeDegreeSums
import Gln.GaussianModel.RankTwo.Leaf.Jensen.ThinJets
import Gln.GaussianModel.RankTwo.Leaf.Jensen.Gradient
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.TwoDivisors

noncomputable section
namespace RankTwoForms.Leaf.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Finset
open GaussianFoundations.Motives (Qbar)
open Integers.Jensen (Free sections sections_within sections_twist freeRk_sections len_twist_twist_sup)
open scoped Matrix

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {α γ σ : Type} [Fintype α] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} (V : Place 𝓕 K)
  (w : α → Qbar) (t : α → ℚ) {v : ℕ} {ε T : ℝ}

def joins : Matrix α α ℝ := .of fun i k => -Real.logb V.p (max (V.radius (t k)) (max (V.radius (t i)) (V.abs (w i - w k))))

omit [Fintype α] in
theorem isSymm_joins : (joins V w t).IsSymm := by ext i k; simp [joins, max_left_comm, V.abs.map_sub (w k)]

theorem eventually_joins (i) : ∀ᶠ x in V.gauss (w i) (t i), ∀ k, V.level (w k) (t k) x = joins V w t i k :=
  eventually_all.2 fun k => (V.eventually_abs (w i) (t i) (w k)).mono fun x e => by rw [Place.level, V.abs.map_sub, e]; rfl

theorem exists_free (p : 0 < ε) (l : ε ≤ v) (o : 0 < T) {A : Finset σ} {x : σ → Qbar} {g : σ → σ → ℝ} (b : ∀ z y, |g z y| < T)
    (h : ∀ z ∈ A, V.abs (x z) ≤ V.radius (-T)) (d : ∀ z ∈ A, ∀ y ∈ A, y ≠ z → V.abs (x z - x y) = V.radius (g z y)) :
    ∃ J : K.Mod (Fin v), J ≋ ball 0 ∧ Lies 𝒜.sites J ∧ ∀ (L : K.Mod Unit) (Z : σ → _) (φ : σ → ℝ) e, Lies 𝒜.sitesᶜ L → ∀ B ⊆ A, #B * ε ≤ v →
      (∀ z, |φ z - ∑ y ∈ B, ε * g z y| ≤ e) → Free ⊤ A (fun z => V.emb (𝒜.zeros v (x z) ε) ⊔ Z z) (2 * (e + 5 * ε * T)) B fun z => twist (φ z) (L • J) := by
  classical
  obtain ⟨J, j, lies, jets⟩ := exists_jets V σ p l o
  refine ⟨J, j, lies, fun L Z φ e off B s card near z m => ?_⟩
  obtain ⟨H, on, -, zero, acts⟩ := jets (B.erase z) x ε p.le (by rw [cast_card_erase_of_mem m]; linarith)
  have mul {H J : K.Mod (Fin v)} {y} (le : H ≤ J ⊔ sub (V.emb (𝒜.zeros v (x y) ε))) (_ : Lies 𝒜.sites H) (_ : Lies 𝒜.sites J) (t) :
      twist t (L • H) ≤ twist t (L • J) ⊔ sub (V.emb (𝒜.zeros v (x y) ε) ⊔ Z y) := by
    have := V.emb.on (𝒜.on_zeros v (x y) ε)
    grw [smul_le_right (I := L) le, smul_sup_eq, smul_le_span L (sub _), Hom.map_sup]; gcongr _ ⊔ ?_; simp
  replace zero (y) (m : y ∈ B.erase z) (t) : twist t (L • H) ≤ sub (V.emb (𝒜.zeros v (x y) ε) ⊔ Z y) :=
    (mul (J := ⊥) (le_sup_of_le_right (zero rfl y m)) on (by sites) t).trans (by simp)
  replace acts (y) (a : y ∈ A) (n : y ∉ B.erase z) : ActsAs H J (V.emb (𝒜.zeros v (x y) ε)) (φ y) (e + 5 * ε * T) := by
    replace d (k) (m : k ∈ B.erase z) := d y a k (s (mem_of_mem_erase m)) (by grind)
    specialize acts (x y) (h y a) fun k m => by simpa [d k m] using (abs_lt.1 (b y k)).2
    rw [sum_congr rfl (g := (ε * g y ·)) fun k m => by simp [Place.valuation, d k m], sum_erase_eq_sub m] at acts
    have := abs_le.1 (near y); have := abs_lt.1 (b y z)
    exact ⟨acts.1.trans (sup_le_sup_right (twist_le_twist (by nlinarith) le_rfl) _), acts.2.trans' (twist_le_twist (by nlinarith) le_rfl)⟩
  refine ⟨twist (-(e + 5 * ε * T)) (L • H), le_inf (by simp) (Finset.le_inf fun y a => ?_), fun y m n => zero y (by simp [*]) _, ?_⟩
  · rw [twist_twist]
    by_cases n : y ∈ B.erase z
    · exact le_sup_of_le_right (zero y n _)
    · exact (mul (acts y a n).1 on (by simpa) _).trans_eq (by simp only [smul_twist, twist_twist]; congr 3; ring_nf)
  · exact (mul (acts z (s m) (by simp)).2 (by simpa) on _).trans_eq' (by simp only [smul_twist, twist_twist, neg_add_cancel_comm_assoc])

theorem len_smul_sup_sub {I I' : K.Mod Unit} {J : K.Mod (Fin v)} {A B} (s : span I = ⊤) (w : I ≋ I') (j : J ≋ ball 0)
    (h : Apart (I.prod (I'.prod (sub A))) (J.prod (sub B))) : len (I • J) (I' • J ⊔ sub (B ⊔ Lin.Sub.pow _ A)) = exc ⊤ B * len I (I' ⊔ sub A) := by
  have := len_smul_left (I ⊔ sub A) (I' ⊔ sub A) (J ⊔ sub B)
  rw [sup_sub_smul_sup_sub, sup_sub_smul_sup_sub, freeRk_sup_sub _ _] at this
  simpa [← w.span_eq, s, j.span_eq, len_sup_of_le, mul_comm] using this

variable {V w t} {p : α → Qbar → Prop}

theorem exists_spread (h : ∀ i, ∃ᶠ x in V.gauss (w i) (t i), p i x) (A : Finset σ) (d : σ → α) :
    ∃ x : σ → Qbar, ∀ z ∈ A, p (d z) (x z) ∧ (∀ k, V.level (w k) (t k) (x z) = joins V w t (d z) k) ∧
      ∀ y ∈ A, y ≠ z → V.abs (x z - x y) = V.radius (joins V w t (d z) (d y)) := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | insert z A n ih =>
    obtain ⟨x, ih⟩ := ih
    obtain ⟨u, p, e, k⟩ := ((h (d z)).and_eventually ((eventually_joins ..).and (A.eventually_all.2 fun y _ => V.eventually_abs _ _ (x y)))).exists
    simp only [← V.radius_level] at k
    have := (isSymm_joins V w t).apply; have := V.abs.map_sub
    exact ⟨Function.update x z u, by grind⟩

theorem exists_divisor {ν : α → ℝ} (p : 0 < ε) (o : 0 ≤ ν) (e : ∑ i, ν i = v) : ∃ B ⊆ univ ×ˢ range ⌊v / ε⌋₊, #B * ε ≤ v ∧
    ∀ (f : α → ℝ) C, (∀ i, |f i| ≤ C) → |ν ⬝ᵥ f - ∑ z ∈ B, ε * f z.1| ≤ Fintype.card α * (ε * C) := by
  have l (i) : ⌊ν i / ε⌋₊ ≤ ⌊v / ε⌋₊ := by gcongr; exact e ▸ single_le_sum (fun i _ => o i) (mem_univ i)
  have sum (f : α → ℝ) : ∑ z ∈ univ ×ˢ range ⌊v / ε⌋₊ with z.2 < ⌊ν z.1 / ε⌋₊, f z.1 = ∑ i, ⌊ν i / ε⌋₊ * f i := by
    rw [sum_finset_product _ univ (fun i => range ⌊ν i / ε⌋₊) (by grind)]; simp
  have lo (i) := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg (o i) p.le))
  refine ⟨_, filter_subset (fun z => z.2 < ⌊ν z.1 / ε⌋₊) _, ?_, fun f C h => ?_⟩
  · rw [← nsmul_eq_mul, ← sum_const, sum fun _ => ε]; exact e ▸ sum_le_sum fun i _ => lo i
  rw [sum (ε * f ·), dotProduct, ← sum_sub_distrib, ← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ fun i _ => ?_)
  rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (lo i))]
  exact mul_le_mul (by linarith [(div_lt_iff₀ p).1 (Nat.lt_floor_add_one (ν i / ε))]) (h i) (abs_nonneg _) p.le

variable (V w t) in
def Images (L : γ → K.Mod Unit) (Φ : γ → α → ℝ) (D δ : ℝ) : Prop := ∀ (v : ℕ) (M : ℝ), ∃ c > 0, ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ Z : Qbar → K.Sub Unit,
  (∀ x, On 𝒜.sitesᶜ (Z x)) ∧ (∀ i, ∃ᶠ x in V.gauss (w i) (t i), c * r ≤ exc ⊤ (Z x) ∧ ∀ l l', c * (Φ l' i - Φ l i - δ) ≤ vol (L l ⊔ sub (Z x)) (L l' ⊔ sub (Z x))) ∧
    ∃ᶠ ε in 𝓝[>] 0, ∃ E : Finset Qbar, ∀ s : Finset Qbar, Disjoint s E → #s * ε ≤ M →
      exc ⊤ (s.inf fun x => V.emb (𝒜.zeros v x ε) ⊔ (Z x).pow _) ≤ c * (v * r + D)

theorem Images.volumes {L : γ → K.Mod Unit} {Φ D δ H} (h : Images V w t L Φ D δ) (m : Full L) (off : ∀ l, Lies 𝒜.sitesᶜ (L l)) (H0 : 0 ≤ H)
    (deep : ∀ l l', twist H (L l') ≤ L l) [Finite γ] : Volumes (joins V w t) Φ D δ (H * D) := fun v v0 C η η0 => by
  classical
  obtain ⟨T, T0, b, b'⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun i => eventually_all.2 fun k => eventually_gt_atTop |joins V w t i k|).and
    (eventually_all.2 fun i => eventually_ge_atTop (-V.level (w i) (t i) 0)))).exists
  obtain ⟨c, c0, r, r01, Z, on, good, bez⟩ := h v (Fintype.card α * v)
  obtain ⟨C', lC, lΦ⟩ := ((eventually_ge_atTop C).and (eventually_all.2 fun l => eventually_all.2 fun l' => eventually_all.2 fun i =>
    eventually_ge_atTop |Φ l' i - Φ l i + (r * H - δ)|)).exists
  obtain ⟨ε, ⟨E, bez⟩, ⟨ε0, le⟩, lt⟩ := (bez.and_eventually ((eventually_mem_set.2 (Ioc_mem_nhdsGT (Nat.cast_pos (α := ℝ).2 v0))).and (nhdsWithin_le_nhds
    (((continuous_mul_const (Fintype.card α * C' + 2 * (Fintype.card α + 5) * T * (v * r + D))).tendsto' 0 0 (by simp)).eventually_le_const η0)))).exists
  let A := (univ : Finset α) ×ˢ range ⌊v / ε⌋₊
  obtain ⟨x, hx⟩ := exists_spread (fun i => (good i).and_eventually ((V.eventually_abs _ _ 0).and (V.gauss_le_cofinite _ _ E.eventually_cofinite_notMem))) A Prod.fst
  obtain ⟨J, j, lies, free⟩ := exists_free V ε0 le T0 (A := A) (x := x) (fun z y => b z.1 y.1)
    (fun z m => by rw [← sub_zero (x z), (hx z m).1.2.1, ← V.radius_level, V.radius_le_radius]; exact neg_le.1 (b' _)) fun z m => (hx z m).2.2
  let Z' (z) := V.emb (𝒜.zeros v (x z) ε) ⊔ (Z (x z)).pow _
  let Γ (l) (φ : α → ℝ) := sections ⊤ A Z' fun z => twist (φ z.1) (L l • J)
  have comm (l l' φ φ') : Γ l φ ≲ Γ l' φ' := sections_within fun z => by have := off l; have := off l'; simpa using (m.comm l l').smul (.refl J)
  replace comm (l l' φ φ') : Γ l φ ≋ Γ l' φ' := ⟨comm .., comm ..⟩
  replace bez : exc ⊤ (A.inf Z') ≤ c * (v * r + D) := by
    refine (bez (A.image x) (disjoint_left.2 (forall_mem_image.2 fun z m => (hx z m).1.2.2)) ?_).trans_eq' (by rw [inf_image]; rfl)
    grw [card_image_le, card_product, card_range, Nat.cast_mul, Nat.floor_le (by positivity)]; field_simp; rfl
  obtain _ | ⟨⟨l₀⟩⟩ := isEmpty_or_nonempty γ
  · exact ⟨r, r01, D, by simp⟩
  have ρ : freeRk (Γ l₀ 0) / c - v * r ≤ D := sub_le_iff_le_add'.2 ((div_le_iff₀' c0).2 (freeRk_sections.trans bez))
  refine ⟨r, r01, _, ρ, fun l φ => vol (Γ l₀ 0) (Γ l φ) / c, fun l ν ν0 sum => ?_⟩
  obtain ⟨B, s, card, near⟩ := exists_divisor ε0 ν0 sum
  specialize free (L l) (fun z => (Z (x z)).pow _) (fun z => (joins V w t *ᵥ ν) z.1) _ (off l) B s card fun z => dotProduct_comm ν _ ▸ near _ T fun i => (b z.1 i).le
  generalize joins V w t *ᵥ ν = φ at free ⊢
  have key (l' ψ q) (y : α → ℝ) (bd : ∀ i, |y i| ≤ C') (le' : ∀ i, twist (ψ i + q) (L l') ≤ L l)
      (h : ∀ z ∈ A, c * y z.1 ≤ vol (L l ⊔ sub (Z (x z))) (L l' ⊔ sub (Z (x z))) + (ψ z.1 + q) * exc ⊤ (Z (x z))) :
      ν ⬝ᵥ y ≤ vol (Γ l₀ 0) (Γ l' (φ + ψ)) / c - vol (Γ l₀ 0) (Γ l φ) / c + q * (freeRk (Γ l₀ 0) / c) + η := by
    have := off l; have := off l'; have := m.comm l l'; have := m.comm l' l
    have main := free.sum_le (E' := fun z => twist (φ z.1) (twist (ψ z.1 + q) (L l') • J)) s (by positivity)
      (fun z => twist_le_twist_iff.2 (smul_le_left (le' _))) (fun z => by simpa using (m.comm l l').smul (.refl J)) bez
    replace main := (sum_le_sum (f := fun z => c * (ε * y z.1)) fun z n => by
      have := V.emb.on (𝒜.on_zeros v (x z) ε)
      rw [len_twist_twist_sup (by simpa using (m.comm l l').smul (.refl J)), len_smul_sup_sub (m.span l) (by within) j (by sites [on (x z)]), m.len_eq (le' _), mul_left_comm,
        show exc ⊤ (V.emb (𝒜.zeros v (x z) ε)) = ε by simp [exc, 𝒜.rk_zeros ε0.le le]]
      gcongr; exact h z (s n)).trans main
    simp only [show ∀ i, twist (φ i) (twist (ψ i + q) (L l') • J) = twist q (twist ((φ + ψ) i) (L l' • J)) by simp [twist_twist, add_comm q, add_assoc]] at main
    rw [sections_twist q, vol_twist_right _ _ _ (comm l l' φ _), (comm l l₀ φ 0).freeRk_eq, ← mul_sum] at main
    rw [← vol_add_vol _ _ _ (comm l₀ l 0 φ) (comm l l' φ (φ + ψ))]
    have := (abs_le.1 (near y C' bd)).2
    change ε * _ ≤ η at lt
    field_simp; nlinarith only [main, this, lt, c0]
  have dot (f : α → ℝ) (a) : (ν ⬝ᵥ fun i => f i + a) = ν ⬝ᵥ f + v * a := by simp [dotProduct, mul_add, sum_add_distrib, ← sum_mul, sum]
  refine ⟨fun l' => ?_, fun ψ q h => ?_⟩
  · have := key l' 0 H _ (lΦ l l') (by simp [deep]) fun z m => by simp; nlinarith only [(hx z m).1.1.1, (hx z m).1.1.2 l l', H0]
    rw [dot, add_zero] at this; rw [Pi.sub_def]; nlinarith only [this, ρ, H0]
  · have := key l ψ q (r • (ψ · + q)) (fun i => by
      simpa [abs_of_nonneg r01.1, abs_of_nonneg (h i).1] using (mul_le_of_le_one_left (h i).1 r01.2).trans ((h i).2.trans lC))
      (fun i => twist_le _ (h i).1) fun z m => by simp; nlinarith only [(hx z m).1.1.1, (h z.1).1]
    rw [dotProduct_smul, dot, smul_eq_mul] at this; linarith only [this]

end RankTwoForms.Leaf.Jensen
