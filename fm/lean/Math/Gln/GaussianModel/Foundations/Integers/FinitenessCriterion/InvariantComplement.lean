import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.UltrapowerHulls

noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Filter Topology Equiv
variable {L L' : Lin} [Tensor L] [Tensor L'] {c t ε : ℝ} {T T' : Set Site} {k : ℕ → Perm Site} {g : Perm Site} {A B C Y : L.Sub Unit}

def common (k : ℕ → Perm Site) (j : ℕ) (C : L.Sub Unit) : L.Sub Unit := (Finset.range j).inf fun i => perm (k i) C

theorem excess_mul_rk_pow_le_excess_common (h : Copies T T' k) (a : On T A) (y : On T Y) (b : On T' B) (j : ℕ) {δ : ℝ} (l : exc (B ⊓ A) C ≤ δ) :
    exc A Y * rk B ^ j ≤ exc (common k j C) Y + j * δ := by
  have i {A : L.Sub Unit} (a : On T A) : Indep A (common k j B) := (Indep.finsetInf fun i _ => (h.indep_shared a b i).symm).symm
  have r : rk (common k j B) = rk B ^ j := by simp [common, rk_finsetInf_indep ((h.indep b b).set_pairwise _)]
  have e (Z) : exc (A ⊓ Z) (Y ⊓ Z) = exc (A ⊓ Z) Y := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order
  rw [← r, ← isProduct_inf.excess_tensor_eq (i a) (i y), e, add_comm]
  refine (excess_triangle₄ _ (common k j C) _).trans (add_le_add_left ?_ _)
  calc _ ≤ exc (common k j (B ⊓ A)) (common k j C) := excess_mono₃ (Finset.le_inf fun i m => by
        rw [Hom.map_inf, On.fixed a (h.fix i), inf_comm]; exact inf_le_inf_right _ (Finset.inf_le m)) le_rfl
    _ ≤ j * exc (B ⊓ A) C := (exc_finsetInf_le_sum₂ ..).trans (by simp only [Emb.excess_hom_eq]; simp)
    _ ≤ _ := by gcongr

theorem two_cases (ht : 0 < t) (l : t < 2 * c) (hε : 0 < ε) : ∃ j : ℕ, ∃ δ > 0, ∀ r a s u : ℝ, c - δ ≤ r → s + a = r + r →
    a * s ^ j ≤ c ^ j + δ + j * δ → u * s ^ j ≤ t ^ j + j * δ → s - r ≤ ε ∨ u ≤ ε := by
  have large {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : ∀ᶠ j : ℕ in atTop, x ^ j < z * (x + y) ^ j :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := x / (x + y)) (by positivity) ((div_lt_one (by positivity)).2 (by linarith))).eventually_lt_const hz).mono
      fun j h => by rwa [div_pow, div_lt_iff₀ (by positivity)] at h
  obtain ⟨γ, hγ, small⟩ := exists_pos_mul_lt (sub_pos.2 l) 4
  have hc : 0 < c := by linarith
  obtain ⟨j, j1, j2⟩ := ((large hc (half_pos hε) hγ).and (large ht hγ hε)).exists
  have e1 : ∀ᶠ δ in 𝓝 0, c ^ j + δ + j * δ < γ * (c + ε / 2) ^ j := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  have e2 : ∀ᶠ δ in 𝓝 0, t ^ j + j * δ < ε * (t + γ) ^ j := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨δ, hδ, ⟨d1, d2⟩, d3, d4⟩ := ((e1.and e2).and ((eventually_lt_nhds hγ).and (eventually_lt_nhds (half_pos hε)))).exists_gt
  refine ⟨j, δ, hδ, fun r a s u hr e h1 h2 => ?_⟩
  by_contra! ⟨hs, hu⟩
  have : a < γ := lt_of_not_ge fun _ => (h1.trans_lt d1).not_ge (by gcongr <;> linarith)
  exact (h2.trans_lt d2).not_ge (by gcongr <;> linarith)

theorem near_eigen (h : Copies T (g '' T) k) (ht : 0 < t) (l : t < 2 * c) (hε : 0 < ε) : ∃ j : ℕ, ∃ δ > 0,
    ∀ {L : Lin} [Tensor L] (E E' Y D : L.Sub Unit), On T E → On T E' → On T Y → c - δ ≤ rk E → rk E' = rk E →
      perm g E ⊓ E ≤ D → exc (perm g E' ⊓ E') D ≤ δ → rk (common k j D) ≤ c ^ j + δ → exc (common k j (D ⊔ perm g E)) Y ≤ t ^ j →
        exc E' (E ⊔ Y) ≤ ε := by
  obtain ⟨j, δ, hδ, H⟩ := two_cases ht l hε
  refine ⟨j, δ, hδ, fun E E' Y D o o' y r r' d d' a b => ?_⟩
  have s := On.image ((On T).sup o' o) g
  have e {A} (a : On T A) : perm g (E' ⊔ E) ⊓ A = perm g E' ⊓ A ⊔ perm g E ⊓ A := by
    rw [Hom.map_sup, (On.indep (On.image o' g) a h.disjoint.symm).sup_inf (On.indep (On.image o g) a h.disjoint.symm)]
  have h1 := excess_mul_rk_pow_le_excess_common h ((On T).inf o' o) (On T).bot s j (C := D) <| le_trans
    (by rw [e ((On T).inf o' o)]; exact excess_mono₃ (by order) (by order)) ((excess_sup_right_le _ _ D).trans d')
  have h2 := excess_mul_rk_pow_le_excess_common h o' y s j (C := D ⊔ perm g E) <| le_trans
    (by rw [e o']; exact excess_mono₃ (by order) le_rfl) ((excess_sup_right_le _ _ (perm g E)).trans d')
  simp only [Emb.rk_eq, excess_bot₂] at h1 h2
  obtain z | z := H _ _ _ (exc E' Y) r (r' ▸ rk_sup_add_inf E' E) (by linarith) (by linarith)
  exacts [(excess_mono₃ le_rfl le_sup_left).trans z, (excess_mono₃ le_rfl le_sup_right).trans z]

variable [Complete L] {K : SubField L}

theorem exists_dense (h : Copies T T' k) (cT : (T ∪ T').Countable) (o : On (T ∪ T') C) (ht : 0 ≤ t) :
    ∃ Y, On T Y ∧ t * rk Y ≤ rk (C ⊓ Y) ∧ ∀ j, exc (common k j C) Y ≤ t ^ j := by
  obtain ⟨Y, y, m, top⟩ := exists_best (fun X => On T'ᶜ X) (fun X => rk (C ⊓ X) - t * rk X) 1 (On _).top (On.closed _ _)
    (fun a b => ⟨(On _).sup a b, (On _).inf a b⟩) (by fun_prop) (fun X => by nlinarith [rk_le_one (C ⊓ X), rk_nonneg X]) fun X Y => by
      have := Super.excess_submodular₃ X Y C
      simp only [excess_eq_rank_sub_rank_inf₂, inf_comm _ C] at this
      linear_combination this + (t - 1) * rk_sup_add_inf X Y
  have y' : On (T ∪ T') Y := (on_iff cT).2 fun g f => by
    refine eq_of_le_of_rk_le (top _ ?_ ?_) (by simp)
    · simpa only [g.image_compl, Site.image_of_fix fun s h => f s (.inr h)] using On.image y g
    · rw [← (perm g).rk_eq (C ⊓ Y), Hom.map_inf, On.fixed o f, Emb.rk_eq]
  replace y' : On T Y := On.mono (On.inter y y') fun _ h => h.2.resolve_right h.1
  refine ⟨Y, y', by simpa using m ⊥ (On _).bot, fun j => ?_⟩
  have step X (x : On T'ᶜ X) : exc (C ⊓ X) Y ≤ t * exc X Y := by
    refine (excess_mono₃ (inf_le_inf_left C (le_sup_left (b := Y))) le_rfl).trans ?_
    rw [excess_eq_rank_sub_rank_inf₂, exc, show C ⊓ (X ⊔ Y) ⊓ Y = C ⊓ Y by order]; linarith [m _ ((On _).sup x y)]
  induction j with
  | zero => exact (excess_le_rk₂ ..).trans (by simpa using rk_le_one _)
  | succ j i =>
    have x : On (k j '' T')ᶜ (common k j C) := (On _).finsetInf fun i l => On.compl (On.copy o (h.fix i))
      (Set.disjoint_union_right.2 ⟨(h.shared j).symm, h.pairwise (Finset.mem_range.1 l).ne'⟩)
    have := step (perm (k j)⁻¹ (common k j C)) ((on_image_perm (g := k j)).1 (by rwa [perm_perm_inv, Equiv.image_compl]))
    rw [← (perm (k j)).excess_hom_eq, ← (perm (k j)).excess_hom_eq _ Y, Hom.map_inf, perm_perm_inv, On.fixed y' (h.fix j)] at this
    rw [common, Finset.range_add_one, Finset.inf_insert, pow_succ']; exact this.trans (by gcongr)

theorem exists_near_split (deg : Degree K c) (b : SeparabilityCondition K ⊤) (cT : T.Countable) (h : Copies T (g '' T) k) (hε : 0 < ε) : ∃ j : ℕ, ∃ δ > 0,
    ∀ E, On T E → c - δ ≤ rk E → rk (common k j (tilde K E (perm g E))) ≤ c ^ j + δ →
      ∃ Y, On T Y ∧ 2 * c * rk Y ≤ rk ((tilde K E (perm g E) ⊔ perm g E) ⊓ Y) + ε ∧ rk (hull K E) ≤ rk (E ⊔ Y) + ε := by
  have hc := deg.pos
  obtain ⟨t, ht, l⟩ := exists_between (show max 0 (2 * c - ε) < 2 * c by simp [hc, hε])
  rw [max_lt_iff] at ht
  obtain ⟨ε', hε', small⟩ := exists_pos_mul_lt (mul_pos hc hε) (1 + c)
  obtain ⟨η, hη, b⟩ := b ε' hε'
  obtain ⟨j, δ, hδ, H⟩ := near_eigen h ht.1 l hη
  refine ⟨j, δ, hδ, fun E o r a => ?_⟩
  have d : perm g E ⊓ E ≤ tilde K E (perm g E) := by simpa using le_tilde (K := K) (E := E) (B := perm g E)
  obtain ⟨Y, oY, dense, thin⟩ := exists_dense h (cT.union (cT.image g)) ((On _).sup (on_tilde (K := K) o (On.image o g)) (On.inr (On.image o g))) ht.1.le
  have mem := tilde_mem (K := K) (E := E) (B := perm g E)
  generalize tilde K E (perm g E) = D at *
  obtain ⟨U, u, u1, u2⟩ := b D Y E (E ⊔ Y) mem trivial trivial trivial δ hδ fun Ω _ x P y s pD pY pE _ near => by
    have p g {Z : L.Sub Unit} z := (s g (Z := Z) z).1
    have e g {Z : L.Sub Unit} z := (s g (Z := Z) z).2
    have on {Z : L.Sub Unit} (z : P Z) (o : On T Z) : On T (y Z) := (on_iff cT).2 fun g f => by rw [← e g z, On.fixed o f]
    have pc {Z} (z : P Z) : P (common k j Z) := P.finsetInf fun _ _ => p _ z
    have ec {Z} (z : P Z) : common k j (y Z) = y (common k j Z) := by simp only [common, y.map_finsetInf fun _ _ => p _ z, e _ z]
    have i : x (perm g E ⊓ E) = perm g (x E) ⊓ x E := eq_of_le_of_rk_le (x.map_perm g E ▸ x.inf_le ..) <| by
      simp [(On.indep (On.image o g) o h.disjoint.symm).rk_inf, (On.indep (On.image (x.on o) g) (x.on o) h.disjoint.symm).rk_inf]
    have pC := P.sup pD (p g pE)
    rw [y.map_sup pE pY]
    refine H _ _ _ (y D) (on pE o) (x.on o) (on pY oY) (by rwa [y.rk_eq pE]) (by simp [y.rk_eq pE]) ?_ ?_ ?_ ?_
    · rw [← e g pE, ← y.map_inf (p g pE) pE]; exact y.mono (P.inf (p g pE) pE) pD d
    · exact i ▸ (excess_mono₃ (x.mono d) le_rfl).trans ((excess_le_dist₂ ..).trans near)
    · rwa [ec pD, y.rk_eq (pc pD)]
    · rw [← e g pE, ← y.map_sup pD (p g pE), ec pC, y.exc_apply_apply (pc pC) pY]; exact thin j
  exact ⟨Y, oY, by nlinarith [rk_le_one Y, rk_nonneg Y], by nlinarith [deg.exc_le E u, rk_le_rk_add_excess (hull K E) U]⟩

theorem exists_split [Complete L'] (Λ : Power L L') [Λ.Termwise] (deg : Degree K c) (b : SeparabilityCondition K ⊤) {E : ℕ → L.Sub Unit}
    (o : ∀ m, On T (E m)) (h : Eigen (star Λ K) c T (Λ.lim E)) : ∃ Y, Split (star Λ K) c T (Λ.lim E) Y := by
  have cT := h.countable
  obtain ⟨g, d⟩ := Site.exists_disjoint cT cT
  obtain ⟨k, hk, -⟩ := exists_copies ℕ cT (cT.image g) cT d
  have eD : Λ.lim (fun m => tilde K (E m) (perm g (E m))) = tilde (star Λ K) (Λ.lim E) (perm g (Λ.lim E)) := by simp [tilde, deg.lim_hull Λ]
  have o2 := On.image h.on g
  obtain ⟨Y, y⟩ := exists_diagonal_pos (l := hyperfilter ℕ) (p := fun ε m Y => On T Y ∧
      2 * c * rk Y ≤ rk ((tilde K (E m) (perm g (E m)) ⊔ perm g (E m)) ⊓ Y) + ε ∧ rk (hull K (E m)) ≤ rk (E m ⊔ Y) + ε) (fun ε hε => by
    obtain ⟨j, δ, hδ, H⟩ := exists_near_split deg b cT hk hε
    have : rk (Λ.lim fun m => common k j (tilde K (E m) (perm g (E m)))) = c ^ j := by
      have p i (_ : i ∈ Finset.range j) := On.compl (On.image o2 (k i)) (hk.shared i)
      have := h.emb.rk_eq ((On _).finsetInf p)
      rw [h.emb.map_finsetInf p, rk_finsetInf_indep ((hk.indep o2 o2).set_pairwise _)] at this
      simp only [common, Λ.lim_finsetInf fun _ _ => trivial, Λ.lim_perm _ trivial, eD]
      simpa [perm_tilde, On.fixed h.on (hk.fix _), h.rk_eq] using this
    filter_upwards [(Λ.tendsto_rk E).eventually_const_le ((sub_lt_self c hδ).trans_eq h.rk_eq.symm),
      (Λ.tendsto_rk _).eventually_le_const (this.trans_lt (lt_add_of_pos_right _ hδ))] with m using H _ (o m))
    fun _ l h => ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
  have oY := Λ.on_lim trivial ((y 1 one_pos).mono fun _ h => h.1)
  have h1 := le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto ((Λ.tendsto_rk Y).const_mul (2 * c)) ((Λ.tendsto_rk _).add_const ε)
    ((y ε hε).mono fun _ h => h.2.1)
  have h2 := le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto (Λ.tendsto_rk fun m => hull K (E m)) ((Λ.tendsto_rk _).add_const ε)
    ((y ε hε).mono fun _ h => h.2.2)
  simp [eD, deg.lim_hull Λ, h.hull_eq] at h1 h2
  clear y eD; generalize Λ.lim Y = Y, Λ.lim E = E, star Λ K = K at *
  have rD := h.rk_tilde (On.compl o2 d)
  have lD := rk_mono (le_inf (le_tilde (K := K) (E := E) (B := perm g E)) inf_le_left)
  set D := tilde K E (perm g E)
  have key : exc D (Y ⊔ perm g E) + c * rk (E ⊓ Y) ≤ 0 := by
    have e1 := rk_sup_add_inf D (perm g E)
    have e2 := rk_sup_add_inf E Y
    rw [exc, (On.indep oY o2 d).rk_sup, show D ⊔ (Y ⊔ perm g E) = D ⊔ perm g E ⊔ Y by order]
    simp only [pow_unit, (On.indep o2 h.on d.symm).rk_inf, Emb.rk_eq, h.rk_eq] at rD lD e1 e2 ⊢
    linear_combination rk_sup_add_inf (D ⊔ perm g E) Y + e1 + c * e2 + rD + lD + h1 + mul_le_mul_of_nonneg_left h2 h.pos.le
  have := exc_nonneg D (Y ⊔ perm g E); have := rk_nonneg (E ⊓ Y); have := h.pos
  refine ⟨Y, h, oY, disjoint_iff.2 (rk_eq_zero.1 (by nlinarith)), fun {g'} d' => ?_⟩
  obtain ⟨p, f, e⟩ := Site.exists_glue₂ cT (cT.image g) 1 (g' * g⁻¹) d (by simpa [Set.image_image] using d')
  have e : perm p (perm g E) = perm g' E := perm_mul p g E ▸ On.congr h.on fun s m => by simpa using e _ ⟨s, m, rfl⟩
  simpa [D, perm_tilde, e, On.fixed h.on f, On.fixed oY f] using (perm p).mono (excess_eq_zero₂.1 (show exc D (Y ⊔ perm g E) = 0 by nlinarith))

end GaussianFoundations.Integers.Criterion
