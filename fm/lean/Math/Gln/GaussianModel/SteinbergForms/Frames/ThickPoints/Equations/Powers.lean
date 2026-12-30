import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Margins
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.KernelProducts
import Gln.GaussianModel.SteinbergForms.Frames.NarrowSystems.LayerFiltration

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Cell SteinbergRankThree.Including

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {E C D α : Cell G} {X Y A B Y' A' : Ω.Sub Unit} {M N : Sys Ω} {Z : Set Site} {T : Frame Ω G P} {ε : ℝ} {t w : Width}

theorem acts_cross (e : S.IsCell E) (a : v.field A) (b : v.field B) (x : X ≤ Y) (l : A ≤ B) :
    v.acts E Y B + v.acts E X A ≤ v.acts E Y A + v.acts E X B := by
  simpa only [sup_eq_left.2 x, inf_eq_right.2 x, sup_eq_right.2 l, inf_eq_left.2 l] using v.acts_sup_add_inf e a b Y X

theorem acts_inf_left (e : S.IsCell E) (a : v.field A') (o : On Z Y) (y : On Zᶜ Y') (o' : On Zᶜ A') :
    v.acts E (Y ⊓ Y') A' = v.acts E Y' A' * rk Y := by
  simpa only [pow_unit, inf_comm] using v.acts_inf_pow e a (Y := Y') (Q := Y) (by sites) (by sites)

theorem acts_const_mul (e : S.IsCell E) (c : v.const X) (a : v.field A) (a' : v.field A') (x : On Z X) (o : On Z A) (y : On Zᶜ Y') (o' : On Zᶜ A') :
    v.acts E (X ⊓ Y') (A ⊔ A') = v.acts E Y' A' * exc X A := by
  rw [inf_comm, sup_comm]
  simpa only [pow_unit] using v.acts_mul e a' c a y o' (by rwa [compl_compl]) (by rwa [compl_compl])

theorem acts_mul_le (e : S.IsCell E) (a : v.field A) (b : v.field B) (a' : v.field A') (oX : On Z X) (oY : On Z Y) (oA : On Z A) (oB : On Z B)
    (y : On Zᶜ Y') (o : On Zᶜ A') : v.acts E (Y ⊓ Y') (A ⊔ A') ≤ v.acts E (X ⊓ Y') (B ⊔ A') + (exc Y X + exc B A) * v.acts E Y' A' := by
  have f := Class.sup _ a a'
  have g := Class.sup _ (Class.sup _ b a) a'
  have h₀ := v.acts_mono e f f (inf_le_inf_right Y' (le_sup_left (a := Y) (b := X))) le_rfl
  have h₁ := v.acts_cross e a' f (inf_le_inf_right Y' (le_sup_right (a := Y) (b := X))) le_sup_right
  have h₂ := v.acts_cross e f g (inf_le_inf_right Y' (le_top (a := X))) (by order)
  have h₃ := v.acts_mono e g (Class.sup _ b a') (le_refl (X ⊓ Y')) (by order)
  rw [v.acts_inf_left e a' oX y o, v.acts_inf_left e a' (Class.sup _ oY oX) y o] at h₁
  rw [v.acts_const_mul e (Class.top _) a a' (Class.top _) oA y o,
    v.acts_const_mul e (Class.top _) (Class.sup _ b a) a' (Class.top _) (Class.sup _ oB oA) y o] at h₂
  simp only [exc, top_sup_eq] at h₂ ⊢; linarith

theorem excess_jets_split (m : T ∈ v.frames) (f : S.Fits T E) {C} (l : C ≤ E) (a : v.dom T A) (a' : v.dom T A') (t : On T.sitesᶜ Y) (o : On Z Y)
    (y : On Zᶜ Y') (o' : On Zᶜ A') : exc (Y ⊓ Y' ⊓ T.space) (v.jets T E (A ⊔ A')) ≤
      rk Y * exc (Y' ⊓ T.space) (v.jets T C A') + exc (Y ⊓ T.K v.pt C) (v.jets T E (A ⊔ A')) := by
  have u : On (T.sites ∪ Zᶜ)ᶜ Y := On.mono (On.inter t o) (by simp)
  have r := excess_inf_sup_of_on_compl₂ (Class.inf _ (On.inr y) (On.inl T.on_space)) (v.on_jets m (f.mono l) a' o') u (Class.bot _)
  rw [sup_bot_eq, excess_bot₂, mul_comm] at r
  refine (excess_triangle₄ _ (Y ⊓ v.jets T C A') _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [← r, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2 <;> order
  · have := v.jets_mono m f a' (Class.sup _ a a') le_sup_right
    rw [v.jets_of_le m f a' l, pow_unit, inf_comm Y, Indep.sup_inf ⟨_, v.on_jets m f a' o', u⟩ ⟨_, On.inl (T.on_K ..), u⟩]
    exact sub_le_sub_right (rk_mono (by order)) _

theorem acts_vanishes_mul (e : S.IsCell E) (l : C ≤ E) (h : v.Vanishes (E - C) Y A) (a : v.field A') (o : On Z Y) (y : On Zᶜ Y') (o' : On Zᶜ A') :
    E.area * v.acts E (Y ⊓ Y') (A ⊔ A') ≤ rk Y * (C.area * v.acts C Y' A') := by
  obtain ⟨b, h⟩ := h
  refine (eventually_const (f := v.fresh)).1 ?_
  filter_upwards [v.fresh_mem, v.fresh_fits e.1, v.fresh_dom b, v.fresh_dom a, v.fresh_off Y, v.fresh_off Y', h] with T m f b a t t' h
  have s := v.excess_jets_split m f l b a t o y o'
  have h := h C E f le_rfl
  have h₁ := v.excess_jets_eq_acts m f (Class.sup _ b a) (Class.inf _ t t')
  have h₂ := v.excess_jets_eq_acts m (f.mono l) a t'
  simp only [pow_unit] at h h₁ h₂
  rw [h₁, h₂, excess_eq_zero₂.2 (h.trans (v.jets_mono m f b (Class.sup _ b a) le_sup_left))] at s
  exact le_of_mul_le_mul_left (by linarith) T.unit_pos

noncomputable def failure (E : Cell G) (M : Sys Ω) : ℝ := v.acts E M.source M.kernel

theorem failure_sys (e : S.IsCell E) (a : v.field A) (Y) : v.failure E (sys Y A) = v.acts E Y A := by
  obtain ⟨g, s, k⟩ := Sys.exists_perm Y A
  rw [failure, s, k, v.acts_perm e a]

omit [IsRich Ω] in
theorem exists_equation_off (m : v.field M.kernel) (c : Z.Countable) :
    ∃ (Y A : _) (U : Set Site), U.Countable ∧ Disjoint Z U ∧ On U Y ∧ On U A ∧ v.field A ∧ sys Y A = M := by
  obtain ⟨Y, A, U, u, d, y, a, rfl⟩ := M.exists_off c
  exact ⟨Y, A, U, u, d, y, a, by simpa using m, rfl⟩

def equations : Submonoid (Sys Ω) where
  carrier := {M | v.field M.kernel}
  one_mem' := by simp [Sys.one_def]
  mul_mem' {M N} := by
    obtain ⟨_, _, _, _, _, -, a, b, c, d, rfl, rfl⟩ := M.exists_pair N
    simpa [sys_mul a b c d] using v.field.sup

variable {v}

theorem failure_still_mul {V} (b : v.field B) (p : t.Pos) (n : V ∈ 𝓝 1) (h : ∀ E : Cell G, E.supp ⊆ V → E.peak ≤ t → v.acts E B B ≤ ε) :
    ∀ᶠ D in G.plateau ((16 * G.m : ℝ)⁻¹ • t), ∀ {E C M}, S.IsCell E → C ≤ E → E - C ≤ D → M ∈ v.equations →
      E.area * v.failure E (sys B B * M) ≤ C.area * v.failure C M + 4 * ε * (E.area * v.failure E M) := by
  have := G.m_pos
  have δ : 0 < (16 * G.m : ℝ)⁻¹ := by positivity
  have := SteinbergRankThree.plateau_neBot (G := G) one_pos
  obtain ⟨f, r, s, cell, k⟩ := ((plateau_lower (add_pos δ δ).le).and
    (eventually_plateau.1 ((plateau_support n).and ((S.plateau_isCell p).and (plateau_peak p))))).exists
  obtain ⟨W, w, i⟩ := (cube f).exists_margin_lower δ
  filter_upwards [plateau_support w, plateau_peak (p.smul δ)] with D small peak E C M e le sub m
  replace i := (i p small peak.le).2
  have l := scale_mono t ((cube f).lower_le_self ((16 * G.m : ℝ)⁻¹ + (16 * G.m : ℝ)⁻¹))
  replace r : (t • cube f).area ≤ 2 * (t • (cube f).lower ((16 * G.m : ℝ)⁻¹ + (16 * G.m : ℝ)⁻¹)).area := by
    have := G.vol_pos p
    grw [area_scale p, area_scale p, ← r]; exact le_of_eq (by field)
  generalize t • (cube f).lower _ = α, t • cube f = Θ at *
  have h₁ := h Θ s k.le
  have h₂ := h α ((supp_subset l).trans s) ((peak_mono l).trans k.le)
  obtain ⟨Z, cZ, o⟩ := exists_on B
  obtain ⟨Y', A', U, u, dU, y', a', a, rfl⟩ := v.exists_equation_off m cZ
  obtain ⟨T, m, f, -, dis⟩ := v.exists_fits_off (cZ.union u) cell.1 0
  obtain ⟨Q, cQ, oQ, bot, top, rQ⟩ := v.exists_compl_K m (f.mono l) (cZ.union u) dis
  have d : v.dom T B := ⟨b, by sites⟩
  have k := v.field_K m α
  have j := v.field_jets m (f.mono l) d
  have oK := T.on_K v.pt α
  have oX : On Uᶜ (B ⊓ Q ⊓ v.jets T Θ B) := by sites [v.on_jets m f d o]
  have main := v.acts_mul_le (Y := B ⊓ Q) (Y' := Y') e (Class.sup _ b k) j a oX (by sites) (by sites) (by sites [v.on_jets m (f.mono l) d o]) (by sites) (by sites)
  have shift := v.acts_vanishes_mul (Y' := Y') e le ((v.vanishes_jets m f (f.mono l) i d).mono sub inf_le_right le_rfl j) a oX (by sites) (by sites)
  have pad := v.acts_const_mul (Y' := B ⊓ Y') e cQ k (Class.sup _ b a) oQ (by sites) (by sites) (by sites)
  have src : exc (B ⊓ Q) (B ⊓ Q ⊓ v.jets T Θ B) ≤ T.unit * Θ.area * v.acts Θ B B := by
    rw [Hulls.excess_self_inf₃, ← v.excess_jets_eq_acts m f d d.2, pow_unit]
    exact excess_mono₃ (inf_le_inf_left _ (top ▸ le_sup_right)) le_rfl
  have tgt : exc (v.jets T α B) (B ⊔ T.K v.pt α) ≤ 2 * (T.unit * α.area * v.acts α B B) :=
    v.dist_jets_mark m (f.mono l) d ▸ (excess_mono₃ le_rfl (by rw [Frame.mark, pow_unit]; order)).trans (excess_le_dist₂ ..)
  rw [inf_left_comm, sup_left_comm, ← inf_assoc, ← sup_assoc, excess_eq_rank_sub_rank_inf₂, inf_comm Q, bot, rk_bot, _root_.sub_zero, rQ] at pad
  have rank : rk (B ⊓ Q ⊓ v.jets T Θ B) ≤ T.unit * α.area := rQ ▸ rk_mono (inf_le_left.trans inf_le_right)
  have u := T.unit_pos
  have q : 0 < α.area := by linarith [cell.pos]
  have := v.acts_nonneg E Y' A'; have := v.acts_nonneg C Y' A'; have := v.acts_nonneg Θ B B; have := C.area_nonneg; have := e.pos
  have same : C.area * v.failure C (sys Y' A') = C.area * v.acts C Y' A' := by
    obtain rfl | z := eq_or_ne C 0
    exacts [by simp, by rw [v.failure_sys (e.mono le z) a]]
  rw [same, sys_mul_of_disjoint dU o o y' a', v.failure_sys e a, v.failure_sys e (v.field.sup b a)]
  grw [pad, src, tgt, r, h₁, h₂] at main
  grw [rank] at shift
  exact le_of_mul_le_mul_right (by linear_combination E.area * main + shift) (mul_pos u q)

theorem failure_pow_le {V} (b : v.field B) (p : t.Pos) (n : V ∈ 𝓝 1) (e : 0 < ε) (one : 4 * ε ≤ 1) (h : ∀ E : Cell G, E.supp ⊆ V → E.peak ≤ t → v.acts E B B ≤ ε)
    {k : ℕ} (q : w.Pos) (l : ∀ i, 32 * G.m * w i ≤ k * t i) : ∀ᶠ E in G.plateau w, v.failure E (sys B B ^ (2 * k)) ≤ (16 * ε) ^ k := by
  have := G.m_pos
  have s := p.smul (show 0 < (16 * G.m : ℝ)⁻¹ by positivity)
  replace l i : 2 * w i ≤ k * ((16 * G.m : ℝ)⁻¹ • t) i := by rw [Pi.smul_apply, smul_eq_mul]; field_simp; linarith [l i]
  have step := failure_still_mul b p n h
  generalize (16 * G.m : ℝ)⁻¹ • t = t at s l step
  rw [eventually_plateau] at step ⊢
  filter_upwards [step, eventually_plateau.1 (S.plateau_isCell q)] with f step cell
  let E (j : ℕ) := w • cube f ⊓ t • simplex (j • f)
  have := cell.pos
  have main (i j : ℕ) : (4 * ε) ^ j * ((E j).area * v.failure (E j) (sys B B ^ i)) ≤ (8 * ε) ^ i * (w • cube f).area := by
    induction i using Nat.strong_induction_on generalizing j with | _ i ih
    obtain z | z := eq_or_ne (E j) 0
    · rw [z, area_zero, zero_mul, mul_zero]; positivity
    have c := cell.mono inf_le_left z
    obtain _ | i := i
    · have := c.pos
      grw [_root_.pow_zero, Sys.one_def, v.failure_sys c (Class.bot _), v.acts_le_rk c (Class.bot _), rk_le_one, one, one_pow]
      simpa using area_mono inf_le_left
    obtain _ | j := j
    · exact (z (le_zero.1 (inf_le_right.trans (by simp)))).elim
    have h := step (C := E j) c (inf_le_inf_left _ (scale_mono _ (simplex_mono (succ_nsmul f j ▸ le_self_add))))
      (by grw [inf_sub_inf_le, ← scale_sub s, succ_nsmul, simplex_add_sub_le, simplex_le_cube]) (pow_mem (show sys B B ∈ v.equations from Sys.kernel_mem_sys.2 b) i)
    rw [← _root_.pow_succ'] at h
    linear_combination (4 * ε) ^ (j + 1) * h + 4 * ε * (ih i i.lt_succ_self j + ih i i.lt_succ_self (j + 1))
  replace main := main (2 * k) k
  rw [show E k = w • cube f from inf_eq_left.2 fun ⟨u, a⟩ m => by
    have ⟨pos, m⟩ := (mem_scale_cube q).1 m
    have lt i : a i / t i < k * f u / 2 := (div_lt_iff₀ (s i)).2 (by nlinarith [m i, l i, f.nonneg u])
    rw [← s.isUnit.mul_div_cancel a, mul_mem_scale s]
    exact mem_simplex.2 ⟨pos.div s, by simp; linarith [lt 0, lt 1]⟩, pow_mul (8 * ε), show (8 * ε) ^ 2 = 4 * ε * (16 * ε) by ring, mul_pow (4 * ε)] at main
  exact le_of_mul_le_mul_left (by linarith) (show 0 < (4 * ε) ^ k * (w • cube f).area by positivity)

theorem le_failure_K [S.Generating] {g : Profile G} (m : T ∈ v.frames) (f : S.Fits T α) (p : t.Pos) (s : tsupport g ⊆ S.nhd)
    (i : ∀ u ∈ α.supp, ∀ w ∈ α.supp, (u⁻¹ * w, (7 : ℝ) • α.peak) ∈ t • cube g) (e : S.IsCell E) (k : ℕ) :
    (T.unit * α.area) ^ k * (E.area - (t • cube (k • g) ⊓ E).area) ≤ E.area * v.failure E (sys (T.K v.pt α) (T.K v.pt α) ^ k) := by
  have small (j : ℕ) : (t • cube (j • g)).supp ⊆ S.nhd := by
    grw [supp_scale_subset, supp_cube_subset, ← s]; exact closure_mono fun u n z => n (by simp [z])
  obtain ⟨T₀, m₀, e₀, f₀, c⟩ := (v.fresh_mem.and <| (v.fresh_fits e.1).and <| (v.fresh_fits f.small).and
    ((Set.finite_Iic k).eventually_all.2 fun j _ => v.fresh_fits (small j))).exists
  obtain ⟨N, Y, A, n, oN, oY, a, r, eq, l⟩ : ∃ N Y A, v.const N ∧ On T₀.sitesᶜ N ∧ On T₀.sitesᶜ Y ∧ v.dom T₀ A ∧ exc N A = (T.unit * α.area) ^ k ∧
      sys Y A = sys (T.K v.pt α) (T.K v.pt α) ^ k ∧ N ⊓ T₀.K v.pt (t • cube (k • g)) ≤ Y ⊓ T₀.space ⊔ v.jets T₀ E A := by
    induction k with
    | zero => exact ⟨⊤, ⊤, ⊥, by simpa [Sys.one_def] using le_sup_of_le_left (T₀.K_le ..)⟩
    | succ k ih =>
      obtain ⟨N, Y, A, n, oN, oY, a, r, eq, l⟩ := ih fun j l => c j (Nat.le_succ_of_le l)
      obtain ⟨R, u, sub, rN, rY, rA⟩ := Site.exists_large ((Site.eventually_subset T₀.countable).and <| (eventually_on N).and <|
        (eventually_on Y).and (eventually_on A))
      obtain ⟨L, m, f, unit, same, d⟩ : ∃ L ∈ v.frames, S.Fits L α ∧ L.unit = T.unit ∧ sys (L.K v.pt α) (L.K v.pt α) = sys (T.K v.pt α) (T.K v.pt α) ∧
          Disjoint R L.sites :=
        let ⟨σ, _, d⟩ := exists_copy Set.countable_empty T.countable u (by simp); ⟨T.move σ, v.move_mem m σ, f.move σ, rfl, sys_perm .., d⟩
      have oL := L.on_space; have oK := L.on_K v.pt α; have oJ := v.on_jets m₀ e₀ a rA
      have d₀ := d.mono_left sub
      have K := v.dom_K m d₀ α
      refine ⟨N ⊓ L.space, Y ⊓ L.K v.pt α, _, v.const.inf n (v.const_space m), by sites, by sites, Class.sup _ a K, ?_, ?_, ?_⟩
      · rw [excess_inf_sup_of_on_compl₂ rN rA (by sites) (by sites), r, S.exc_K f, unit, _root_.pow_succ]
      · rw [← sys_mul_of_disjoint d rY rA oK oK, eq, same, _root_.pow_succ]
      have gen := v.multiplies m₀ m p f₀ f (succ_nsmul g k ▸ c _ Set.self_mem_Iic) d₀ i
      have x := Indep.inf_sup (R := N) (Q := T₀.D L α) (Q' := T₀.K v.pt (t • cube (k • g)) ⊓ L.K v.pt α) (by sites [T₀.on_D L α])
        (by sites [T₀.on_K v.pt (t • cube (k • g))])
      have y := Indep.inf_sup (R := L.K v.pt α) (Q := Y ⊓ T₀.space) (Q' := v.jets T₀ E A) (by sites [T₀.on_space]) (by sites)
      rw [v.jets_sup m₀ e₀ a K, v.jets_K m₀ e₀ m d₀ f₀ f, succ_nsmul]
      clear * - gen x y l; order
  have x := v.excess_inf_space_jets m₀ (e₀.mono (inf_le_right (a := t • cube (k • g)))) a n oN
  have y := v.excess_jets_eq_acts m₀ e₀ a oY
  have z := Hulls.excess_le_add_inf₂ (N ⊓ T₀.space) (v.jets T₀ E A) (v.jets T₀ (t • cube (k • g) ⊓ E) A)
  have le : N ⊓ T₀.space ⊓ v.jets T₀ (t • cube (k • g) ⊓ E) A ≤ Y ⊓ T₀.space ⊔ v.jets T₀ E A := by
    have b := Class.inf _ (v.dom_const n oN) a
    have lo := v.K_le_jets T₀ E (N ⊓ A)
    have hi := v.jets_const m₀ e₀ n oN ▸ v.jets_mono m₀ e₀ b (v.dom_const n oN) inf_le_left
    have mono := v.jets_mono m₀ e₀ b a inf_le_right
    rw [inf_right_comm, ← v.inf_jets_inf m₀ (e₀.mono inf_le_right) n oN a, v.jets_of_le m₀ e₀ b inf_le_right, S.K_inf_eq (c k Set.self_mem_Iic) e₀]
    simp only [Frame.mark, pow_unit] at lo hi ⊢
    have p := (Frame.off_indep_K v.pt (t • cube (k • g)) oN).inf_sup (Frame.off_indep_K v.pt E oN)
    have q := sup_inf_assoc_of_le (N ⊓ T₀.space) lo
    have r := sup_inf_assoc_of_le (T₀.K v.pt (t • cube (k • g)) ⊔ T₀.K v.pt E) (inf_le_left : N ⊓ v.jets T₀ E (N ⊓ A) ≤ N)
    clear * - lo hi mono p q r l; order
  rw [pow_unit] at y
  grw [le, Jets.excess_sup_self₈, x, y, v.excess_inf_space_jets m₀ e₀ a n oN, r] at z
  rw [← eq, v.failure_sys e a.1]
  exact le_of_mul_le_mul_left (by linarith) T₀.unit_pos

theorem failure_mul_le (e : S.IsCell E) (b : v.field B) (m : M ∈ v.equations) : v.failure E (sys B B * M) ≤ exc ⊤ B * v.failure E M := by
  obtain ⟨Z, c, o⟩ := exists_on B
  obtain ⟨Y, A, U, -, d, oY, oA, a, rfl⟩ := v.exists_equation_off m c
  rw [sys_mul_of_disjoint d o o oY oA, v.failure_sys e a, v.failure_sys e (v.field.sup b a), mul_comm,
    ← v.acts_const_mul e (Class.top _) b a (Class.top _) o (by sites) (by sites)]
  exact v.acts_mono e (v.field.sup b a) (v.field.sup b a) (by simp) le_rfl

theorem failure_of_into (e : S.IsCell E) (t : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (x : (sys ⊤ B).Over v.const v.field) (p : 0 < ε)
    (h : Into v.const ε (v.pad T α) (sys ⊤ B)) (m : M ∈ v.equations) :
    v.failure E (sys (T.K v.pt α) (T.K v.pt α) * M) ≤ T.unit * α.area * (v.failure E (sys B B * M) / exc ⊤ B + 3 * ε * v.failure E M) := by
  have ⟨_, b, pos⟩ := Sys.over_sys.1 x
  obtain ⟨Z, c, sub, o⟩ := Site.exists_large ((Site.eventually_subset T.countable).and (eventually_on B))
  obtain ⟨Y, A, U, u, d, oY, oA, a, rfl⟩ := v.exists_equation_off m c
  have oT := On.mono T.on_space sub; have oK := On.mono (T.on_K v.pt α) sub
  obtain ⟨Q, Q', F, q, q', q0, -, oQ, oQ', rank, k, oF, im, -, -, near⟩ := h.exists_spectators (δ := 3 * ε) v.rich v.const_swaps (v.over_pad t f z) x
    (by linarith) u c d.symm ⟨oT, oK, Class.top _, o⟩
  have K := v.field_K t α
  have n := v.const.inf (v.const_space t) q
  have pre : v.field (F.preimage B) := Class.HasMap.preimage (v.const_le k) b
  have oP : On Uᶜ (F.preimage B) := Class.HasMap.preimage oF (by sites)
  have pQ : 0 < rk Q := (rk_nonneg Q).lt_of_ne' (by simpa)
  have main := v.acts_mul_le (Z := Uᶜ) (Y := T.K v.pt α ⊓ Q) (X := T.space ⊓ Q ⊓ F.preimage B) (Y' := Y) e (v.field.inf K (v.const_le q))
    (v.field.inf (v.const_le n) pre) a (by sites) (by sites) (by sites) (by sites) (by sites) (by sites)
  have lo : v.acts E (T.K v.pt α ⊓ Y) (T.K v.pt α ⊔ A) * rk Q ≤ v.acts E (T.K v.pt α ⊓ Q ⊓ Y) (T.K v.pt α ⊓ Q ⊔ A) := by
    rw [← v.acts_inf_left e (v.field.sup K a) oQ (by sites) (by sites)]
    exact v.acts_mono e (v.field.sup K a) (v.field.sup (v.field.inf K (v.const_le q)) a) (by order) (by order)
  have hi : v.acts E (T.space ⊓ Q ⊓ F.preimage B ⊓ Y) (T.space ⊓ Q ⊓ F.preimage B ⊔ A) ≤ v.acts E (B ⊓ Y) (B ⊔ A) * rk Q' := by
    have i := inf_sup_pow (X := T.space ⊓ Q) (X' := F.preimage B) (Q := A) (by sites) (by sites)
    rw [pow_unit] at i
    refine (v.acts_mono e (v.field.sup (v.field.inf (v.const_le n) pre) a) (v.field.inf (v.const_le n) (v.field.sup pre a)) le_rfl (by order)).trans ?_
    rw [acts_inf_source e n (v.field.sup pre a) (by order), ← preimage_sup (by sites) (by sites), v.acts_preimage e (v.field.sup b a) k,
      ← v.acts_inf_left e (v.field.sup b a) oQ' (by sites) (by sites)]
    refine v.acts_mono e (v.field.sup b a) (v.field.sup b a) ?_ le_rfl
    rw [top_inf_eq] at im
    grw [Lin.Map.image_le_iff, F.preimage_inf, F.preimage_inf, ← le_preimage (B := Y) (by sites), ← Lin.Map.image_le_iff.1 im, inf_assoc]
  have := v.acts_nonneg E Y A
  rw [inf_right_comm, inf_of_le_right (T.K_le ..)] at near
  grw [← lo, hi, ← dist_eq_excess_add_excess, near, (eq_div_iff pos.ne').2 ((mul_comm ..).trans rank.symm), S.exc_K f] at main
  rw [sys_mul_of_disjoint d o o oY oA, sys_mul_of_disjoint d oK oK oY oA, v.failure_sys e a, v.failure_sys e (v.field.sup b a), v.failure_sys e (v.field.sup K a)]
  linear_combination (norm := (apply le_of_eq; field)) main / rk Q

theorem Has.le_failure_pow {g : Profile G} {u : Width} {j} {k : ℕ} (h : v.Has 50⁻¹ u α (sys ⊤ B)) [S.Generating] (p : t.Pos) (s : tsupport g ⊆ S.nhd)
    (one : ∀ u, g u ≤ 1) (i : ∀ u ∈ α.supp, ∀ w ∈ α.supp, (u⁻¹ * w, (7 : ℝ) • α.peak) ∈ t • cube g) (q : w.Pos) (z : k ≠ 0) (l : 8 * k * t j ≤ w j) :
    ∀ᶠ E in G.plateau w, (exc ⊤ B / 2) ^ k / 4 ≤ v.failure E (sys B B ^ k) := by
  obtain ⟨T, m, -, f, into⟩ := h.into 48⁻¹ (by norm_num)
  have ⟨_, b, pos⟩ := Sys.over_sys.1 h.over
  have big : ∀ᶠ E : Cell G in G.plateau w, G.vol w * volume.real E.supp ≤ 2 * E.area := eventually_plateau.2 <| (plateau_slopes one_pos).mono fun f h => by
    have := G.vol_pos q
    grw [measureReal_mono ((supp_scale_subset w _).trans (supp_cube_subset f)) f.hasCompactSupport.measure_ne_top, h.2, area_scale q]; linarith
  filter_upwards [big, S.plateau_isCell q, plateau_peak q] with E big e peak
  have small : G.vol (t • cube ((2 * k) • g) ⊓ E).peak ≤ 4⁻¹ * G.vol w := by
    refine (G.vol_mono (b := Pi.mulSingle j 4⁻¹ * w) (peak_nonneg (t • cube ((2 * k) • g) ⊓ E)) (peak_le (fun i => ?_) fun u a ⟨x, y⟩ i => ?_)).trans ?_
    · obtain rfl | n := eq_or_ne i j <;> simp [(q i).le, *]
    · obtain rfl | n := eq_or_ne i j
      · have := ((mem_scale_cube p).1 x).2 i
        simp at this ⊢; nlinarith [one u, mul_nonneg k.cast_nonneg (p i).le]
      · simpa [n, peak] using Cell.le_peak y i
    · rw [G.vol_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_of_le_one (by norm_num) (by norm_num) G.m_pos.ne')) (G.vol_pos q).le
      fin_cases j <;> simp [DimGroup.vol]
  have start := le_failure_K m f p s i e (2 * k)
  have step {M} := failure_of_into (M := M) e m f h.ne_zero h.over (by norm_num) into
  have := G.vol_pos q
  have μ := mul_pos T.unit_pos (area_pos.2 h.ne_zero)
  have eK : _ ∈ v.equations := (Sys.kernel_mem_sys (N := T.K v.pt α)).2 (v.field_K m α)
  have eB : sys B B ∈ v.equations := Sys.kernel_mem_sys.2 b
  generalize sys (T.K v.pt α) (T.K v.pt α) = K, T.unit * α.area = c at *
  grw [Cell.area_le (_ ⊓ E), small, mul_assoc, measureReal_mono (supp_subset inf_le_right) E.isCompact_supp.measure_ne_top, big] at start
  let y n := v.failure E (sys B B ^ n) / exc ⊤ B ^ n
  have anti : Antitone y := antitone_nat_of_succ_le fun n => by
    simp only [y]; grw [_root_.pow_succ' (sys B B), failure_mul_le e b (pow_mem eB n)]; exact le_of_eq (by field)
  have y0 : 0 ≤ y k := div_nonneg (v.acts_nonneg ..) (by positivity)
  have main (i n : ℕ) : v.failure E (K ^ i * sys B B ^ n) ≤ c ^ i * exc ⊤ B ^ n * ((17 / 16) ^ i * y k + 16 ^ k / 16 ^ n * 8⁻¹ ^ i) := by
    induction i generalizing n with
    | zero =>
      simp only [_root_.pow_zero, one_mul, mul_one]
      rw [← div_le_iff₀' (by positivity)]
      obtain l | l := le_total k n
      · exact le_add_of_le_of_nonneg (anti l) (by positivity)
      refine le_add_of_nonneg_of_le y0 ((anti n.zero_le).trans (le_trans ?_ ((one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num) l))))
      simpa [y, Sys.one_def, v.failure_sys e] using v.acts_le_rk (ι := Unit) e (Class.bot _) ⊤
    | succ i ih =>
      grw [_root_.pow_succ' K, mul_assoc K, step (mul_mem (pow_mem eK i) (pow_mem eB n)), mul_left_comm (sys B B), ← _root_.pow_succ', ih, ih]
      exact le_of_eq (by simp only [_root_.pow_succ]; field)
  replace main := main (2 * k) 0
  have := e.pos
  simp only [_root_.pow_zero, mul_one, div_one] at main
  grw [main, pow_mul (8⁻¹ : ℝ), ← mul_pow 16, pow_le_of_le_one (a := (16 * 8⁻¹ ^ 2 : ℝ)) (by norm_num) (by norm_num) z, pow_mul (17 / 16 : ℝ),
    show (17 / 16 : ℝ) ^ 2 ≤ 2 by norm_num] at start
  rw [div_pow]
  linear_combination (norm := (apply le_of_eq; simp only [y]; field)) start * (exc ⊤ B ^ k / (2 ^ k * c ^ (2 * k) * E.area))

end SteinbergForms.Variety.Var
