import Gln.Motives.AbelianVarieties.Shtukas.Theta.ProofSteps
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Product
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Theta.Sections
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Finset

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n q : ℕ} {s θ η : ℝ}

theorem unit_pos (h : 0 < s) : 0 < unit ℓ ι n s := by
  have := hℓ.out.pos
  have := Fintype.card_pos (α := Tors ℓ ι n)
  unfold unit; positivity

theorem card_mul : Fintype.card (Tors ℓ ι n) * s = ℓ ^ Fintype.card ι * unit ℓ ι n s := by
  have := hℓ.out.pos
  unfold unit; field_simp

theorem card_cls (hn : n ≠ 0) : (#{a : Tors ℓ ι n | cls a = 0} : ℝ) * s = unit ℓ ι n s := by
  let f : Tors ℓ ι n →+ (ι → ZMod ℓ) := AddMonoidHom.compLeft (ZMod.castHom (dvd_pow_self ℓ hn) (ZMod ℓ) : _ →+ _) ι
  have e (a) : cls a = f a := funext fun k => by simp [cls, f]
  have su : Function.Surjective f := (ZMod.castHom_surjective (dvd_pow_self ℓ hn)).comp_left
  have h := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 su, AddSubgroup.card_top] at h
  have k : Nat.card f.ker = #{a : Tors ℓ ι n | cls a = 0} := Nat.subtype_card _ (by simp [e])
  have := hℓ.out.pos
  rw [unit, ← Nat.card_eq_fintype_card, ← h, k]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Nat.cast_mul, Nat.cast_pow]
  field_simp

theorem card_window (m : ℕ) (L : ℝ) (hq : 0 < q) (hη : 0 ≤ η) :
    (#{j ∈ range m | L ≤ ((j : ℕ) / q : ℝ) ∧ (j / q : ℝ) < L + η} : ℝ) ≤ η * q + 1 := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have : {j ∈ range m | L ≤ ((j : ℕ) / q : ℝ) ∧ (j / q : ℝ) < L + η} ⊆ Ico ⌈L * q⌉₊ (⌈L * q⌉₊ + ⌈η * q⌉₊) := fun j h => by
    simp only [mem_filter, le_div_iff₀ hq', div_lt_iff₀ hq'] at h
    refine mem_Ico.2 ⟨Nat.ceil_le.2 h.2.1, Nat.cast_lt (α := ℝ).1 ?_⟩
    push_cast; linarith [Nat.le_ceil (L * q), Nat.le_ceil (η * q), h.2.2]
  refine (Nat.cast_le.2 (card_le_card this)).trans ?_
  simpa using (Nat.ceil_lt_add_one (by positivity : 0 ≤ η * q)).le

variable (ι) in
def width (q : ℕ) : ℝ := 2 * (Fintype.card ι + 1) * q

theorem width_pos (hq : 0 < q) : 0 < width ι q := by unfold width; positivity

variable {G : Germs (Tors ℓ ι n)}

theorem grid_len (hq : 0 < q) : (grid G q s).m * (grid G q s).η = width ι q * s := by
  simp only [grid, width]; push_cast; field_simp

theorem grid_rank (h : 0 < G.D) : G.D * (grid G q s).κ = width ι q * unit ℓ ι n s := by
  simp only [grid, width]; field_simp

theorem grid_property_holds (h : 0 < G.D) (hq : 0 < q) (hs : 0 < s) : (grid G q s).HasPositiveParameters := by
  have := unit_pos (ℓ := ℓ) (ι := ι) (n := n) hs
  constructor <;> simp only [grid] <;> positivity

def InValue (q : ℕ) (θ η : ℝ) (a : Tors ℓ ι n) (j : ℕ) : Prop :=
  cls a = 0 ∧ (Fintype.card ι + 1) * q + θ ≤ (j / q : ℝ) ∧ (j / q : ℝ) < (Fintype.card ι + 1) * q + θ + η

theorem sum_le {f : Tors ℓ ι n → ℕ → ℝ} {α β : ℝ} (hn : n ≠ 0) (hq : 0 < q) (hs : 0 < s) (hη : 0 ≤ η) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (h₁ : ∀ a j, InValue q θ η a j → f a j ≤ α) (h₂ : ∀ a j, ¬InValue q θ η a j → f a j ≤ β) :
    (grid G q s).η * ∑ a, ∑ j ∈ range (grid G q s).m, f a j ≤
      unit ℓ ι n s * ((η + 1 / q) * α + width ι q * ℓ ^ Fintype.card ι * β) := by
  set L : ℝ := (Fintype.card ι + 1) * q + θ
  have b (a j) : f a j ≤ (if cls a = 0 then 1 else 0) * ((if L ≤ (j / q : ℝ) ∧ (j / q : ℝ) < L + η then 1 else 0) * α) + β := by
    split_ifs with u v
    · linarith [h₁ a j ⟨u, v⟩]
    · linarith [h₂ a j fun k => v k.2]
    all_goals linarith [h₂ a j fun k => u k.1]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun j _ => b a j)
    (div_nonneg hs.le q.cast_nonneg)).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_boole, sum_const, card_range, card_univ, nsmul_eq_mul]
  have w := card_window (grid G q s).m L hq hη
  have u := unit_pos (ℓ := ℓ) (ι := ι) (n := n) hs
  rw [mul_add, mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · grw [w]; rw [← card_cls hn]; exact le_of_eq (by field_simp)
  · have k : ((grid G q s).m : ℝ) * (s / q) = _ := grid_len (G := G) (s := s) hq
    linear_combination (Fintype.card (Tors ℓ ι n) * β) * k + (width ι q * β) * card_mul (ℓ := ℓ) (ι := ι) (n := n) (s := s)

variable {W : HeightedPlaceSystem} {V : Type} [AddCommGroup V] [Finite V] {m : Cosets ℓ ι} {S S' : ℕ → W.L V}
  {P P' : W.L (V × (ι → V))} {a : Tors ℓ ι n} {j : ℕ}

theorem cond_value (h : InValue q θ η a j) : cond W m q θ η S P a j = W.map (γ V a) P := by
  simp only [cond, h.1, not_lt.2 h.2.1, h.2.2, ↓reduceIte]

theorem cond_other (h : ¬InValue q θ η a j) (P P') : cond W m q θ η S P a j = cond W m q θ η S P' a j := by
  unfold cond
  split_ifs with u v w <;> first | rfl | exact (h ⟨u, not_lt.1 v, w⟩).elim

theorem cond_sum {g : W.L (V × (ι → V)) → W.L (V × (ι → V)) → ℝ} {α β : ℝ} (hn : n ≠ 0) (hq : 0 < q) (hs : 0 < s)
    (hη : 0 ≤ η) (hα : 0 ≤ α) (hβ : 0 ≤ β) (inv : ∀ e X Y, g (W.map e X) (W.map e Y) = g X Y) (self : ∀ X, g X X = 0)
    (h₁ : g P P' ≤ α) (h₂ : ∀ j < 2 * q ^ 2, g (W.inl _ (S j)) (W.inl _ (S' j)) ≤ β) :
    (grid G q s).η * ∑ a : Tors ℓ ι n, ∑ j ∈ range (grid G q s).m, g (cond W m q θ η S P a j) (cond W m q θ η S' P' a j) ≤
      unit ℓ ι n s * ((η + 1 / q) * α + width ι q * ℓ ^ Fintype.card ι * β) := by
  refine sum_le (θ := θ) hn hq hs hη hα hβ (fun a j h => by rwa [cond_value h, cond_value h, inv]) fun a j h => ?_
  rw [cond, cond, inv]
  split_ifs with u v w x
  exacts [(self _).trans_le hβ, (h ⟨u, not_lt.1 v, w⟩).elim, (self _).trans_le hβ, h₂ j x.2, (self _).trans_le hβ]

section
variable {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) (X Y : W.L Ω)

theorem len_nonneg₀ {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (X : L) : 0 ≤ GaussianFoundations.rk X := by rw [← GaussianFoundations.rk_bot (α := L)]; exact FiniteCoverTheory.Flags.rk_monotone bot_le

theorem len_sub : GaussianFoundations.rk ((W.red ω Δ).sub X) = GaussianFoundations.rk X := ((W.red ω Δ).grade Ω).scales.rk_eq X |>.trans (one_mul _)

theorem len_le_one : GaussianFoundations.rk X ≤ 1 := (FiniteCoverTheory.Flags.rk_monotone le_top).trans_eq (W.total_eq Ω)

theorem meet_nonneg : 0 ≤ W.meet ω Δ X Y := len_nonneg₀ _

theorem meet_le : W.meet ω Δ X Y ≤ GaussianFoundations.rk X := (FiniteCoverTheory.Flags.rk_monotone inf_le_left).trans_eq (len_sub ..)

theorem meet_self : W.meet ω Δ X X = GaussianFoundations.rk X := by rw [Preworld.meet, inf_idem, len_sub]

theorem le_meet : GaussianFoundations.rk (X ⊓ Y) ≤ W.meet ω Δ X Y :=
  (len_sub ω Δ _).symm.trans_le (FiniteCoverTheory.Flags.rk_monotone ((W.red ω Δ).subFlagMap₂.inf_le X Y))

theorem len_map (e : Ω ≃ Ω') : GaussianFoundations.rk (W.map e X) = GaussianFoundations.rk X := ((W.embed_map e).scales.rk_eq X).trans (one_mul _)

theorem meet_map (e : Ω ≃ Ω') : W.meet ω Δ (W.map e X) (W.map e Y) = W.meet ω Δ X Y := by
  have h := (W.R ω Δ).embed_map e
  rw [Preworld.meet, (W.red ω Δ).sub_map, (W.red ω Δ).sub_map, ← System.coe_mapM, ← h.inf, h.rk_eq]; rfl

theorem meet_inl [Finite Ω'] [Nonempty Ω'] : W.meet ω Δ (W.inl Ω' X) (W.inl Ω' Y) = W.meet ω Δ X Y := by
  have h := (W.R ω Δ).embed_inl Ω Ω'
  rw [Preworld.meet, (W.red ω Δ).sub_inl, (W.red ω Δ).sub_inl, ← System.coe_inlFlagMap₃, ← h.inf, h.rk_eq]; rfl

theorem gap_le_dist' : GaussianFoundations.exc X Y ≤ dist X Y := by
  rw [GaussianFoundations.dist_eq_excess_add_excess]; exact le_add_of_nonneg_right (GaussianFoundations.exc_nonneg _ _)

theorem sub_meet_le : GaussianFoundations.rk X - W.meet ω Δ X Y ≤ dist X Y := (sub_le_sub_left (le_meet ..) _).trans ((GaussianFoundations.excess_eq_rank_sub_rank_inf₂ X Y).symm.trans_le (gap_le_dist' X Y))

end

variable {I : Index} {Y : Coeff W I ℓ} (T : Y.Setup ι)

def normalisedSectionRank (q : ℕ) (θ η : ℝ) (i : I) (S : ℕ → W.L (Y.V i)) (P : W.L (Y.Big ι i)) : ℝ :=
  (T.K i).gen (T.G i) (grid (T.G i) q (T.s i)) (cond W (T.m i) q θ η S P) / unit ℓ ι (Y.n i) (T.s i)

def localSolutionRank (q : ℕ) (θ η : ℝ) (i : I) (ω : W.Place) (Δ : ℝ) (S : ℕ → W.L (Y.V i)) (P : W.L (Y.Big ι i)) : ℝ :=
  (T.K i).loc ω Δ (T.G i) (grid (T.G i) q (T.s i)) (fun a j => .var (cond W (T.m i) q θ η S P a j)) /
    unit ℓ ι (Y.n i) (T.s i)

variable {i : I} {ω : W.Place} {Δ α β : ℝ} {S S' : ℕ → W.L (Y.V i)} {P P' : W.L (Y.Big ι i)}

theorem D_pos (i : I) : 0 < (T.G i).D := Fintype.card_pos.trans_le (T.card_le i)

theorem ok (i : I) (hq : 0 < q) : (grid (T.G i) q (T.s i)).HasPositiveParameters := grid_property_holds (D_pos T i) hq (T.s_pos i)

theorem upos (i : I) : 0 < unit ℓ ι (Y.n i) (T.s i) := unit_pos (T.s_pos i)

theorem div_le_add {x y z u : ℝ} (h : 0 < u) (le : x ≤ y + u * z) : x / u ≤ y / u + z := by
  rw [div_add' _ _ _ h.ne']; gcongr; linarith

theorem normalisedSectionRank_le_localSolutionRank (hq : 0 < q) (hΔ : 0 < Δ) : normalisedSectionRank T q θ η i S P ≤ localSolutionRank T q θ η i ω Δ S P :=
  div_le_div_of_nonneg_right ((T.K i).gen_le_loc _ hΔ (ok T i hq)) (upos T i).le

theorem normalisedSectionRank_le_add (hn : Y.n i ≠ 0) (hq : 0 < q) (hη : 0 ≤ η) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h₁ : GaussianFoundations.exc P P' ≤ α)
    (h₂ : ∀ j < 2 * q ^ 2, GaussianFoundations.exc (S j) (S' j) ≤ β) :
    normalisedSectionRank T q θ η i S P ≤ normalisedSectionRank T q θ η i S' P' + ((η + 1 / q) * α + width ι q * ℓ ^ Fintype.card ι * β) := by
  refine div_le_add (upos T i) (((T.K i).gen_le _ _ (ok T i hq)).trans (add_le_add le_rfl ?_))
  refine cond_sum (g := GaussianFoundations.exc) hn hq (T.s_pos i) hη hα hβ (fun e X Y => ?_) (fun X => by simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂]) h₁ fun j h => ?_
  · exact (W.embed_map e).excess_map₃ _ _
  · exact ((W.embed_inl _ _).excess_map₃ _ _).trans_le (h₂ j h)

theorem localSolutionRank_le_add (hn : Y.n i ≠ 0) (hq : 0 < q) (hη : 0 ≤ η) (hΔ : 0 < Δ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h₁ : GaussianFoundations.rk P - W.meet ω Δ P P' ≤ α) (h₂ : ∀ j < 2 * q ^ 2, GaussianFoundations.rk (S j) - W.meet ω Δ (S j) (S' j) ≤ β) :
    localSolutionRank T q θ η i ω Δ S P ≤ localSolutionRank T q θ η i ω Δ S' P' + ((η + 1 / q) * α + width ι q * ℓ ^ Fintype.card ι * β) := by
  refine div_le_add (upos T i) (((T.K i).loc_le _ _ hΔ (ok T i hq)).trans (add_le_add le_rfl ?_))
  simp only [share, Formula.eval, len_sub]
  refine cond_sum (g := fun X Y => GaussianFoundations.rk X - W.meet ω Δ X Y) hn hq (T.s_pos i) hη hα hβ (fun e X Y => ?_)
    (fun X => by simp [meet_self]) h₁ fun j h => ?_
  · simp only [meet_map, len_map]
  · simp only [meet_inl]; exact (sub_le_sub_right ((W.embed_inl _ _).rk_eq _).le _).trans (h₂ j h)

theorem localSolutionRank_mono (hn : Y.n i ≠ 0) (hq : 0 < q) (hη : 0 ≤ η) (hΔ : 0 < Δ) (h : P ≤ P') :
    localSolutionRank T q θ η i ω Δ S P ≤ localSolutionRank T q θ η i ω Δ S P' := by
  simpa using localSolutionRank_le_add T (θ := θ) (S := S) (S' := S) (ω := ω) (P := P) (P' := P') hn hq hη hΔ le_rfl le_rfl
    (by simpa [inf_of_le_left h] using le_meet ω Δ P P') fun j _ => by simp [meet_self]

theorem localSolutionRank_add_le (hn : Y.n i ≠ 0) (hq : 0 < q) (hη : 0 ≤ η) (hΔ : 0 < Δ) :
    localSolutionRank T q θ η i ω Δ S P + localSolutionRank T q θ η i ω Δ S P' ≤
      localSolutionRank T q θ η i ω Δ S ⊥ + localSolutionRank T q θ η i ω Δ S ⊤ + (η + 1 / q) * W.meet ω Δ P P' := by
  simp only [localSolutionRank, ← add_div]
  refine div_le_add (upos T i) (((T.K i).loc_add_le _ _ hΔ (ok T i hq)).trans ?_)
  let c (P) (a : Tors ℓ ι (Y.n i)) (j) : Formula (W.L (Y.Big ι i)) := .var (cond W (T.m i) q θ η S P a j)
  have h₁ := ((T.K i).loc_le (ω := ω) (G := T.G i) (fun a j => (c P a j).inf (c P' a j)) (c ⊥) hΔ (ok T i hq)).trans <|
    add_le_add le_rfl <| sum_le (θ := θ) hn hq (T.s_pos i) hη (meet_nonneg ω Δ P P') le_rfl (fun a j h => by
      refine (sub_le_self _ (len_nonneg₀ _)).trans ?_
      simp only [c, cond_value h]; exact (meet_map ω Δ P P' _).le)
    fun a j h => by simp [c, cond_other h P ⊥, cond_other h P' ⊥, share, Formula.eval]
  have h₂ := ((T.K i).loc_le (ω := ω) (G := T.G i) (fun a j => (c P a j).sup (c P' a j)) (c ⊤) hΔ (ok T i hq)).trans <|
    add_le_add le_rfl <| sum_le (θ := θ) hn hq (T.s_pos i) hη le_rfl le_rfl (fun a j h => by
      have t (e : Y.Big ι i ≃ Y.Big ι i) : W.map e ⊤ = ⊤ := (W.mapM e).top
      have t' : (W.red ω Δ).sub (⊤ : W.L (Y.Big ι i)) = ⊤ := (W.red ω Δ).subFlagMap₂.top
      simp [c, cond_value h, share, Formula.eval, t, t'])
    fun a j h => by simp [c, cond_other h P ⊤, cond_other h P' ⊤, share, Formula.eval]
  linarith

theorem isSectionHeightBound_of_height_le (hq : 0 < q) (hS : ∀ j < 2 * q ^ 2, W.ht (S j) ≤ .ofReal (T.s i)) (hP : W.ht P = 0) {H : ℝ}
    (le : width ι q * (width ι q + ℓ ^ Fintype.card ι) * (T.s i * ((∫ v, (T.G i).b v) + 1)) ≤ H) :
    IsSectionHeightBound W (T.G i) (grid (T.G i) q (T.s i)) (cond W (T.m i) q θ η S P) (unit ℓ ι (Y.n i) (T.s i) * H) := by
  refine ⟨T.s i, (T.s_pos i).le, fun a j _ => ?_, ?_⟩
  · rw [cond, W.ht_map]
    split_ifs with u v w x <;> simp only [W.ht_bot, W.ht_top, hP, zero_le, W.ht_inl]
    exact hS j x.2
  · rw [grid_len hq, grid_rank (D_pos T i), card_mul]
    have b : 0 ≤ ∫ v, (T.G i).b v := MeasureTheory.integral_nonneg (T.G i).nonneg
    have := upos T i; have := T.s_pos i; have := width_pos (ι := ι) hq
    grw [← le]
    have : 0 ≤ width ι q * T.s i * unit ℓ ι (Y.n i) (T.s i) * (width ι q + ℓ ^ Fintype.card ι * ∫ v, (T.G i).b v) := by
      positivity
    linarith

end ShtukaTheory.Theta.Sections
