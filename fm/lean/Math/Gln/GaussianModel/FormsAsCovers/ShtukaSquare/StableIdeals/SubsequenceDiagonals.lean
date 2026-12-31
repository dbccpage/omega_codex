import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Automorphisms
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Ultrapower.DiagonalLimits

noncomputable section
namespace FormsAsCovers.Blur.Steady
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand.Variety FormsAsCovers.Blur.True

def fast : Filter (ℕ → ℕ) := countableGenerate (.range fun B : (iteratedPairUltrafilter : Filter (ℕ × ℕ)).sets => {j | ∀ᶠ m in late, (m, j m) ∈ B.1})

instance : CountableInterFilter fast := inferInstanceAs (CountableInterFilter (countableGenerate _))

theorem eventually_fast {p : ℕ → ℕ → Prop} (h : ∀ᶠ m in late, ∀ᶠ n in late, p m n) : ∀ᶠ j in fast, ∀ᶠ m in late, p m (j m) :=
  CountableGenerateSets.basic ⟨⟨{q | p q.1 q.2}, eventually_pair_iff_eventually_eventually.2 h⟩, rfl⟩

instance : fast.NeBot := forall_mem_nonempty_iff_neBot.1 fun s m => by
  obtain ⟨S, sub, c, l⟩ := mem_countableGenerate_iff.1 m
  refine Set.Nonempty.mono l ?_
  obtain rfl | ne := S.eq_empty_or_nonempty
  · simp
  obtain ⟨A, rfl⟩ := c.exists_eq_range ne
  choose B e using Set.range_subset_iff.1 sub
  have this (m : ℕ) : ∃ n, ∀ i ≤ m, (∀ᶠ n in late, (m, n) ∈ (B i).1) → (m, n) ∈ (B i).1 :=
    Eventually.exists (f := late) ((Set.finite_Iic m).eventually_all.2 fun i _ => (eventually_imp_distrib_left (q := fun n => (m, n) ∈ (B i).1)).2 id)
  choose j h using this
  exact ⟨j, Set.forall_mem_range.2 fun i => e i ▸ ((eventually_pair_iff_eventually_eventually (p := (· ∈ (B i).1)).1 (B i).2).and
    (Nat.hyperfilter_le_atTop (eventually_ge_atTop i))).mono fun m k => h m i k.2 k.1⟩

variable {F : Type} [OpField F]

local notation "R" => UltraPower F late

def jump (j : ℕ → ℕ) (x : ℕ → R) : R := .mk late fun m => (UltraPower.mk_surjective late (x m)).choose (j m)

abbrev fastSubsequence (j : ℕ → ℕ) (f : R) : R := jump j fun _ => f

theorem jump_mk (z : ℕ → ℕ → F) : ∀ᶠ j in fast, jump j (fun m => .mk late (z m)) = .mk late fun m => z m (j m) :=
  (Model.eventually_pos (fun _ p => eventually_fast <| .of_forall fun m =>
    ((UltraPower.mk_eq_mk late).1 (UltraPower.mk_surjective late (.mk late (z m))).choose_spec).eventually_lt_const p)
      fun _ _ _ l h => h.mono fun _ k => k.trans_le l).mono fun _ h => (UltraPower.mk_eq_mk late).2 (Metric.tendsto_nhds.2 (by simpa using h))

theorem jump_mul (x y : ℕ → R) : ∀ᶠ j in fast, jump j (fun m => x m * y m) = jump j x * jump j y := by
  obtain ⟨x, rfl⟩ := Model.exists_terms x; obtain ⟨y, rfl⟩ := Model.exists_terms y
  filter_upwards [jump_mk x, jump_mk y, jump_mk (x * y)] with k a b c
  rw [a, b, ← map_mul]; exact .trans (congrArg _ (funext fun _ => (map_mul ..).symm)) c

theorem jump_map (γ : ℕ → F →ₒ F) (x : ℕ → R) : ∀ᶠ j in fast, jump j (fun m => UltraPower.map late (γ m) (x m)) = termwise γ (jump j x) := by
  obtain ⟨x, rfl⟩ := Model.exists_terms x
  filter_upwards [jump_mk x, jump_mk fun m n => γ m (x m n)] with k a b
  simpa only [a, termwise_mk, UltraPower.map_mk]

theorem move_mk (J) (z : ℕ → F) : move J (UltraPower.mk late z) = .mk late fun n => move J (z n) :=
  (map_move J (UltraPower.mk late) (fun g z => (UltraPower.smul_mk late g z).symm) z).symm.trans
    (congrArg _ (funext fun n => map_move J (fun z : ℕ → F => z n) (fun _ _ => rfl) z))

theorem jump_move (J) (x : ℕ → R) : ∀ᶠ j in fast, jump j (fun m => move J (x m)) = move J (jump j x) := by
  obtain ⟨x, rfl⟩ := Model.exists_terms x
  filter_upwards [jump_mk x, jump_mk fun m n => move J (x m n)] with k a b
  simpa only [a, move_mk]

theorem fastSubsequence_diag (a : F) : ∀ᶠ j in fast, fastSubsequence j (UltraPower.diag late a) = UltraPower.diag late a := jump_mk fun _ _ => a

variable {K σ ι ι' : Type} [OpField K] [Consts K F] [Fintype σ] [Fintype ι] [Fintype ι'] {d : ℕ} [NeZero d] (X : Tower K F late σ d) {a : σ → ℚ} {r : ℝ}

theorem Rk_jump {x : ι → ℕ → R} {x' : ι' → ℕ → R} {t : ι → σ → ℚ} {t' : ι' → σ → ℚ} (pos : 0 ≤ r)
    (h : ∀ ε > 0, ∀ᶠ m in late, Rk (X.image (x · m) (real <| t ·)) (X.image (x' · m) (real <| t' ·)) ≤ .ofReal (r + ε)) :
    ∀ᶠ j in fast, Rk (X.image (jump j <| x ·) (real <| t ·)) (X.image (jump j <| x' ·) (real <| t' ·)) ≤ .ofReal r := by
  choose z e using fun k => Model.exists_terms (x k)
  choose z' e' using fun k => Model.exists_terms (x' k)
  obtain rfl : (fun k m => UltraPower.mk late (z k m)) = x := funext e
  obtain rfl : (fun k m => UltraPower.mk late (z' k m)) = x' := funext e'
  have : ∀ᶠ j in fast, ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ i in late, Close K ε (X.κ i * (r + ε)) (X.row (z · m (j m)) t i) (X.row (z' · m (j m)) t' i) := by
    refine Model.eventually_pos (fun ε p => eventually_fast (p := fun m n => ∀ᶠ i in late, Close K ε (X.κ i * (r + ε)) (X.row (z · m n) t i) (X.row (z' · m n) t' i)) <|
      (h _ (half_pos p)).mono fun m l => ((X.Rk_le_iff (by positivity)).1 l _ (half_pos p)).mono fun n k => k.mono fun i k => ?_)
      fun _ _ _ l h => h.mono fun _ h => h.mono fun _ h => h.weaken l (by gcongr)
    simp only [approx_rat] at k; exact k.weaken (by linarith) (le_of_eq (by ring))
  filter_upwards [this, eventually_all.2 fun k => jump_mk (z k), eventually_all.2 fun k => jump_mk (z' k)] with j h a b
  simp only [a, b]; exact (X.Rk_le_iff pos).2 (by simpa only [approx_rat])

variable [Nonempty σ]

theorem jump_mem {x : ℕ → R} (h : ∀ m, x m ∈ X.𝒜 (real a)) : ∀ᶠ j in fast, jump j x ∈ X.𝒜 (real a) := by
  have add (e) : real (a + e) = real a + real e := funext fun _ => Rat.cast_add ..
  refine (eventually_countable_forall.2 fun e : σ → ℚ => Rk_jump X (x := fun _ : Unit => x) (x' := fun (_ : Unit) _ => 1) (t := fun _ => e) (t' := fun _ => a + e)
    le_rfl fun _ _ => .of_forall fun m => (Rk.eq_zero ?_).trans_le bot_le).mp ((fastSubsequence_diag (1 : F)).mono fun j one l => X.mem_of_rat fun e _ => X.saturated_Γ _ ?_)
  · rw [X.image_unit, X.image_unit, X.im_one, add]; exact X.mem_𝒜.1 (h m) _
  · simp only [map_one, fastSubsequence] at one
    have := l e
    rwa [one, X.image_unit, X.image_unit, X.im_one, add, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at this

theorem tendsto_jump {x : ι → ℕ → R} {t : ι → σ → ℚ} (h : ∀ k m, x k m ∈ X.𝒜 (real (a - t k))) : ∀ᶠ j in fast,
    Tendsto (fun m => (Rk (X.image (x · m) (real <| t ·)) ⊥).toReal) late (𝓝 (Rk (X.image (jump j <| x ·) (real <| t ·)) ⊥).toReal) := by
  have add (e) : real (a - e) + real e = real a := funext fun _ => by simp [real]
  have sum {s : ι → R} (m : ∀ k, s k ∈ X.𝒜 (real (a - t k))) :
      (Rk (X.Γ (real a)) (X.image s (real <| t ·))).toReal + (Rk (X.image s (real <| t ·)) ⊥).toReal = X.len (real a) := by
    rw [← ENNReal.toReal_add (Rk_ne_top (X.fg_Γ _) _) (Rk_ne_top (X.fg_image ..) _),
      Rk.add_of_le (show X.image s _ ≤ _ from iSup_le fun k => add (t k) ▸ X.mem_𝒜.1 (m k) _) bot_le, X.Rk_Γ, ENNReal.toReal_ofReal (X.len_nonneg _)]
  have bound (m) := (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans_eq (sum (h · m))
  obtain ⟨c, lim⟩ := Model.exists_tendsto fun m => ⟨ENNReal.toReal_nonneg, bound m⟩
  have pos : 0 ≤ c := ge_of_tendsto' lim fun _ => ENNReal.toReal_nonneg
  have le := sub_nonneg.2 (le_of_tendsto' lim bound)
  have up := Rk_jump X (x := x) (t := t) (x' := fun (_ : Empty) _ => 0) (t' := 0) pos fun ε p => (lim.eventually_le_const (lt_add_of_pos_right c p)).mono fun n l =>
    (Rk.anti_right bot_le).trans ((ENNReal.le_ofReal_iff_toReal_le (Rk_ne_top (X.fg_image ..) _) (by positivity)).2 l)
  have low := Rk_jump X (x := fun (_ : Unit) _ => 1) (t := fun _ => a) (x' := x) (t' := t) le fun ε p => (lim.eventually_const_le (sub_lt_self c p)).mono fun n l =>
    (ENNReal.le_ofReal_iff_toReal_le (Rk_ne_top (X.fg_image ..) _) (by positivity)).2 (by rw [X.image_unit, X.im_one]; linarith [sum (h · n)])
  filter_upwards [up, low, fastSubsequence_diag (1 : F), eventually_all.2 fun k => jump_mem X (h k)] with j up low one m
  simp only [map_one, fastSubsequence] at one
  rw [one, X.image_unit, X.im_one] at low
  convert lim
  linarith [sum m, ENNReal.toReal_le_of_le_ofReal le low, ENNReal.toReal_le_of_le_ofReal pos ((Rk.anti_right (Y := ⊥) (iSup_le Empty.rec)).trans up)]

end FormsAsCovers.Blur.Steady
