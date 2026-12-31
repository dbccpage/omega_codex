import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.TypicalPiece

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Filter Topology

theorem eventually_ge (j : ℕ) : ∀ᶠ m in hyperfilter ℕ, j ≤ m := Nat.hyperfilter_le_atTop (eventually_ge_atTop j)

theorem exists_limit {f : ℕ → ℝ} {a b : ℝ} (h : ∀ᶠ n in hyperfilter ℕ, f n ∈ Set.Icc a b) : ∃ c ∈ Set.Icc a b, Tendsto f (hyperfilter ℕ) (𝓝 c) :=
  isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map f) h

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2))

def Many (m : ℕ) (u : ℝ) (X : Sys Ω) (σ c Λ : ℝ) : Prop :=
  X.Over V.const V.field ∧ ∀ j ∈ Set.Iic m, c * u ^ 2 ≤ σ * V.hull X (fun _ => 1 / (j + 1) * u) (Λ * u ^ 2)

def Low (m : ℕ) (u : ℝ) (X : Sys Ω) (c : ℝ) : Prop := X.Over V.const V.field ∧ ∀ j ∈ Set.Iic m, ∑ i, (V.height i).tilt X (j * u) ≤ c * u

variable {V} {X : ℕ → Sys Ω} {u : ℕ → ℕ} {t σ c Λ : ℝ} {f g : ℕ → ℝ}

theorem unit_scale (p : ∀ m, 0 < u m) (m) : (V.family.scale u).unit m = u m := by
  simpa using Nat.succ_le_of_lt (p m)

theorem eventually_many (x : V.family.Over X) (p : 0 < t) (s : 0 ≤ σ) (l : 0 ≤ Λ) (h : c * t ^ 2 < σ * V.family.hull X (Λ * t ^ 2)) (m) :
    ∀ᶠ n in hyperfilter ℕ, Many V m t (X n) σ c Λ := by
  refine Eventually.and x ((Set.finite_Iic m).eventually_all.2 fun j _ => ?_)
  have a (_ : Fin 2) : 0 < 1 / (j + 1) * t := by positivity
  have z : 0 ≤ Λ * t ^ 2 := by positivity
  obtain ⟨d, -, lim⟩ := exists_limit (x.mono fun n o => hull_mem (V := V) o a z)
  refine (lim.const_mul σ).eventually_const_le (h.trans_le (mul_le_mul_of_nonneg_left ((hull_le_hullAt x a z).trans_eq ?_) s))
  simpa [hullAt, Varieties.lim] using lim.limUnder_eq

theorem eventually_low (x : V.family.Rational X) (p : 0 < t) (h : ∑ i, V.family.deg X i < c * t) (m) : ∀ᶠ n in hyperfilter ℕ, Low V m t (X n) c := by
  refine Eventually.and x.over ((Set.finite_Iic m).eventually_all.2 fun j _ => ?_)
  have z : 0 ≤ j * t := by positivity
  exact ((tendsto_finsetSum .univ fun i _ => x.over.tendsto_tilt i z).eventually_le_const
    (h.trans_le' (Finset.sum_le_sum fun i _ => x.over.tilt_le_of_nat (x.tilt_le i) z))).mono fun n h => by simpa using! h

theorem le_hull_of_many (p : ∀ m, 0 < u m) (h : ∀ m, Many V m (u m) (X m) (f m) (g m) Λ) (l : 0 ≤ Λ) (tf : Tendsto f (hyperfilter ℕ) (𝓝 σ))
    (tg : Tendsto g (hyperfilter ℕ) (𝓝 c)) : c ≤ σ * (V.family.scale u).hull X Λ := by
  have a : Tendsto (fun (j : ℕ) (_ : Fin 2) => 1 / (j + 1 : ℝ)) atTop (𝓝[{a | ∀ i, 0 < a i}] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun _ => tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ _ => by positivity⟩
  refine ge_of_tendsto' (((tendsto_hullAt (𝓕 := V.family.scale u) (.of_forall fun m => (h m).1) l).comp a).const_mul σ) fun j => ?_
  obtain ⟨d, -, lim⟩ := exists_limit (f := fun m => V.hull (X m) (fun _ => 1 / (j + 1) * u m) (Λ * u m ^ 2) / u m ^ 2) (a := 0) (b := Λ) <|
    .of_forall fun m => by
      have := p m
      have k := hull_mem (a := fun _ => 1 / (j + 1) * u m) (Λ := Λ * u m ^ 2) (h m).1 (fun _ => by positivity) (by positivity)
      exact ⟨div_nonneg k.1 (sq_nonneg _), (div_le_iff₀ (by positivity)).2 k.2⟩
  refine (le_of_tendsto_of_tendsto tg (tf.mul lim) ((eventually_ge j).mono fun m le => ?_)).trans_eq (congrArg _ ?_)
  · have := p m
    exact ((le_div_iff₀ (by positivity)).2 ((h m).2 j le)).trans_eq (mul_div_assoc ..)
  · simp only [Function.comp, hullAt, unit_scale p]
    exact lim.limUnder_eq.symm

theorem rational_of_low (p : ∀ m, 0 < u m) (h : ∀ m, Low V m (u m) (X m) (g m)) (tg : Tendsto g (hyperfilter ℕ) (𝓝 c)) :
    (V.family.scale u).Rational X ∧ ∑ i, (V.family.scale u).deg X i ≤ c := by
  have o : (V.family.scale u).Over X := .of_forall fun m => (h m).1
  refine o.sum_deg_le fun j => le_of_tendsto_of_tendsto (tendsto_finsetSum .univ fun i _ => o.tendsto_tilt i j.cast_nonneg) tg
    ((eventually_ge j).mono fun m l => ?_)
  simp only [unit_scale p, ← Finset.sum_div]
  exact (div_le_iff₀ (Nat.cast_pos.2 (p m))).2 ((h m).2 j l)

theorem _root_.SteinbergRankThree.Descent.Sparse.lower {E : SubField Ω} {N R A : Ω.Sub Unit} {s ε δ : ℝ} (h : Sparse E N A s ε) (r : E R) (a : E A) (le : N ≤ R)
    (t0 : 0 ≤ t) (l : ε ≤ δ) (pay : ε + (s - t) * exc R A ≤ δ) : Sparse E N A t δ := fun Y y lo => by
  have k := h _ (E.inf (E.sup r a) y) (le_inf le_sup_right lo)
  rw [Hulls.excess_inf_right_of_le₂ (le_sup_of_le_left le)] at k
  have u : exc ((R ⊔ A) ⊓ Y) A ≤ exc Y A := excess_mono₃ inf_le_right le_rfl
  have v : exc ((R ⊔ A) ⊓ Y) A ≤ exc R A := (excess_mono₃ inf_le_left le_rfl).trans_eq (by simp [exc])
  obtain c | c := le_total s t <;> nlinarith [exc_nonneg ((R ⊔ A) ⊓ Y) A]

end

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {u : ℕ → ℕ} {M : ℕ → Sys (Fun F.k)} {ε : ℕ → ℝ} {μ v Λ : ℝ}

theorem exists_diagonal (p : ∀ m, 0 < u m) (e0 : ∀ m, 0 < ε m) (lim : Tendsto ε (hyperfilter ℕ) (𝓝 0)) (l : 0 ≤ Λ)
    (s : ∀ m, Stage e (M m) ((μ + ε m) * u m) ((v - ε m) * u m ^ 2) ((Λ - ε m) * u m ^ 2) (Λ * u m ^ 2) (ε m)) : letI 𝓕 := F.S.V.family.scale u
    ∃ (X Z : ℕ → Sys (Fun F.k)) (R : ℕ → _) (σ : ℕ → ℝ) (τ : ℝ), Tendsto σ (hyperfilter ℕ) (𝓝 τ) ∧ τ ∈ Set.Icc 0 1 ∧ 𝓕.Over X ∧ (𝓕.Rational Z ∧ ∑ i, 𝓕.deg Z i ≤ 2 * μ) ∧
      ((K.S.V.family.scale u).Rational R ∧ ∑ i, (K.S.V.family.scale u).deg R i ≤ μ) ∧ v ≤ τ * 𝓕.hull X Λ ∧ Λ ≤ 𝓕.hull Z Λ ∧
      ∀ m, 0 < σ m ∧ (X m * M m).IsSub F.S.V.const (Z m) ∧ σ m * (Z m).rank ≤ (X m * M m).rank ∧
        ∃ s E, Lies e (X m) (R m) s E ∧ σ m * (s * (R m).rank) ≤ (X m).rank ∧ σ m * E ≤ ε m * (X m).rank := by
  have q m : (0 : ℝ) < u m := Nat.cast_pos.2 (p m)
  choose n hx hz dz dr term using fun m =>
    ((eventually_many (c := v - 2 * ε m) (s m).x (q m) (s m).pos.le l (by linarith [(s m).hull_x, mul_pos (e0 m) (pow_pos (q m) 2)]) m).and <|
    (eventually_many (c := Λ - 2 * ε m) (s m).z.1.over (q m) zero_le_one l (by linarith [(s m).hull_z, mul_pos (e0 m) (pow_pos (q m) 2)]) m).and <|
    (eventually_low (c := 2 * μ + 3 * ε m) (s m).z.1 (q m) (by linarith [(s m).z.2, mul_pos (e0 m) (q m)]) m).and <|
    (eventually_low (c := μ + 3 * ε m) (s m).r.1 (q m) (by linarith [(s m).r.2, mul_pos (e0 m) (q m)]) m).and (s m).term).exists
  obtain ⟨τ, mem, t⟩ := exists_limit (.of_forall fun m => ⟨(s m).pos.le, (s m).le_one⟩)
  exact ⟨_, _, _, _, τ, t, mem, .of_forall fun m => (hx m).1, rational_of_low p dz (by simpa using (lim.const_mul 3).const_add (2 * μ)),
    rational_of_low p dr (by simpa using (lim.const_mul 3).const_add μ), le_hull_of_many p hx l t (by simpa using (lim.const_mul 2).const_sub v),
    (le_hull_of_many p hz l tendsto_const_nhds (by simpa using (lim.const_mul 2).const_sub Λ)).trans_eq (one_mul _), fun m => ⟨(s m).pos, term m⟩⟩

end SteinbergRankThree.Descent.Pieces
