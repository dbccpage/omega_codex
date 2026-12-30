import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.GenericCount

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset GaussianCohomology GaussianFoundations.Laurent Local.Value
open Jets (rlen)

variable {A α F R K K' : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] {S : Blocks} [Fintype α] [DecidableEq α] [OpField F] [Algebra Qbar F]
  [OpField R] [Algebra Qbar R] {X : Variety A} [e : Embedded X S] [Jets.Base X] {w : List ℕ} {b : ℕ} {s : S.ι → ℕ} (γ : Germs F R) {ε : ℝ}

theorem tendsto_ultra {I : Type} (l : Ultrafilter I) {f : I → ℝ} {C} (h : ∀ i, |f i| ≤ C) : Tendsto f l (𝓝 (limUnder l f)) :=
  tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds' (l.map f) (Eventually.of_forall (f := l) fun i => abs_le.1 (h i) :)).imp fun _ => And.right)

theorem abs_rlen_inf_sub_le {Λ M : Type} [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] (N : Submodule Λ M) {P P' : Submodule Λ M} [FinLen Λ P] [FinLen Λ P'] (l : P ≤ P') :
    |rlen Λ ↥(P ⊓ N) - rlen Λ ↥(P' ⊓ N)| ≤ rlen Λ P' - rlen Λ P := by
  have := exc_inf_inf_le₂ P' P N
  rwa [exc_eq_rlen_sub_rlen_inf, exc_eq_rlen_sub_rlen_inf, inf_eq_right.2 l, inf_eq_right.2 (inf_le_inf_right N l), ← abs_of_nonneg (sub_nonneg.2 (realLength_mono (inf_le_inf_right N l))), abs_sub_comm] at this

private theorem arith {q C η n g d d' r r₀ n₀ s s₀ l m m' k : ℝ} (q0 : 0 ≤ q) (C0 : 0 < C) (lt : (3 * C + 4) * η < ε) (x₁ : |n - g| < η) (x₂ : |d - d'| < η) (x₃ : r - n ∈ Set.Icc 0 η)
    (x₄ : r₀ - n₀ ∈ Set.Icc 0 η) (y₁ : |s - r * q| ≤ η * q) (y₂ : |s₀ - r₀ * q| ≤ η * q) (y₃ : |l - d * q| ≤ η * q) (z₁ : |m - m'| ≤ C * (l - k))
    (z₂ : s - m' ∈ Set.Icc 0 (s₀ - n₀ * q)) (z₃ : (d' - η) * q ≤ k) : |m - q * g| ≤ ε * q := by
  have f {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h q0
  rw [abs_le] at *; rw [abs_lt] at *
  have := mul_le_mul_of_nonneg_left (show l - k ≤ 3 * η * q by linarith [f x₂.2.le]) C0.le
  constructor <;> linarith [f lt.le, f x₁.1.le, f x₁.2.le, f x₃.1, f x₃.2, f x₄.2, z₂.1, z₂.2]

theorem map_raised [Zero K] [One K] [Zero K'] [One K'] (f : (α → K) → α → K') (h : ∀ a, f (Pi.single a 1) = Pi.single a 1) (W : Problem S K α) (T) :
    Prod.map id f '' raised w W T = raised w (Prod.map id f '' W) T := by simp only [raised, Set.image_union, Set.image_image, Set.image_image2, Prod.map, h, id]

theorem turn_raised [Zero K] [One K] (σ) (W : Problem S K α) (T) : Prod.map (.turn (σ ∘ fold)) id '' raised w W T = raised w (Prod.map (.turn σ) id '' W) (turned σ T) := by
  simp only [raised, turned, Set.image_union, Set.image_image, Set.image_image2, Set.image2_image_left, Prod.map, turn_stack, id]
  congr! 5; ext1; simp [Blocks.Mark.turn, Blocks.Mark.zero]

theorem finite_raised [Zero K] [One K] {W : Problem S K α} {T} (a : W.Finite) (b : Set.Finite T) : (raised w W T).Finite := (a.image _).union (b.image2 _ Set.finite_univ)

theorem raised_empty [Zero K] [One K] (T) : raised w (∅ : Problem S K Unit) T = (·, fun _ => 1) '' ((fun m => stack m.1 w m.2) '' T) := by
  simp only [raised, Set.image_empty, Set.empty_union, Set.univ_unique, Set.image2_singleton_right, Set.image_image]; rfl

theorem degrees_pos : ∀ {w}, (∀ d ∈ b :: w, 0 < d) → ∀ k, 0 < degrees (S := S) b w k
  | [], h, _ | _ :: _, h, .inl _ => h _ (by simp [degrees])
  | _ :: _, h, .inr k => degrees_pos (by grind) k

theorem vol_times (u : S.ι → ℕ) : S.vol ((s * u) ·) = S.vol (u ·) * S.vol (s ·) := by simp [Blocks.vol, mul_pow, prod_mul_distrib, mul_comm]

theorem tendsto_dimAt {V : Problem S (F × (ℕ → R)) α} (fin : V.Finite) (h : ∀ c ∈ V, ∀ a, ultraMk Qbar R γ.filter (c.2 a).2 = γ.emb (c.2 a).1) (d : S.ι → ℕ) :
    Tendsto (fun i => letI u := s * S.units (γ.n i); rdim R ((V.map (·.2 i)).sol u fun k => d k * u k) / S.vol (u ·)) γ.filter (𝓝 (γ.dimAt s (V.map (·.1)) d)) := by
  have := fin.fintype
  simp only [Problem.map, Set.image_eq_range, Prod.map, Transfer.dimAt_eq, vol_times, ← div_div]
  refine ((γ.tendsto_limit (Problem.tame_size (R := R) (α := α) _) _ _ _ fun c : V => h c.1 c.2).congr fun i => ?_).div_const _
  rw [Set.image_eq_range]
  exact congrArg₂ (· / ·) (Transfer.size_stretch (r := s) (d := d) (fun c : V => c.1.1) (fun c a => (c.1.2 a).2 i) _) (by simp [Blocks.vol, Blocks.units])

namespace Ord
variable (E : Ord X)

variable (s b) in
def number (W : Problem S F α) : ℝ := limUnder γ.filter (fun i => E.share b (W.map (γ.lift · i)) (s * S.units (γ.n i)) / S.vol (S.units (γ.n i))) / S.vol (s ·)

theorem baseChangeToQbar_le (u) : E.baseChangeToQbar u b ≤ marked X u _ b ∅ := Submodule.span_le.2 <|
  Set.image_subset_iff.2 fun _ m => mem_marked.2 ⟨fun i => Submodule.tmul_mem_baseChange_of_mem 1 (by simpa using m.2 i), nofun⟩

instance (u) : FiniteDimensional Qbar (E.baseChangeToQbar u b) := Submodule.finiteDimensional_of_le (E.baseChangeToQbar_le u)

variable (b) in
theorem exists_finrank : ∃ C, ∀ u, (∀ k, 0 < u k) → finrank Qbar (E.baseChangeToQbar u b) / S.vol (u ·) ^ (E.word.length + 1) ≤ C :=
  (Fibre.exists_card_word X (b :: E.word)).imp fun C h u pos => (div_le_iff₀ (pow_pos (Fibre.vol_pos pos) _)).2 <| .trans (Nat.cast_le.2 <| by
    have := (‹Jets.Base X›).flat
    refine (LinearMap.finrank_le_finrank_of_injective
      (f := .pi fun i => (LinearMap.proj i).restrict (p := E.baseChangeToQbar u b) (q := (X.deg (b • e.unit u)).baseChange Qbar) fun _ m => (E.baseChangeToQbar_le u m).1 i trivial)
        fun _ _ q => Subtype.ext (funext fun i => Subtype.mk.inj (congrFun q i))).trans_eq ?_
    rw [finrank_pi_fintype, sum_const, finrank_baseChange_eq, finrank_eq_card_basis (basis X u b)]; exact (mul_comm ..).trans (Fintype.card_prod ..).symm) (h.2 u pos)

variable (pos : ∀ k, 0 < s k)
include pos

theorem tendsto_number (W : Problem S F α) : Tendsto (fun i => letI u := s * S.units (γ.n i)
    rdim R (inside b (W.map (γ.lift · i)) (E.baseChangeToQbar u b)) / S.vol (u ·) ^ (E.word.length + 1)) γ.filter (𝓝 (E.number b s γ W)) := by
  obtain ⟨C, le⟩ := E.exists_finrank b
  have p i k : 0 < (s * S.units (γ.n i)) k := Nat.mul_pos (pos k) (by unfold Blocks.units; split <;> simp [γ.pos])
  have t := tendsto_ultra γ.filter (C := Fintype.card α * C) fun i => letI u := s * S.units (γ.n i)
    show |rdim R (inside b (W.map (γ.lift · i)) (E.baseChangeToQbar u b)) / S.vol (u ·) ^ (E.word.length + 1)| ≤ _ by
      have := Fibre.vol_pos (p i)
      obtain ⟨_, q⟩ := realDim_columns (R := R) (α := α) (V := E.baseChangeToQbar u b)
      grw [abs_of_nonneg (div_nonneg realModuleDim_nonneg (by positivity)), (realModuleDim_mono inf_le_right).trans_eq q, mul_div_assoc, le _ (p i)]
  have v := (Fibre.vol_pos pos).ne'
  rwa [number, ((t.mul_const (S.vol (s ·))).congr fun i => ?_).limUnder_eq, mul_div_cancel_right₀ _ v]
  rw [pow_succ, ← div_div, ← share, vol_times, ← div_div, div_mul_cancel₀ _ v]; simp [Blocks.vol, Blocks.units]

theorem tendsto_generic (W : Problem S F α) : Tendsto (E.number b s γ) (parts W) (𝓝 (E.generic s γ W b)) := by
  have t := tendsto_atTop_ciInf (f := fun t : Finset W => E.number b s γ (W.part t)) (fun x y l => le_of_tendsto_of_tendsto' (E.tendsto_number γ pos _) (E.tendsto_number γ pos _)
    fun i => have := (realDim_columns (R := R) (α := α) (V := E.baseChangeToQbar (s * S.units (γ.n i)) b)).1
      div_le_div_of_nonneg_right (realModuleDim_mono (inf_le_inf_right _ (Submodule.pi_mono fun _ _ => Problem.sol_anti (Set.image_mono (Set.image_mono l))))) (by unfold Blocks.vol; positivity))
    ⟨0, Set.forall_mem_range.2 fun _ => ge_of_tendsto' (E.tendsto_number γ pos _) fun _ => div_nonneg realModuleDim_nonneg (by unfold Blocks.vol; positivity)⟩
  have v := (Fibre.vol_pos pos).ne'
  rw [generic_eq]
  exact .div_const (tendsto_nhds_limUnder ⟨_, (t.mul_const _).congr fun _ => div_mul_cancel₀ _ v⟩) _

theorem number_empty : E.number b s γ (∅ : Problem S F α) = E.generic s γ (∅ : Problem S F α) b :=
  tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_parts _).mono fun _ h => congrArg _ (Set.subset_empty_iff.1 h.2).symm)) (E.tendsto_generic γ pos ∅)

variable (mov : ∀ k, S.moving k) {E}
include mov

theorem dimAt_raised {T} (fin : Set.Finite T) (h : ∀ᶠ n : ℕ in atTop, E.Fits (n • s) b T ε) {W : Problem S F α} (f : W.Finite) :
    γ.dimAt (s ∘ fold) (raised E.word W T) (degrees b _) - E.number b s γ W ∈ Set.Icc 0 (Fintype.card α * ε) := by
  have t := tendsto_dimAt (s := s ∘ fold) γ (finite_raised (w := E.word) (W := W.map fun x => (x, γ.lift x)) (f.image _) fin) (by
    rintro _ (⟨_, ⟨c, -, rfl⟩, rfl⟩ | ⟨m, -, a, -, rfl⟩) b; exacts [γ.mk_lift _, by by_cases b = a <;> simp [*]]) (degrees b _)
  have k {K : Type} [Zero K] [One K] (f : F × (ℕ → R) → K) (a : f 0 = 0) (b : f 1 = 1) (W : Problem S _ α) : (raised E.word W T).map f = raised _ (W.map f) T :=
    map_raised _ (fun _ => by ext; simp [Pi.single_apply, apply_ite f, a, b]) ..
  conv at t => enter [1, i]; rw [k (·.2 i) rfl rfl, Contract.map_map]
  simp only [ k (·.1) rfl rfl, Contract.map_map, show W.map (·) = W from Set.image_id _] at t
  refine isClosed_Icc.mem_of_tendsto (t.sub (E.tendsto_number γ pos W)) ((γ.tendsto.eventually h).mono fun i h => ?_)
  have p k : 0 < (γ.n i • s) k := Nat.mul_pos (γ.pos i) (pos k)
  rw [show s * S.units (γ.n i) = γ.n i • s by ext; simp [Blocks.units, mov, mul_comm],
    show s ∘ fold * (blocks S E.word).units (γ.n i) = (γ.n i • s) ∘ fold by ext; simp [Blocks.units, fold_spec, mov, mul_comm]]
  have v := pow_pos (Fibre.vol_pos p) (E.word.length + 1)
  have := rdim_inside_sub_mem_Icc (b := b) (W := W.map (γ.lift · i)) h.1
  refine Set.mem_of_eq_of_mem ((congrArg (· - _) (congrArg₂ _ (rdim_sol_raised_eq_rdim_inside (X := X) p T) (vol_fold ..))).trans (sub_div ..).symm) ⟨div_nonneg this.1 v.le, ?_⟩
  grw [div_le_iff₀ v, this.2, sub_le_iff_le_add'.2 h.2, mul_assoc]

end Ord

namespace Good
variable {γ} {side : S.ι → Bool} (g : Good X γ side Weil.curve) (mov : ∀ k, S.moving k) (t : ℕ) {E : Ord X}

theorem scale_pos (k) : 0 < (g.v t).scale side k := by unfold Place.scale; split <;> simp

theorem isUnitLayout_at_each_place_tower (w) : (g.v t).IsUnitLayout (side ∘ fold) ((g.L t).tower w) :=
  ⟨fun k h => (fold_spec k).1.trans ((g.isUnitLayout_at_each_place t).1 _ h), fun i k => ((g.isUnitLayout_at_each_place t).2 i _).trans (by simp only [Blocks.units, fold_spec]; rfl), fun _ => (g.isUnitLayout_at_each_place t).3 _⟩

theorem tendsto_units : Tendsto (g.v t).N (g.v t).filter atTop := tendsto_atTop.2 fun n => ((g.v t).dvd _ n.succ_pos).mono fun i h => n.le_succ.trans (Nat.le_of_dvd ((g.v t).pos i) h)

include mov

theorem units_eq (i) : (g.L t).u i = (g.v t).N i • (g.v t).scale side := funext fun k => by simp [(g.isUnitLayout_at_each_place t).u, Blocks.units, mov, mul_comm]

omit g t in
theorem tower_mem (k) : (blocks S w).moving k ∧ (blocks S w).factor k ∈ Set.range S.factor := by simp [fold_spec, mov]

theorem tendsto_rank (pos : ∀ d ∈ b :: E.word, 0 < d) (cut : ∀ ε > 0, ∃ T : Set _, T.Finite ∧ ∀ᶠ n : ℕ in atTop, E.Fits (n • (g.v t).scale side) b T ε) :
    Tendsto (fun i => finrank Qbar (E.baseChangeToQbar ((g.L t).u i) b) / S.vol ((g.L t).u i ·) ^ (E.word.length + 1)) (g.v t).filter
      (𝓝 (E.number b ((g.v t).scale side) γ (∅ : Problem S F Unit))) := Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨T, f, fits⟩ := cut _ (half_pos p)
  have a := Ord.dimAt_raised (α := Unit) γ (g.scale_pos t) mov f fits Set.finite_empty
  have o := g.ordinary t (side' := side ∘ fold) (tower_mem mov) (f.image fun m => stack m.1 E.word m.2) (degrees_pos pos)
  have u i k : (g.v t).scale (side ∘ fold (w := E.word)) k * (g.v t).N i = (g.L t).u i (fold k) := (mul_comm ..).trans (congrFun (g.units_eq mov t i) _).symm
  rw [← raised_empty, ← raised_empty] at o
  conv at o => enter [1, i]; beta_reduce; rw [funext (u i), funext fun k => congrArg (fun n : ℕ => (degrees b E.word k * n : ℤ)) (u i k)]
  simp only [u] at o
  filter_upwards [Metric.tendsto_nhds.1 o _ (half_pos p), (g.tendsto_units t).eventually fits] with i o h
  rw [← g.units_eq mov] at h
  have v := pow_pos (Fibre.vol_pos ((g.L t).pos i)) (E.word.length + 1)
  replace o := (congrArg (dist · _) (congrArg₂ (· / ·) ((rdim_sol_raised_eq_rdim_inside (X := X) ((g.L t).pos i) T).trans (rdim_inside_empty_eq_finrank le_rfl)) (vol_fold ..))).ge.trans_lt o
  have x := div_le_div_of_nonneg_right (Nat.cast_le.2 (Submodule.finrank_mono h.1)) v.le
  have y := div_le_div_of_nonneg_right h.2 v.le
  rw [add_div, mul_div_cancel_right₀ _ v.ne'] at y
  rw [show (g.v t).scale side ∘ fold = (g.v t).scale (side ∘ fold (w := E.word)) from rfl] at a
  simp only [Real.dist_eq, abs_lt, Set.mem_Icc, Fintype.card_unit, Nat.cast_one] at o a ⊢
  constructor <;> linarith

variable [Transfer.Rational A]

theorem tendsto_meet (pos : ∀ d ∈ b :: E.word, 0 < d) (cut : ∀ ε > 0, ∃ T : Set _, T.Finite ∧ ∀ᶠ n : ℕ in atTop, E.Fits (n • (g.v t).scale side) b T ε)
    (sp : ∀ i, E.Splits ((g.L t).u i) b) {W : Problem S F α} (fin : W.Finite) (tame : ∀ c ∈ W, ∀ a, c.2 a ∈ g.tame) :
    Tendsto (fun n => (g.L t).meet X (g.deep t n) ((g.L t).sol X _ ⊤ (Prod.map id (g.row t n) '' W) b) b E) atTop
      (𝓝 (E.number b ((g.v t).scale side) γ (Prod.map (.turn (g.L t).conj) id '' W))) := Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt p (Fintype.card α)
  obtain ⟨T, f, fits⟩ := cut η η0
  obtain ⟨T, f', rfl⟩ : ∃ U : Set _, U.Finite ∧ turned (g.L t).conj U = T := by
    have s : Surjective (Blocks.Mark.turn (g.L t).conj) := .piMap fun k => List.map_surjective_iff.2 <| .prodMap (g := id)
      (MvPolynomial.map_surjective _ (Algebra.IsAlgebraic.algHom_bijective ((g.L t).conj k).toRatAlgHom).2).image_surjective surjective_id
    exact ⟨_, f.image (surjInv (s.prodMap s.comp_left)), (rightInverse_surjInv _).image_image _⟩
  have deep {α : Type} [Fintype α] [DecidableEq α] {W : Problem S F α} (fin : W.Finite) (tame : ∀ c ∈ W, ∀ a, c.2 a ∈ g.tame) :=
    g.dim_deep t (tower X E.word) (tower_mem mov) (g.isUnitLayout_at_each_place_tower t _) (finite_raised fin f') (by
      rintro _ (⟨c, m, rfl⟩ | ⟨_, -, a, -, rfl⟩) b; exacts [tame c m b, by by_cases b = a <;> simp [g.one_tame, g.zero_tame, *]]) (degrees_pos pos)
  have x := Ord.dimAt_raised γ (g.scale_pos t) mov f fits (fin.image (Prod.map (.turn (g.L t).conj) id))
  have y := Ord.dimAt_raised (α := Unit) γ (g.scale_pos t) mov f fits Set.finite_empty
  have z := deep (α := Unit) Set.finite_empty nofun
  replace deep := deep fin tame
  conv at deep => enter [1, n]; rw [map_raised _ (g.row_single t n)]
  conv at z => enter [1, n]; rw [map_raised _ (g.row_single t n), Set.image_empty]
  rw [turn_raised] at deep z; rw [Set.image_empty] at z
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at y
  filter_upwards [deep.eventually_lt_const (sub_lt_iff_lt_add.1 (x.2.trans_lt lt)), (deep.sub ((z.sub_const _).const_mul (Fintype.card α : ℝ))).eventually_const_lt
    ((sub_lt_sub_left ((mul_le_mul_of_nonneg_left y.2 (Nat.cast_nonneg _)).trans_lt lt) _).trans_le (sub_le_sub_right (sub_nonneg.1 x.1) _))] with n i j
  have : FinLen (g.Λ t n) (g.deep t n) := ⟨by simp [g.moduleLength_deep]⟩
  have k := Layout.meet_near (Q := g.deep t n) sp (((g.tendsto_units t).eventually fits).mono fun i h => (g.units_eq mov t i ▸ h).1) (g.tendsto_rank mov t pos cut)
    (Prod.map id (g.row t n) '' W)
  rw [show rlen (g.Λ t n) (g.deep t n) = 1 from congrArg ENNReal.toReal (g.moduleLength_deep t n), mul_one] at k
  exact abs_sub_lt_iff.2 ⟨sub_lt_iff_lt_add.2 ((sub_nonneg.1 k.1).trans_lt i), sub_lt_comm.1 (j.trans_le (sub_le_comm.1 k.2))⟩

omit [Transfer.Rational A] mov t in
def Even : Prop := ∀ᶠ a in atTop, ∀ (v : List ℕ) (b t), (∀ d ∈ b :: v, a ≤ d) →
  (Ord.ofWord X v).generic ((g.v t).scale side) γ (∅ : Problem S F Unit) b = (Ord.ofWord X v).generic 1 γ (∅ : Problem S F Unit) b

end Good

variable (X w) in
theorem exists_meet_le : ∃ C > 0, ∀ {G : Local A} (L : Layout S G) {Λ α : Type} [Ring Λ] [BigLength Λ] [Fintype α] {Q : G.Value Λ} {N N' : Submodule Λ ((L.sec X Q).pi α)} [FinLen Λ N']
    (b) (E : Ord X), E.word = w → N ≤ N' → ((L.sec X Q).pi α).Stable N → ((L.sec X Q).pi α).Stable N' →
    L.meet X Q N' b E ≤ C * rlen Λ N' ∧ |L.meet X Q N b E - L.meet X Q N' b E| ≤ C * (rlen Λ N' - rlen Λ N) := by
  obtain ⟨C, C0, le⟩ := Fibre.exists_card_word X w
  refine ⟨C + 1, by positivity, ?_⟩
  rintro G L Λ α _ _ _ Q N N' _ b E rfl l st st'
  have := finLen_of_le l
  have B : Based (L.power E.word) (.all fun _ => A) (fun i => (Set.univ : Set (Word X (L.u i) E.word → A))) fun i => Word X (L.u i) E.word :=
    ⟨fun _ j => Pi.single j 1, fun _ => .proj, by simp, by simp [Pi.single_apply], fun _ _ _ => (pi_eq_sum_univ' _).symm, fun _ _ =>
      small_of_card (β := fun i => Word X (L.u i) E.word) (fun _ => Pi.basisFun A _) (fun i => L.card_power _ i ▸ le _ (L.pos i)) fun _ x _ => (Pi.basisFun A _).mem_span x⟩
  have v i := pow_pos (Fibre.vol_pos (L.pos i)) E.word.length
  have bd i : |(Fintype.card (Word X (L.u i) E.word) / Fintype.card ((L.power E.word).w i) : ℝ)| ≤ C + 1 := by
    grw [abs_of_nonneg (by positivity), L.card_power, div_le_iff₀ (v i), le _ (L.pos i)]; linarith [v i]
  have t := tendsto_ultra G.filter bd
  have r := le_of_tendsto' t (le_of_abs_le <| bd ·)
  have p i := Nat.cast_pos.1 ((v i).trans_eq (L.card_power _ i).symm)
  have x := B.finLen st t p; have y := B.finLen st' t p
  rw [inf_eq_left.2 fun s _ => mem_part.2 fun l z => (congrArg (evalHom s) (funext₂ fun i u => LinearMap.ext (z i u · trivial) : l = 0)).trans (map_zero _)] at x y
  obtain ⟨⟨_, x⟩, _, y⟩ := And.intro x y
  refine ⟨(realLength_mono inf_le_left).trans (y.trans_le (mul_le_mul_of_nonneg_right r realLength_nonneg)), (abs_rlen_inf_sub_le _ fun _ m => Local.Value.mem_sub.2 (l <| Local.Value.mem_sub.1 m ·)).trans ?_⟩
  rw [x, y, ← mul_sub]; exact mul_le_mul_of_nonneg_right r (sub_nonneg.2 (realLength_mono l))

theorem word_ofWord : ∀ v, (Ord.ofWord X v).word = v | [] => rfl | _ :: v => congrArg _ (word_ofWord v)

theorem tendsto_smul (pos : ∀ k, 0 < s k) : Tendsto (fun n : ℕ => n • s) atTop atTop :=
  tendsto_atTop.2 fun u => eventually_all.2 fun k => (eventually_ge_atTop (u k)).mono fun _ l => l.trans (Nat.le_mul_of_pos_right _ (pos k))

abbrev ofMarks (K : Type) [One K] (T : Set S.Mark) : Problem S K Unit := (·, fun _ => 1) '' T

theorem map_ofMarks [One K] [One K'] {f : K → K'} (h : f 1 = 1) (T : Set S.Mark) : (ofMarks K T).map f = ofMarks K' T := by simp [Problem.map, Set.image_image, comp_def, h]

variable {γ} {side : S.ι → Bool} (g : Good X γ side Weil.curve) [Transfer.Rational A]

theorem meet_ofWord (mov : ∀ k, S.moving k) (even : g.Even) : ∀ᶠ a in atTop, ∀ (v : List ℕ) (b : ℕ), (∀ d ∈ b :: v, a ≤ d) → ∀ marks : Set S.Mark, ∀ ε > 0,
    ∃ T ⊆ marks, T.Finite ∧ ∃ η > 0, ∀ᶠ t in g.filter, ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : (g.v t).Value Λ), Q.op (g.v t).π = 0 → FinLen Λ Q →
      ∀ N ≤ (g.L t).sol X Q ⊤ ((·, fun _ : Unit => 1) '' T) b, (((g.L t).sec X Q).pi Unit).Stable N → (γ.dim ((·, fun _ : Unit => 1) '' marks) b - η) * rlen Λ Q ≤ rlen Λ N →
        |(g.L t).meet X Q N b (.ofWord X v) - rlen Λ Q * (Ord.ofWord X v).generic 1 γ ((·, fun _ : Unit => 1) '' marks) b| ≤ ε * rlen Λ Q := by
  filter_upwards [even, eventually_fits_word X, Fibre.eventually_sound X, eventually_gt_atTop 0] with a even fits sound a0 v b high marks ε ε0
  obtain ⟨C, C0, lip⟩ := exists_meet_le X v
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt ε0 (3 * C + 4)
  have pos : ∀ d ∈ b :: (Ord.ofWord X v).word, 0 < d := fun d m => a0.trans_le (high d (word_ofWord (X := X) v ▸ m))
  have one (k : S.ι) : 0 < (1 : S.ι → ℕ) k := one_pos
  have im := tendsto_image_parts (·, fun _ : Unit => (1 : F)) marks
  obtain ⟨U, ⟨f, sub⟩, x₁, x₂⟩ := ((eventually_parts marks).and ((Metric.tendsto_nhds.1 (((Ord.ofWord X v).tendsto_generic (b := b) γ one _).comp im) η η0).and
    (Metric.tendsto_nhds.1 ((tendsto_map'_iff (f := (γ.dim · b)) |>.2 (γ.tendsto_dim_part (ofMarks F marks) b)).comp im) η η0))).exists
  obtain ⟨T, fT, fit, le⟩ := fits v b high η η0
  have x₃ := Ord.dimAt_raised γ one mov fT ((tendsto_smul one).eventually fit) (W := ofMarks F U) (f.image _)
  have x₄ := Ord.dimAt_raised (α := Unit) γ one mov fT ((tendsto_smul one).eventually fit) Set.finite_empty
  have near {U} (f : Set.Finite U) := g.generic (tower X (Ord.ofWord X v).word) (Good.tower_mem mov) (g.isUnitLayout_at_each_place_tower · _) (finite_raised (W := ofMarks _ U) (f.image _) fT) (degrees_pos pos) η η0
  have k {K : Type} [Zero K] [One K] (f : g.lifts → K) (h : f 1 = 1) w U : (raised w (ofMarks _ U) T).map f = raised w (ofMarks K U) T :=
    (map_raised _ (fun _ => funext fun _ => h) ..).trans (congrArg (raised w · T) (map_ofMarks h U))
  refine ⟨U, sub, f, η, η0, ?_⟩
  filter_upwards [near f, near Set.finite_empty, g.dim (W := ofMarks _ U) (f.image _) (pos b (by simp)) η η0] with t y₁ y₂ y₃ Λ _ _ Q z _ N l st large
  have fine : Q.Fine (g.v t).π ⊤ := ⟨fun _ _ => id, by simp [z], .of_le (moduleLength_submodule_le _)⟩
  replace y₁ := y₁ Q ⊤ fine.kill fine.whole fine.fin.1; replace y₂ := y₂ Q ⊤ fine.kill fine.whole fine.fin.1; replace y₃ := y₃ Q ⊤ fine.kill fine.whole fine.fin.1
  have top : rlen Λ (⊤ : Submodule Λ Q) = rlen Λ Q := congrArg _ (moduleLength_congr Submodule.topEquiv)
  beta_reduce at y₁ y₂ y₃
  rw [k _ rfl, k _ rfl, inf_eq_right.2 fun _ _ => (Local.Value.mem_sub (N := ⊤)).2 fun _ => trivial, top, ← Transfer.dimAt_one] at y₁ y₂
  rw [map_ofMarks rfl, map_ofMarks rfl, top] at y₃
  rw [ofMarks, ofMarks, Set.image_empty, Set.image_empty] at y₂
  have gr := Layout.graded_sol (L := g.L t) (X := X) fine (fun _ => whole_bot) id (ofMarks _ U)
  have : FinLen Λ ((g.L t).sol X Q ⊤ (ofMarks _ U) b) := gr.fin b
  have z₁ := (lip (g.L t) b _ (word_ofWord v) l st (gr.stable b)).2
  have z₂ := Layout.meet_near (Q := Q) (E := .ofWord X v) ((g.L t).splits ((sound _ (g.scale_pos t) v (high · <| .tail _ ·)).1) (fun i => ⟨_, (g.v t).pos i, g.units_eq mov t i⟩)
    (Nat.cast_le.2 (high b (by simp)))) (.of_forall fun i => le _ _ ((g.L t).pos i)) (g.tendsto_rank mov t pos fun ε p =>
      (fits v b high ε p).imp fun _ h => ⟨h.1, (tendsto_smul (g.scale_pos t)).eventually h.2.1⟩) (ofMarks _ U)
  rw [Ord.number_empty _ _ (g.scale_pos t), even v b t high, ← Ord.number_empty _ _ one] at z₂
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at x₃ x₄ z₂
  exact arith realLength_nonneg C0 lt x₁ x₂ x₃ x₄ y₁ y₂ y₃ z₁ z₂ large

end GaussianVarieties.Contract
