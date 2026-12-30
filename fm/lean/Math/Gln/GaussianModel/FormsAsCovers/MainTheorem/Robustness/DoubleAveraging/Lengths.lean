import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FormalModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FormalSheafThick
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.Main

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

set_option maxHeartbeats 800000

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {ν m x : ℝ} {τ s t T w : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R} {Λ : Type} [Ring Λ] {k : ℕ} {G : Gauge Λ} {M : Presentation c.R Λ k} {𝔞 𝔟 : Set ((ℚ × ℚ) × c.square.R)} {P : Formal c.R k}

abbrev cosetEquations (κ : c.Cell) (l F i) := finiteEquations (Layer.mult c.square (c.square.rels (κ.𝓒.coset l i))) F

abbrev gain (κ : c.Cell) (ν : ℝ) : ℝ := κ.ρ * ν / c.square.vol

abbrev slack (κ : c.Cell) (x : ℝ) : ℝ≥0∞ := .ofReal (κ.ρ * (c.M.X.tower.v / c.square.vol * x))

variable (c M G) in
abbrev IsEventuallyThickAtScale (m : ℝ) (P : Formal c.R k) : Prop := ∀ᶠ μ in scaledLengthModels c.M.X, (P.presentationModule M μ.π).Thick μ.𝓡 G c.Y {0} (μ.ν * m).toNNReal

theorem gain_pos (κ : c.Cell) (room : Room n ν τ) : 0 < gain κ ν := div_pos (mul_pos κ.ρ_pos room.pos) c.square.vol_pos

theorem areSquareEquations_few_mult (U F) : AreSquareEquations c (finiteEquations (Layer.mult c.square (c.square.rels U)) F) := ⟨finite_subfamily .., fun m => ⟨Layer.mult_subset (rels_span c U).1 m.1.1, m.2, m.1.1.1⟩⟩

theorem few_mult_subset_eqs (U F) : finiteEquations (Layer.mult c.square (c.square.rels U)) F ⊆ c.square.eqs c.square.graded U := fun _ m =>
  have ⟨_, i, _, j, e⟩ := m.1.1.2; ⟨((areSquareEquations_few_mult U F).2 m).1, e ▸ i.2.mul_right (c.square.poly_mem j)⟩

theorem bulk_le {π 𝓡 𝒢 m} (h : IsDirect c.Q c.mem true ν τ 𝓢 Φ) (thick : (P.presentationModule M π).Thick 𝓡 G c.Y 𝒢 m) (maps : 𝓢.Maps 𝓡 Prod.snd Φ) (a : 𝔞 ⊆ 𝓢.all) (b : 𝔟 ⊆ 𝓢.all) (l : t ≤ τ) :
    bulk (X := c.M.X) G M π Φ P 𝔞 𝔟 (t, T) ≤ m * .ofReal (ν / c.M.X.tower.v) * ∑ g ∈ 𝒢, c.square.G (Fixed.mult c.square 𝔞 (t, T - g)) (Fixed.mult c.square 𝔟 (t, T - g)) :=
  bulk_eq.trans_le <| Fixed.box_le (S := c.square) (t := t) (T := T) (c := .ofReal (ν / c.M.X.tower.v)) thick maps a b
    (fun _ m _ => h.shift (Graded.mem_sub m _) (Graded.mem_sub m _) rfl rfl) fun T _ _ m => h.len (a := (t, T)) m l

theorem error_eq (κ : c.Cell) (room : Room n ν τ) {y : ℝ} (py : 0 ≤ y) (pm : 0 ≤ m) :
    (y * m).toNNReal * .ofReal (ν / c.M.X.tower.v) * slack κ x = .ofReal (y * (gain κ ν * (m * x))) := by
  have := room.pos; have := c.M.X.tower.v_pos
  change ENNReal.ofReal _ * _ * _ = _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), gain]; congr 1; field_simp

theorem len_le (κ : c.Cell) (room : Room n ν τ) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (p : P.Fits (sections _) w) (thick : IsEventuallyThickAtScale c G M m P) (pm : 0 ≤ m) (px : 0 ≤ x)
    (a : AreSquareEquations c 𝔞) (b : AreSquareEquations c 𝔟) (top : T - P.e ≤ τ) (l : t ≤ τ) (near : c.square.G (Fixed.mult c.square 𝔞 (t, T)) (Fixed.mult c.square 𝔟 (t, T)) ≤ slack κ x) :
    ∀ᶠ Φ in images c ν τ, (productSubquotient (onX c) Φ T 𝔞 𝔟 P).len M G t ≤ gain κ ν * (m * x) := by
  obtain ⟨𝓢, Φ, is, count, sub⟩ := room.exists_direct true (a.union b).large
  refine (eventually_len_slab_eq_bulk_div room is count fin p a b sub top l).mono fun Φ' h => ?_
  obtain ⟨μ, e, thick, maps⟩ := (h.and (thick.and (scaledLengthModels_ring (large_maps is count)))).exists
  have := bulk_le (T := T) is thick maps (subset_union_left.trans sub) (subset_union_right.trans sub) l
  rw [Finset.sum_singleton, sub_zero] at this
  have pν := μ.pos; have pr := gain_pos κ room
  exact e.trans_le ((div_le_iff₀' pν).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) (this.trans ((mul_le_mul_right near _).trans_eq (error_eq κ room pν.le pm)))))

theorem mult_le_excess {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Diagonal.Square L n} {U 𝔞 𝔟 D} (sub : 𝔞 ⊆ S.eqs S.graded U) :
    S.G (Fixed.mult S 𝔞 D) (Fixed.mult S 𝔟 D) ≤ S.space₂.excess (S.rels U) (Layer.gens 𝔟) (Layer.deg D) :=
  S.G.mono ((Fixed.mult_mono sub).trans Fixed.mult_le_ideal) (iSup₂_le (forall_mem_image.2 fun p m => le_iSup₂_of_le p m (by rw [map_sub]; rfl)))

theorem len_finite_equations_le_bulk_add {φ : c.Direct} {U μ 𝒢 m} (room : Room n φ.ν φ.τ) (count : φ.𝓢.all.Countable) (spans : Spanning c U (eqns φ U)) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)
    (p : P.Fits (sections _) w) (maps : φ.𝓢.Maps (μ : ScaledLengthModel c.M.X).𝓡 Prod.snd φ.Φ) (mem : ∀ x ∈ P.gen ∪ P.rel, x.In μ.𝓡) (thick : (P.presentationModule M μ.π).Thick μ.𝓡 G c.Y 𝒢 m)
    (top : T - P.e ≤ φ.τ) (top' : T - P.e ≤ μ.τ) (l : t ≤ φ.τ) (pos : 0 < x) : ∀ᶠ F in atTop, ∀ᶠ Φ in images c φ.ν φ.τ,
      (smear (onX c) Φ T (finiteEquations (Layer.mult c.square (c.square.rels U)) F) P).len M G t ≤ (bulk G M μ.π φ.Φ P {(0, 1)} (c.square.eqs φ.𝓢 U) (t, T)).toReal / μ.ν + x := by
  have lim := ENNReal.Tendsto.const_mul (a := m * .ofReal (φ.ν / c.M.X.tower.v))
    (tendsto_finsetSum 𝒢 fun g _ => ENNReal.tendsto_nhds_zero.2 fun _ => spans.eventually (t, T - g)) (.inr (by finiteness))
  rw [Finset.sum_const_zero, mul_zero] at lim
  have pν := μ.pos
  refine (ENNReal.tendsto_nhds_zero.1 lim (.ofReal (μ.ν * x)) (by positivity)).mono fun F near => ?_
  have sub : finiteEquations (eqns φ U) F ⊆ finiteEquations (Layer.mult c.square (c.square.rels U)) F := fun _ m => ⟨⟨m.1.1.1.1, m.1.2⟩, m.2⟩
  have b := (areSquareEquations_few_mult U F).mono sub
  have inside : ∀ q ∈ {(0, 1)} ∪ finiteEquations (eqns φ U) F, q ∈ φ.𝓢.all ∧ 0 ≤ q.1.2 := by rintro _ (rfl | m); exacts [⟨φ.𝓢.one_mem, le_rfl⟩, ⟨m.1.1.1.2, m.1.1.2⟩]
  replace near := (bulk_le (T := T) (𝔞 := c.square.eqs φ.𝓢 U) (𝔟 := finiteEquations (eqns φ U) F) φ.is thick maps (fun _ m => m.1) (fun _ m => m.1.1.1.2) l).trans
    ((mul_le_mul_right (Finset.sum_le_sum fun g _ => mult_le_excess fun _ m => ⟨φ.is.le _ m.1, m.2⟩) _).trans near)
  filter_upwards [eventually_len_slab_eq_bulk_div room φ.is count fin p areSquareEquations_one b (inside · · |>.1) top l, rows_boxed p.gen areSquareEquations_one (T - P.e), rows_boxed p.rel areSquareEquations_one (T - P.e),
    rows_boxed p.gen (areSquareEquations_few_mult U F) (T - P.e)] with Φ h r₁ r₂ r₃
  obtain ⟨μ', e, maps', mem', le⟩ := (h.and ((scaledLengthModels_ring (large_maps φ.is count)).and ((rows_union.2 ⟨p.gen, p.rel⟩).eventually.and (scaledLengthModels_top μ.τ)))).exists
  refine (len_mono fin r₁ (rows_union.2 ⟨r₂, r₃⟩) r₁ (rows_union.2 ⟨r₂, r₃.mono (image2_subset_left sub)⟩) (within_of_subset subset_rfl)
    (within_of_subset (union_subset_union_right _ (image2_subset_left sub)))).trans (e.trans_le ?_)
  rw [← bulk_scale maps maps' fin mem mem' (D := (t, T)) top' le fun q m => (inside q m).imp_right fun k => (sub_le_sub_right (sub_le_self T k) _).trans top',
    div_add' _ _ _ pν.ne', div_le_div_iff_of_pos_right pν, mul_comm x, ← ENNReal.toReal_ofReal (mul_pos pν pos).le]
  refine ENNReal.toReal_le_add (le_trans ?_ (add_le_add le_rfl near)) (gauge_ne_top fin _ _) ENNReal.ofReal_ne_top
  rw [bulk_one, bulk_one, bulk_eq]; exact Fixed.len_near ..

theorem len_blur_eq {K R₂ : Type} [OpField K] [OpField R₂] {d : ℕ} {X : Polarised K Unit d} (M : Presentation X.Lim Λ k) (P : Formal X.Lim k) (π Φ 𝔟) {y : X.Lim → R₂} (one : y 1 = 1) :
    ((P.presentationModule M π).blur Φ y 𝔟 T).len G t = bulk G M π Φ P {(0, 1)} 𝔟 (t, T) := (Fixed.len_blur one ..).trans bulk_one.symm

theorem total_eq (κ : c.Cell) (π l) : Formula.total c.Q c.mem κ.𝓒 𝓢 Φ G (P.presentationModule M π) l t T = ∑ i, bulk (X := c.M.X) G M π Φ P {(0, 1)} (c.square.eqs 𝓢 (κ.𝓒.coset l i)) (t, T) :=
  Finset.sum_congr rfl fun i _ => len_blur_eq (X := c.M.X) (G := G) (t := t) (T := T) M P π Φ (c.square.eqs 𝓢 (κ.𝓒.coset l i)) (y := fun s => c.fst s) (map_one c.fst)

variable (M G) in
def HasBoundedAveragedLength (κ : c.Cell) (ν : ℝ) (τ b : ℚ) (B : ℝ) (t T : ℚ) : Prop := ∀ ⦃P : Formal c.R k⦄, P.Fits (sections _) (3 * b) → T - P.e ≤ τ → ∀ ε > 0,
  ∀ᶠ l in atTop, ∀ᶠ F in atTop, ∀ᶠ Φ in images c ν τ, ∑ i, (smear (onX c) Φ T (cosetEquations κ l F i) P).len M G t ≤ gain κ ν * (B * P.len M G (4 * b)) + ε

variable (c) in
theorem upper (k₁ : ℚ) : ∃ B ≥ (1 : ℝ), ∀ᶠ κ : c.Cell in c.small, ∀ᶠ b : ℚ in atTop, ∀ᶠ τ in atTop, ∀ ν, Room n ν τ → ∀ {Λ : Type} [Ring Λ] {G : Gauge Λ} {k} {M : Presentation c.R Λ k},
    G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞ → ∀ t ∈ Ioc 0 (k₁ * b), ∀ T ∈ Icc (5 * b) (6 * b), HasBoundedAveragedLength G M κ ν τ b B t T := by
  obtain ⟨B, h⟩ := Formula.upper c.Q c.mem c.𝔎 c.ι ((frank n * frank n : ℕ) + 2) k₁
  refine ⟨B + 1, by simp, ?_⟩
  filter_upwards [mem_inf_of_left ((eventually_ge_nhds one_half_lt_one).comap Setup.Cell.κ)] with κ l
  refine (h κ.𝓒 κ.isLabelled κ.sharp κ.ρ_pos l).mono fun b h => (Eventually.and h (eventually_ge_atTop (k₁ * b))).mono fun τ ⟨h, high⟩ ν room Λ _ G k M fin t mt T mT P p top ε pε => ?_
  obtain ⟨𝓢, Φ, is, count, h, spans⟩ := room.exists_direct true (h.and (eventually_countable_forall.2 fun l => eventually_all.2 fun i => directs_spanning (c := c) (κ.𝓒.coset l i)))
  obtain ⟨μ, h, maps, mem, l₁, l₂⟩ := ((scaledLengthModels_ring (h ν Φ is)).and <| (scaledLengthModels_ring (large_maps is count)).and <| (rows_union.2 ⟨p.gen, p.rel⟩).eventually.and <|
    (scaledLengthModels_top (T - P.e)).and (scaledLengthModels_top (4 * b - P.e))).exists
  obtain ⟨𝒢, m, thick, low⟩ := exists_thick fin p μ mem
  have pν := μ.pos; have pr := gain_pos κ room; have pl := Grading.zero_le_len (M := M) (G := G) (t := 4 * b) P
  refine (h maps thick low t mt T mT (.ofReal (μ.ν * (ε / 2))) (by positivity)).mono fun l h => ?_
  obtain ⟨x, px, tiny⟩ := exists_pos_mul_lt (half_pos pε) (κ.𝓒.index l)
  refine (eventually_all.2 fun i => len_finite_equations_le_bulk_add (φ := ⟨is⟩) room count (spans l i _ rfl) fin p maps mem thick top l₁ (mt.2.trans high) px).mono fun F k =>
    (eventually_all.2 k).mono fun Φ' k => (Finset.sum_le_sum fun i _ => k i).trans ?_
  replace h := ENNReal.toReal_le_add ((total_eq κ μ.π l).ge.trans h) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (gauge_ne_top fin _ _)))
    ENNReal.ofReal_ne_top
  have finite (𝔟) : bulk G M μ.π Φ P {(0, 1)} 𝔟 (t, T) ≠ ∞ := gauge_ne_top fin _ _
  rw [Formal.mdl_length_eq fin p.finite.countable μ mem l₂, ENNReal.toReal_sum fun _ _ => finite _, ENNReal.toReal_ofReal_mul _ _ pr.le, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← le_sub_iff_add_le, div_le_iff₀ pν]
  refine h.trans ?_
  linear_combination μ.ν * tiny.le + μ.ν * mul_nonneg pr.le pl

structure IsStencil (κ : c.Cell) (𝓓 : Finset ℚ) (T s : ℚ) (x : ℝ) (𝔣 : Set ((ℚ × ℚ) × c.square.R)) : Prop where
  eqs : AreSquareEquations c 𝔣
  pos : 0 ≤ x
  fine : ∃ C, κ.𝓒.IsSmall c.square C ∧ C + C < s ∧ ∀ t ∈ 𝓓, Fixed.IsFine c.square (κ.𝓒.set ⊥) C s (slack κ x) 𝔣 (t, T)

theorem IsStencil.total_le {κ : c.Cell} {𝓓} (h : IsStencil κ 𝓓 T s x 𝔞) (room : Room n ν τ) (low : ∀ t ∈ 𝓓, t ≤ τ) (pm : 0 ≤ m) : ∀ᶠ 𝓢 in c.square.graded.large, ∀ ⦃Φ⦄ ⦃μ : ScaledLengthModel c.M.X⦄,
    IsDirect c.Q c.mem true ν τ 𝓢 Φ → 𝓢.Maps μ.𝓡 Prod.snd Φ → (P.presentationModule M μ.π).Thick μ.𝓡 G c.Y {0} (μ.ν * m).toNNReal → ∀ l, ∀ t ∈ 𝓓,
      Formula.total c.Q c.mem κ.𝓒 𝓢 Φ G (P.presentationModule M μ.π) l t T ≤ bulk G M μ.π Φ P {(0, 1)} 𝔞 (t, T) + 2 * .ofReal (μ.ν * (gain κ ν * (m * x))) := by
  obtain ⟨C, small, lt, fine⟩ := h.fine
  filter_upwards [Fixed.compare (R := c.R) (y := c.fst) (T := T) (𝓓 := 𝓓) (𝒢 := {0}) (𝔣 := 𝔞) (Δ := slack κ x) (Diagonal.isPure c.Q c.mem) (Diagonal.models c.Q c.mem).solves (NeZero.ne (2 * frank n - 2))
    (fun _ _ => Fixed.side_mem c.Q c.mem true) small lt (fun t m g e => by rw [Finset.mem_singleton.1 e, sub_zero]; exact fine t m)
    (Graded.closure_le.2 (empty_subset _)) (Graded.countable_closure countable_empty), h.eqs.large] with 𝓢 key sub Φ μ is maps thick l t mt
  have := (key is.le sub (G := G) (B := (P.presentationModule M μ.π).box Φ) ((μ.ν * m).toNNReal * .ofReal (ν / c.M.X.tower.v)) (thick.pull maps)
    (fun 𝔞 a 𝔟 b t m => (bulk_eq (X := c.M.X)).ge.trans (bulk_le is thick maps a b (low t m))) l).1 t mt
  rw [Finset.sum_singleton, error_eq κ room μ.pos.le pm] at this
  exact (total_eq κ μ.π l).trans_le (by simpa only [bulk_one] using this)

variable (c) in
theorem exists_net : ∃ B > (0 : ℝ≥0), ∀ w > (0 : ℚ), ∀ hi : ℚ, ∃ 𝓔 : Finset ℚ, (∀ z ∈ 𝓔, z ∈ Ioc 0 hi) ∧ ∀ᶠ 𝓡 in (sections c.R).large, ∀ {Λ : Type} [Ring Λ] {G m} {N : SubquotientModule₂ ℚ c.R Λ},
    N.Thick 𝓡 G c.Y {0} m → ∀ b > 0, ∀ S, (∀ z ∈ 𝓔, N.len G (z * b) ≤ S) → ∀ t ∈ Icc (w * b) (hi * b), N.len G t ≤ B * S := by
  obtain ⟨B, far⟩ := Formula.macaulay_far c.uniform 1
  refine ⟨B + 1, by positivity, fun w pw hi => ⟨(Finset.Icc 1 ⌊hi / w⌋₊).image fun j : ℕ => j * w, Finset.forall_mem_image.2 fun j m =>
    have p : 0 < j := (Finset.mem_Icc.1 m).1
    ⟨mul_pos (Nat.cast_pos.2 p) pw, (le_div_iff₀ pw).1 ((Nat.le_floor_iff' p.ne').1 (Finset.mem_Icc.1 m).2)⟩, far.mono fun 𝓡 far Λ _ G m N thick b pb S bound t mt => ?_⟩⟩
  have pos := mul_pos pw pb
  have one : 1 ≤ ⌊t / (w * b)⌋₊ := Nat.le_floor (mod_cast (one_le_div pos).2 mt.1)
  have one' : (1 : ℚ) ≤ ⌊t / (w * b)⌋₊ := mod_cast one
  have up := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (t / (w * b)))
  exact (far thick (⌊t / (w * b)⌋₊ * w * b) t ((mul_assoc ..).trans_le ((le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (pos.le.trans mt.1) pos.le)))) fun g m => by
    rw [Finset.mem_singleton.1 m]; exact ⟨by positivity, by nlinarith only [up, one', pos]⟩).trans (mul_le_mul' (by simp) (bound _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2
      ⟨one, Nat.floor_le_floor ((div_le_div_of_nonneg_right mt.2 pos.le).trans_eq (mul_div_mul_right _ _ pb.ne'))⟩))))

variable (c) in
theorem lower (k₁ : ℚ) {ε : ℝ} (pos : 0 < ε) : ∃ e ∈ Ioc (0 : ℚ) 1, ∃ 𝓔 : Finset ℚ, (∀ z ∈ 𝓔, z ∈ Ioc 0 (k₁ + 7)) ∧ ∀ᶠ κ : c.Cell in c.small, ∀ᶠ b : ℚ in atTop, ∀ t ∈ Icc b (k₁ * b),
    ∀ T ∈ Icc (5 * b) (6 * b), ∀ᶠ τ in atTop, ∀ {ν 𝓓 s x 𝔣}, Room n ν τ → IsStencil κ 𝓓 T s x 𝔣 → t ∈ 𝓓 → (∀ t ∈ 𝓓, t ≤ τ) →
    ∀ {Λ : Type} [Ring Λ] {G : Gauge Λ} {k} {M : Presentation c.R Λ k} {P : Formal c.R k} {w m S}, G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞ → P.Fits (sections _) w → T - P.e ≤ τ →
    IsEventuallyThickAtScale c G M m P → 0 ≤ m → 0 < S → (∀ z ∈ 𝓔, P.len M G (z * b) ≤ S) →
      ∀ᶠ Φ in images c ν τ, gain κ ν * (P.len M G (t + T + e * b) - ε * S - 2 * (m * x)) ≤ (smear (onX c) Φ T 𝔣 P).len M G t := by
  lift ε to ℝ≥0 using pos.le
  obtain ⟨B, pB, net⟩ := exists_net c
  obtain ⟨e, me, w, pw, κ₀, lt, β, near, h⟩ := Formula.lower c.Q c.mem c.𝔎 c.ι ((frank n * frank n : ℕ) + 2) (c := ε / B) c.monomials k₁ one_pos (div_pos pos pB)
  obtain ⟨𝓔, inside, net⟩ := net w pw (k₁ + 7)
  refine ⟨e, me, 𝓔, inside, ?_⟩
  filter_upwards [mem_inf_of_left ((eventually_ge_nhds lt).comap Setup.Cell.κ), mem_inf_of_right ((eventually_smallSets_subset.2 near).comap _)] with κ l sub
  refine ((h κ.𝓒 κ.isLabelled sub κ.sharp κ.ρ_pos l).and (eventually_gt_atTop 0)).mono fun b ⟨h, pb⟩ t mt T mT => Eventually.mono (h t mt T mT)
    fun τ h ν 𝓓 s x 𝔣 room fine i low Λ _ G k M P u m S fin p top thick pm pS bound => ?_
  obtain ⟨𝓢, Φ, is, count, h, sub, total⟩ := room.exists_direct true (h.and ((areSquareEquations_one.union fine.eqs).large.and (fine.total_le (M := M) (G := G) (P := P) room low pm)))
  refine (eventually_len_slab_eq_bulk_div room is count fin p areSquareEquations_one fine.eqs sub top (low t i)).mono fun Φ' eq => ?_
  obtain ⟨μ, eq, ⟨h, net, maps⟩, thick, mem, l₁, l₂⟩ := (eq.and <| (scaledLengthModels_ring ((h ν Φ is).and (net.and (large_maps is count)))).and <| thick.and <|
    (rows_union.2 ⟨p.gen, p.rel⟩).eventually.and <| (𝓔.eventually_all.2 fun z _ => scaledLengthModels_top (z * b - P.e)).and (scaledLengthModels_top (t + T + e * b - P.e))).exists
  have len {t} (l : t - P.e ≤ μ.τ) := Formal.mdl_length_eq fin p.finite.countable μ mem l
  have pν := μ.pos; have pr := gain_pos κ room; have pl := Grading.zero_le_len (M := M) (G := G) (t := t + T + e * b) P; have px := fine.pos
  obtain ⟨l, h⟩ := (h maps thick (by simpa using mul_nonneg pw.le pb.le) (B * .ofReal (μ.ν * S)) (ENNReal.mul_pos (by simpa using pB.ne') (by positivity))
    (net thick b pb _ fun z m => by grw [len (l₁ z m), bound z m])).exists
  replace h := h.trans (add_le_add (total is maps thick l t i) le_rfl)
  have finite : bulk G M μ.π Φ P {(0, 1)} 𝔣 (t, T) ≠ ∞ := gauge_ne_top fin _ _
  rw [smear, eq, le_div_iff₀ pν]
  generalize bulk G M μ.π Φ P {(0, 1)} 𝔣 (t, T) = y at h finite
  rw [len l₂, ← mul_assoc ((ε / B : ℝ≥0) : ℝ≥0∞), ← ENNReal.coe_mul, div_mul_cancel₀ _ pB.ne'] at h
  replace h := ENNReal.toReal_le_add h (by finiteness) (by finiteness)
  rw [ENNReal.toReal_add finite (by finiteness), ENNReal.toReal_ofReal_mul _ _ pr.le, ENNReal.toReal_ofReal_mul _ _ pr.le, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  linear_combination h

end FormsAsCovers.Summit.Robustness.Second
