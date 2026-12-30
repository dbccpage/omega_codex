import Gln.Reciprocity.FontaineMazur.GrowingRank.PolynomialLine.Polynomials
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

noncomputable section

open NumberField IsDedekindDomain Finset Filter Topology MetricLattice

namespace FontaineMazurTheory.Format.Orders

variable {F : Type} [Field F] [NumberField F] {𝔭 : HeightOneSpectrum (𝓞 F)} {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ}
  {V : FieldDepths P F}

theorem mem_pow_iff_le_ord {x : 𝓞 F} (ne : x ≠ 0) (k : ℕ) : x ∈ 𝔭.asIdeal ^ k ↔ (k : ℝ) ≤ 𝔭.ord (x : F) := by
  rw [← 𝔭.intValuation_le_pow_iff_mem, ← 𝔭.valuation_of_algebraMap (K := F), ← Int.cast_natCast (R := ℝ), Int.cast_le,
    HeightOneSpectrum.ord, Valuation.ord, le_neg, WithZero.log_le_iff_le_exp (by simpa)]

theorem closeness_nonneg (z z' : OnePoint (𝓞 F)) : 0 ≤ Line.closeness 𝔭 z z' := by
  cases z <;> cases z' <;> first | exact le_rfl | exact Int.cast_nonneg (𝔭.ord_algebraMap_nonneg _)

theorem reduce_le_reduce {ι : Type} {U U' : Submodule F (ι → F)} {b d : ℕ} (le : U ≤ U') (h : b ≤ d) : reduce 𝔭 d U ≤ reduce 𝔭 b U' :=
  sup_le_sup (fun _ hx => le hx) (Submodule.smul_mono_left (Ideal.pow_le_pow_right h))

theorem colength_cokernel_le {ι : Type} [Fintype ι] {M U U' : Submodule F (ι → F)} {b d : ℕ} (hU : U ≤ M) (hU' : U' ≤ M) (le : b ≤ d)
    {ρ : 𝓞 F} (ne : ρ ≠ 0) (ord : (𝔭.ord (ρ : F) : ℝ) ≤ b) (kills : ∀ x ∈ points M, ρ • x ∈ points U ⊔ points U') :
    colength (reduce 𝔭 d U ⊔ reduce 𝔭 d U') + colength (reduce 𝔭 b M) ≤
      colength (reduce 𝔭 d M) + colength (reduce 𝔭 b U ⊔ reduce 𝔭 b U') := by
  obtain ⟨s, unit, dvd⟩ : ∃ s ∉ 𝔭.asIdeal, ∀ x ∈ 𝔭.asIdeal ^ b, ρ ∣ x * s := by
    classical
    obtain ⟨Q, top, eq⟩ := Ideal.eq_prime_pow_mul_coprime (I := .span {ρ}) (by simpa) 𝔭.asIdeal
    obtain ⟨s, hs, out⟩ := SetLike.not_le_iff_exists.1 fun le : Q ≤ 𝔭.asIdeal => 𝔭.isPrime.ne_top (sup_of_le_left le ▸ top)
    have := ((mem_pow_iff_le_ord ne _).1 (Ideal.mul_le_inf (eq.le (Ideal.mem_span_singleton_self ρ))).1).trans ord
    exact ⟨s, out, fun x hx => Ideal.mem_span_singleton.1 (eq.ge (Ideal.mul_mem_mul (Ideal.pow_le_pow_right (Nat.cast_le.1 this) hx) hs))⟩
  have above (n) : Above 𝔭 n (reduce 𝔭 n U ⊔ reduce 𝔭 n U') := le_sup_of_le_left above_reduce
  have both (n) : reduce 𝔭 n U ⊔ reduce 𝔭 n U' = points U ⊔ points U' ⊔ 𝔭.asIdeal ^ n • ⊤ := (sup_sup_distrib_right ..).symm
  have meet : reduce 𝔭 d M ⊓ (reduce 𝔭 b U ⊔ reduce 𝔭 b U') ≤ reduce 𝔭 d U ⊔ reduce 𝔭 d U' := by
    have sum : points U ⊔ points U' ≤ reduce 𝔭 d U ⊔ reduce 𝔭 d U' := sup_le_sup le_sup_left le_sup_left
    rw [reduce, sup_comm (points M), sup_inf_assoc_of_le _ ((above b).mono le), both b, inf_comm,
      sup_inf_assoc_of_le _ (sup_le (fun _ hx => hU hx) fun _ hx => hU' hx)]
    refine sup_le (above d) (sup_le sum fun x ⟨deep, mem⟩ => (above d).mem_of_smul_mem unit (sum ?_))
    choose w hw using fun i => dvd _ (mem_smul_top.1 deep i)
    have eq : s • x = ρ • w := funext fun i => (mul_comm ..).trans (hw i)
    refine eq ▸ kills w (mem_points.2 ((M.smul_mem_iff (RingOfIntegers.coe_ne_zero_iff.2 ne)).1 ?_))
    exact mem_points.1 (eq ▸ (points M).smul_mem s mem)
  have h1 := Above.colength_anti (le_inf above_reduce ((above b).mono le)) meet
  have h2 := Above.colength_anti (le_sup_of_le_left above_reduce) (sup_le (reduce_le_reduce (𝔭 := 𝔭) (le_refl M) le)
    (sup_le (reduce_le_reduce hU le_rfl) (reduce_le_reduce hU' le_rfl)))
  have h3 := (above_reduce (U := M)).colength_sup_add_inf ((above b).mono le)
  omega

section Limit
variable {α : ℝ → Type} [∀ h, Fintype (α h)] (Φ : Formats G V) (p : ∀ h, Placement (α h)) {M U U' : ∀ h, Submodule F (α h → F)} {b d : ℝ}

theorem sub_top : Φ.sub p ⊤ = ⊤ := by
  have := (Φ.isLimit p).nonempty
  refine eq_of_le_of_val_le le_top (ge_of_tendsto' ((Φ.isLimit p).tendsto_val .top) fun h => ?_)
  rw [Pi.top_apply, finrank_top]
  simp

theorem sub_inf {T : Type} (s : Finset T) {U : T → ∀ h, Submodule F (α h → F)} (h : ∀ t, Moderate (U t)) :
    (s.inf fun t => Φ.sub p (U t)) = Φ.sub p (s.inf U) := by
  induction s using cons_induction with
  | empty => exact (sub_top Φ p).symm
  | cons t s _ ih => rw [inf_cons, inf_cons, ih, (Φ.isLimit p).inf (h t) (.finset_inf s h)]

variable (hU : Moderate U) (hU' : Moderate U')
include hU hU'

theorem sub_mono (le : ∀ᶠ h in atTop, U h ≤ U' h) : Φ.sub p U ≤ Φ.sub p U' := by
  refine inf_eq_left.1 (eq_of_le_of_val_le inf_le_left ?_)
  rw [← (Φ.isLimit p).inf hU hU']
  refine le_of_tendsto_of_tendsto ((Φ.isLimit p).tendsto_val hU) ((Φ.isLimit p).tendsto_val (hU.inf hU')) ?_
  filter_upwards [Φ.le_atTop le] with h le
  rw [Pi.inf_apply, inf_of_le_left le]

variable (𝔭) in
theorem tendsto_colength_sup (hd : 0 ≤ d) :
    Tendsto (fun h => 𝔭.normalizedLogNorm * colength (reduce 𝔭 ⌊d * h⌋₊ (U h) ⊔ reduce 𝔭 ⌊d * h⌋₊ (U' h)) / (Fintype.card (α h) * h))
      Φ.filter (𝓝 (-val ((Φ.sub p U).red (d • V 𝔭) ⊔ (Φ.sub p U').red (d • V 𝔭)))) := by
  have one {U} (h : Moderate U) := (Φ.isLimit p).tendsto_colength 𝔭 (J := Unit) (d := fun _ => d) (fun _ => h) fun _ => hd
  have two := (Φ.isLimit p).tendsto_colength 𝔭 (U := (cond · U U')) (d := fun _ => d) (Bool.forall_bool.2 ⟨hU', hU⟩) fun _ => hd
  convert ((one hU).add (one hU')).sub two using 2 with h
  · have := congrArg (Nat.cast (R := ℝ)) ((above_reduce (𝔭 := 𝔭) (n := ⌊d * h⌋₊) (U := U h)).colength_sup_add_inf (above_reduce (U := U' h)))
    simp only [iInf_const, iInf_bool_eq, cond_true, cond_false, Nat.cast_add] at this ⊢
    rw [eq_sub_of_add_eq this]
    ring
  · simp
    linarith [val_sup_add_val_inf ((Φ.sub p U).red (d • V 𝔭)) ((Φ.sub p U').red (d • V 𝔭))]

theorem red_le (hd : 0 ≤ d) (le : ∀ᶠ h in atTop, points (U h) ≤ reduce 𝔭 ⌊d * h⌋₊ (U' h)) :
    (Φ.sub p U).red (d • V 𝔭) ≤ (Φ.sub p U').red (d • V 𝔭) := by
  have := tendsto_nhds_unique_of_eventuallyEq (tendsto_colength_sup 𝔭 Φ p hU hU' hd) (tendsto_colength_sup 𝔭 Φ p hU' hU' hd) <| by
    filter_upwards [Φ.le_atTop le] with h le
    rw [sup_idem, sup_of_le_right (a := reduce 𝔭 _ (U h)) (sup_le le above_reduce)]
  exact right_eq_sup.1 (eq_of_le_of_val_le le_sup_right (by simpa using this.ge))

theorem cut_le (hM : Moderate M) (hb : 0 ≤ b) (hd : 0 ≤ d) (le : ∀ᶠ h in atTop, U h ≤ M h ∧ U' h ≤ M h)
    (kills : ∀ᶠ h in atTop, ∃ ρ : 𝓞 F, ρ ≠ 0 ∧ (𝔭.ord (ρ : F) : ℝ) ≤ ⌊b * h⌋₊ ∧ ∀ x ∈ points (M h), ρ • x ∈ points (U h) ⊔ points (U' h)) :
    (Φ.sub p M).red (d • V 𝔭) ⊓ (⊥ : G.Sub).red (b • V 𝔭) ≤ (Φ.sub p U).red (d • V 𝔭) ⊔ (Φ.sub p U').red (d • V 𝔭) := by
  have deeper {b d : ℝ} (le : b ≤ d) : b • V 𝔭 ≤ d • V 𝔭 := smul_le_smul_of_nonneg_right le (V.nonneg 𝔭)
  obtain bd | bd := le_total d b
  · exact inf_le_right.trans (le_sup_of_le_left ((Bundle.Sub.red_anti (deeper bd) _).trans (Bundle.Sub.red_mono bot_le _)))
  have key := le_of_tendsto_of_tendsto ((tendsto_colength_sup 𝔭 Φ p hU hU' hd).add (tendsto_colength_sup 𝔭 Φ p hM hM hb))
    ((tendsto_colength_sup 𝔭 Φ p hM hM hd).add (tendsto_colength_sup 𝔭 Φ p hU hU' hb)) <| Eventually.filter_mono Φ.le_atTop <| by
      filter_upwards [le, kills, eventually_ge_atTop 0] with h le ⟨ρ, ne, ord, kills⟩ h0
      have : 0 ≤ 𝔭.normalizedLogNorm := V.size_eq 𝔭 ▸ size_nonneg (V.nonneg 𝔭)
      simp only [sup_idem, ← add_div, ← mul_add, ← Nat.cast_add]
      grw [colength_cokernel_le le.1 le.2 (by gcongr) ne ord kills]
  have h1 := sub_mono Φ p hU hM (le.mono fun _ h => h.1)
  have h2 := sub_mono Φ p hU' hM (le.mono fun _ h => h.2)
  generalize Φ.sub p U = U, Φ.sub p U' = U', Φ.sub p M = M at key h1 h2
  have low : -(b • V 𝔭) +ᵥ G.o ≤ U.red (b • V 𝔭) ⊔ U'.red (b • V 𝔭) := le_sup_of_le_left (U.le_red _)
  have h3 := val_mono ((M.red_sup_vadd (deeper bd)).ge.trans (sup_le_sup_left low _))
  simp only [sup_idem] at key
  rw [Bundle.Sub.red_bot]
  exact (inf_le_inf_left _ low).trans (eq_of_le_of_val_le (le_inf (sup_le (U.red_mono h1 _) (U'.red_mono h2 _))
    (sup_le_sup (U.red_anti (deeper bd)) (U'.red_anti (deeper bd))))
    (by linarith [val_sup_add_val_inf (M.red (d • V 𝔭)) (U.red (b • V 𝔭) ⊔ U'.red (b • V 𝔭))])).ge

end Limit

theorem lineFamily_anti {n s s' h : ℝ} (h0 : 0 ≤ h) (le : s ≤ s') (c : OnePoint (𝓞 F)) : lineFamily n c s' h ≤ lineFamily n c s h :=
  fun _ hx => mem_vanishing.2 fun j lt => mem_vanishing.1 hx j (lt.trans_le (by gcongr))

theorem sum_floor_le {T : Type} [Fintype T] {s : T → ℝ} {n h : ℝ} (s0 : 0 ≤ s) (le : ∑ t, s t ≤ n) (h0 : 0 ≤ h) :
    ∑ t, ⌊s t * h⌋₊ ≤ ⌊n * h⌋₊ + 1 := Nat.le_succ_of_le <| Nat.le_floor <| by
  grw [← le, sum_mul, Nat.cast_sum]
  exact sum_le_sum fun t _ => Nat.floor_le (mul_nonneg (s0 t) h0)

theorem eventually_bezout {T : Type} [Fintype T] {c : T → OnePoint (𝓞 F)} (inj : c.Injective) {s s' : T → ℝ} {b : ℝ} (s0 : 0 ≤ s) (s0' : 0 ≤ s')
    (b0 : 0 ≤ b) (lt : ∑ t with s' t < s t, ∑ u with s u < s' u, (s t - s' t + (s' u - s u)) * Line.closeness 𝔭 (c t) (c u) < b) :
    ∀ᶠ h in atTop, Bezout 𝔭 (finitePart c fun t => ⌊s t * h⌋₊ - ⌊s' t * h⌋₊) (finitePart c fun t => ⌊s' t * h⌋₊ - ⌊s t * h⌋₊) ⌊b * h⌋₊ := by
  have diff {x y : ℝ} (y0 : 0 ≤ y) (lt : y < x) : Tendsto (fun h : ℝ => (⌊x * h⌋₊ - ⌊y * h⌋₊ : ℕ) / h) atTop (𝓝 (x - y)) :=
    ((tendsto_nat_floor_mul_div_atTop (y0.trans lt.le)).sub (tendsto_nat_floor_mul_div_atTop y0)).congr' <| by
      filter_upwards [eventually_ge_atTop 0] with h h0
      rw [Nat.cast_sub (by gcongr), sub_div]
  filter_upwards [Tendsto.eventually_lt (tendsto_finsetSum _ fun t (ht : t ∈ ({t | s' t < s t} : Finset T)) =>
    tendsto_finsetSum _ fun u (hu : u ∈ ({u | s u < s' u} : Finset T)) =>
      ((diff (s0' t) (mem_filter.1 ht).2).add (diff (s0 u) (mem_filter.1 hu).2)).mul_const (Line.closeness 𝔭 (c t) (c u)))
    (tendsto_nat_floor_mul_div_atTop b0) lt, eventually_gt_atTop 0] with h lt h0
  simp only [← add_div, div_mul_eq_mul_div, ← sum_div, div_lt_div_iff_of_pos_right h0] at lt
  have only (s s' : T → ℝ) : (finitePart c fun t => ⌊s t * h⌋₊ - ⌊s' t * h⌋₊) =
      ∏ t with s' t < s t, equation (c t) ^ (⌊s t * h⌋₊ - ⌊s' t * h⌋₊) := by
    refine (prod_filter_of_ne fun t _ ne => not_le.1 fun le => ne ?_).symm
    beta_reduce
    rw [Nat.sub_eq_zero_of_le (by gcongr), pow_zero]
  have weaken {f g b b'} (le : b < b') : Bezout 𝔭 f g b → Bezout 𝔭 f g b' := fun ⟨ρ, u, v, ne, h, eq⟩ => ⟨ρ, u, v, ne, h.trans le.le, eq⟩
  rw [only, only]
  exact weaken lt (.prod fun t ht => .symm (.prod fun u hu => .symm (bezout_equation (inj.ne (by grind)) _ _)))

theorem exists_line (Φ : Formats G V) {n : ℝ} (pos : 0 < n) : ∃ L : Line G.toBundle V n, L.sub = Φ.lineSub n := by
  have mod := moderate_lineFamily (F := F) n
  refine ⟨⟨Φ.lineSub n, pos, fun c s s' le => ?_, fun c => ?_, fun c s => ?_, fun {T _ c s} inj s0 le => ?_,
    fun 𝔭 T _ c s s' b d inj s0 s0' le hd hb => ?_, fun 𝔭 c c' s t d s0 t0 hd le => ?_⟩, rfl⟩
  · exact sub_mono Φ _ (mod _ _) (mod _ _) ((eventually_ge_atTop 0).mono fun h h0 => lineFamily_anti h0 le c)
  · exact top_unique ((sub_top Φ _).ge.trans (sub_mono Φ _ .top (mod _ _) (.of_forall fun h x _ => mem_vanishing.2 (by simp))))
  · exact ((Φ.isLimit _).degGE (mod c s).choose_spec).finDeg
  · simp only [Formats.lineSub, sub_inf Φ _ _ fun _ => mod _ _]
    refine tendsto_nhds_unique ((Φ.isLimit _).tendsto_val (.finset_inf _ fun _ => mod _ _)) (Tendsto.mono_left ?_ Φ.le_atTop)
    refine (((tendsto_finsetSum _ fun t _ => tendsto_nat_floor_mul_div_atTop (s0 t)).div
      (add_zero n ▸ (tendsto_nat_floor_mul_div_atTop pos.le).add tendsto_inv_atTop_zero) pos.ne').const_sub 1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with h h0
    rw [Finset.inf_apply]
    unfold lineFamily
    rw [finrank_inf inj, Nat.cast_sub (sum_floor_le s0 le h0.le)]
    simp only [Pi.div_apply, ← sum_div, Fintype.card_fin, Nat.cast_sum, Nat.cast_succ, add_zero]
    generalize ∑ t, (⌊s t * h⌋₊ : ℝ) = x
    field_simp
  · have b0 : 0 ≤ b := hb.trans' (sum_nonneg fun t ht => sum_nonneg fun u hu => mul_nonneg (by grind) (closeness_nonneg ..))
    have cut (M : G.Sub) : M.cut (-(b • V 𝔭) +ᵥ G.o) (-(d • V 𝔭) +ᵥ G.o) ≤
        M.red (d • V 𝔭) ⊓ (⊥ : G.Sub).red (b • V 𝔭) ⊔ (-(d • V 𝔭) +ᵥ G.o) := by
      rw [M.cut_eq inf_le_left (Bundle.Lat.neg_vadd_le (smul_nonneg b0 (V.nonneg 𝔭)) _) inf_le_right, Bundle.Sub.red_bot]
      unfold Bundle.Sub.red
      gcongr
      exact inf_le_right
    simp only [Formats.lineSub, sub_inf Φ _ _ fun _ => mod _ _]
    refine (cut _).trans (sup_le ?_ (le_sup_of_le_left (Bundle.Sub.le_red ..)))
    refine le_of_tendsto (x := 𝓝[>] b) (tendsto_const_nhds.inf_nhds
      (((tendsto_id.mono_left nhdsWithin_le_nhds).smul_const (V 𝔭)).subRed tendsto_const_nhds))
      (eventually_nhdsWithin_of_forall fun b' (lt : b < b') => ?_)
    refine cut_le Φ _ (.finset_inf _ fun _ => mod _ _) (.finset_inf _ fun _ => mod _ _) (.finset_inf _ fun _ => mod _ _)
      (b0.trans lt.le) hd ?_ ?_ <;> simp only [Finset.inf_apply]
    · exact (eventually_ge_atTop 0).mono fun h h0 => ⟨inf_mono_fun fun _ _ => lineFamily_anti h0 (min_le_left ..) _,
        inf_mono_fun fun _ _ => lineFamily_anti h0 (min_le_right ..) _⟩
    filter_upwards [eventually_bezout inj s0 s0' (b0.trans lt.le) (hb.trans_lt lt), eventually_ge_atTop 0] with h ⟨ρ, u, v, ne, ord, eq⟩ h0
    have mono : Monotone fun x : ℝ => ⌊x * h⌋₊ := fun _ _ _ => by dsimp only; gcongr
    exact ⟨ρ, ne, ord, fun x hx => smul_mem_sup (e := (⌊s · * h⌋₊)) (e' := (⌊s' · * h⌋₊)) inj
      (by simpa only [mono.map_max] using sum_floor_le (fun t => le_max_of_le_left (s0 t)) le h0) eq
      (by simpa only [lineFamily, mono.map_min] using hx)⟩
  · obtain rfl | d0 := hd.eq_or_lt
    · simp
    cases c <;> cases c' <;> try exact (d0.not_ge (le.trans_eq (mul_zero t))).elim
    rename_i z z'
    refine red_le Φ _ (mod _ _) (mod _ _) hd ((eventually_ge_atTop 0).mono fun h h0 => mem_reduce_of_near (j := ⌊t * h⌋₊) ?_ ?_)
    · exact Nat.le_floor (by rw [Nat.cast_add, add_mul]; gcongr <;> exact Nat.floor_le (by positivity))
    obtain zero | ne := eq_or_ne (z - z') 0
    · simp [zero]
    have := closeness_nonneg (𝔭 := 𝔭) z z'
    grw [mem_pow_iff_le_ord (pow_ne_zero _ ne), Nat.floor_le (by positivity), le, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le this).trans (by simp [Line.closeness, HeightOneSpectrum.ord_pow])

end FontaineMazurTheory.Format.Orders
