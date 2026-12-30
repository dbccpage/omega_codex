import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.Main
import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.NarrowFrameExactness

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergForms.Cycle.Complex
variable {G : DimGroup} {ι : Type} [Fintype ι]

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P n n' : Type} [MulAction G P] [Finite n] [Finite n'] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
  {U R : Set Site} {v δ : ℝ} {p l : List (Stop Ω G P ι)} {Y : Complex Ω G P ι n} {A : Complex Ω G P ι n'} {f : ℕ → Ω.Map n' n}

theorem Term.IsSumOfHangingFrames.allFlat {Y : Term Ω G P ι n} (h : Y.IsSumOfHangingFrames F U) (s : Y.IsSlim F v) (u : Y.sites ⊆ U) : Y.AllFlat F U := fun v' l p => by
  obtain ⟨T, C, w, h, a, b⟩ := h
  have q (i) : IsPath F _ ∅ (T i :: Y.toStop :: l) := ((p.anti (V := ∅ ∪ (T i).sites ∪ Y.sites) (by sites [(h i).2.1])).cons s (by sites [(h i).2.1])).cons (h i).1 (by simp)
  choose L m d using fun i => (q i).distributes.inf (U := sitesOf (T i :: Y.toStop :: l)) (X := C i)
    (by rintro _ ⟨D, m, rfl⟩; exact Class.inf _ (on_spaces _) ((List.mem_cons.1 m).elim (· ▸ Class.bot _) on_edges))
    (by simp only [sitesOf_cons]; sites [(h i).2.2, p.disjoint])
  let φ (X : n → Ω.Sub Unit) : Ω.Sub n := inter fun a => (X a).comap (.pull fun _ => a)
  have inf (X X') : φ X ⊓ φ X' = φ (X ⊓ X') := by ext; simp [φ, forall_and]
  have pow (X) (Q : Ω.Sub Unit) : φ X ⊓ Q.pow n = φ (X · ⊓ Q) := by ext; simp [φ, forall_and]
  have sup (X X') : φ X ⊔ φ X' = φ (X ⊔ X') := by
    ext x; simp only [φ, Lin.Sub.mem_sup, Lin.Sub.mem_inter, Lin.Sub.mem_comap, Mat.pull_app, Pi.sup_apply]
    refine ⟨fun ⟨_, a, _, b, e⟩ i => ⟨_, a i, _, b i, e ▸ rfl⟩, fun h => ?_⟩
    choose y a z b e using h; exact ⟨(y · ()), a, (z · ()), b, funext fun i => congrFun (e i) ()⟩
  refine ⟨⟨φ '' {X | ∀ i, X i ∈ L i}, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩; exact ⟨_, fun i => (L i).sup_mem (p i) (q i), (sup a b).symm⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩; exact ⟨_, fun i => (L i).inf_mem (p i) (q i), (inf a b).symm⟩
  · change _ = φ _ at a b; rw [Term.top, a, b]; simp only [pow]
    rintro _ (rfl | ⟨D, k, rfl⟩) <;> refine ⟨_, fun i => m i ?_, rfl⟩ <;> rw [Set.image_image]
    · refine ⟨(T i).edgeDiagonal Y.toTuple id 1, by simp, ?_⟩
      ext x; have := fun h : x ∈ _ => (T i).diagonalSum_le_inf Y.toTuple id 1 h; simp only [pow_unit, spaces_cons, inf_top_eq, Lin.Sub.mem_inf] at this ⊢; tauto
    · exact ⟨D, by simp at k ⊢; tauto, by simp [inf_assoc]⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩ _ ⟨c, r, rfl⟩; simp only [inf, sup]; exact congrArg φ (funext fun i => d i _ (p i) _ (q i) _ (r i))

omit [IsRich Ω] [S.Smooth] in
theorem Complex.Valid.coker (y : Y.Valid F U) (a) : (Y.coker a).Valid F U :=
  have t := y.term a
  ⟨t.mem, t.fits, ⟨t.const.1, F.const.sup t.const.2 (Class.HasMap.image (y.const a) (y.term _).const_top)⟩, t.sites, t.on_source,
    Class.sup _ t.on_rel (Class.HasMap.image (On.mono (y.on_d a) Set.sdiff_subset) (y.term _).on_top), sup_le t.rel_le (y.top a)⟩

theorem Complex.IsMap.exists_small (h : Y.IsMap A f F U) (y : Y.Valid F U) (z : A.Valid F U) (s : Y.IsSlim F v) (q : IsPath F v U l) (u : U.Countable)
    (r : R.Countable) (d : Disjoint (U ∪ sitesOf l) R) (hung : ∀ a, (A.term a).IsSumOfHangingFrames F U) (zero : ∀ a ≤ 1, A.source a = ⊥)
    (k : ∀ l', l' <+: l → ∀ a ≤ l.length + 1, (A.along l').homology a ≤ δ * rk (spaces l')) (small : l.length * δ ≤ 1) (p : List _) :
    ∃ (B : Complex Ω G P ι Unit) (g : _) (V : Set Site), V.Countable ∧ U ∪ sitesOf l ⊆ V ∧ Disjoint V R ∧ B.Valid F V ∧ ((Y.along l).cone B g).Valid F V ∧
      (∀ a, rk (B.top a) ≤ l.length * δ * rk (spaces l) ∧ (B.term a).OnPath F V (p ++ [Y.toStop] ++ l)) ∧
        ∀ N w, Stop.IsSlim ⟨N, 0⟩ F w → N.sites ⊆ R → ∀ a, a + 2 ≤ l.length → ((Y.along l).cone B g).gap N (a + 3) ≤ ((Y.cone A f).along l).gap N (a + 3) := by
  let O : Complex Ω G P ι Unit := ⟨A.toStop, ⊥, ⊥, 0⟩
  have w : A.IsSlim F v := h.stop ▸ s
  have t (a) : (O.term a).Valid F U := ⟨w.mem, w.fits w, ⟨Class.bot _, Class.bot _⟩, (z.term 0).sites, Class.bot _, Class.bot _, bot_le⟩
  have start : Stage F U 0 A O 0 := ⟨z, ⟨t, fun _ => Class.HasMap.zero, fun _ => Class.HasMap.zero, by simp [O], by simp [O], by simp [O]⟩,
    ⟨rfl, fun _ => Class.HasMap.zero, fun _ => Class.HasMap.zero, by simp, by simp, by simp⟩, rfl, fun _ _ => rfl, fun a => (hung a).allFlat w (z.term 0).sites,
    fun a => pathsAreFlat _ _ _ (t a) w rfl, fun _ a i => inf_le_of_left_le ((cycles_le a).trans (by simp [Complex.top, Complex.cone, O, zero a (by omega)]))⟩
  obtain ⟨B, g, V, c, m, e, st, b⟩ := start.along (β := 0) (p := p ++ [Y.toStop]) pathsAreFlat w q u r d
    (fun a => ⟨by simp [O, Complex.top], A.toStop, [], by simp [h.stop], ⊥, Class.bot _, Class.bot _, rfl⟩) (by simpa using k) (by simpa)
  have f' := (h.along y z s q).mono m
  refine ⟨B, _, V, c, m, e, st.source, (f'.comp st.map).cone ((y.along s q).1.mono m) st.source st.zero,
    by simpa only [zero_add] using b, fun N w t n a i => ?_⟩
  have o := e.mono_right n
  have x := st.hang (T := ⟨N, 0⟩) (l := []) ⟨t, o, trivial⟩ (a := a + 3) (by omega)
  rw [test_nil, exactOn_top, cone_hang st.map.stop] at x
  rw [gap, gap, cone_along h.stop, cone_hang f'.stop, cone_hang (f'.comp st.map).stop]
  refine div_le_div_of_nonneg_right ((homology_cone_comp (f'.hang (T := ⟨N, 0⟩) ((y.along s q).1.mono m) st.target o)
    (st.map.hang (T := ⟨N, 0⟩) st.target st.source o)).trans ?_) N.unit_pos.le
  rw [homology, excess_eq_zero₂.2 x, zero_add]

end

set_option maxHeartbeats 800000 in
variable (G ι) in
theorem exists_near (β : ℝ) : ∃ c L : ℕ, ∀ (v : ℝ) (k : ℕ), ∃ (w : ℝ) (W : Finset (ι → Width)), (∀ u ∈ W, ∀ i a, max 1 v ≤ u i a) ∧ ∀ v' ≥ v, ∃ C > 0, ∃ size,
    ∀ {Ω K : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor K] [Complete K] [IsRich K] {P : Type} [MulAction G P] {S : Variety Ω G P}
      [S.Smooth] {F : S.Ground} (𝒜 : FormsOn K ι F) {𝒰} (X : F.Power 𝒰) {U} {Y : Complex Ω G P ι Unit} {p M T l η}, Small.Serves 𝒜 β → (𝒰 : Filter ℕ) ≤ atTop →
      U.Countable → Y.Valid F U → IsPath F v ∅ p → p.length ≤ k → sitesOf p ⊆ U → (∀ a, (Y.term a).OnPath F U p) → IsPath F v' U (M :: T :: l) →
      l.length = L → (∀ i a, w ≤ (M.frame i).width a) → (∀ X ∈ T :: l, ∀ i a, (X.frame i).width a ≤ v) → Turns S (M :: T :: l) → 0 < η → C * η ≤ 1 →
      (∀ u ∈ W, ∃ N : Tuple Ω G P ι, Disjoint U N.sites ∧ (∀ i, N.frame i ∈ F.frames ∧ (N.frame i).width = u i) ∧ ∀ a < 2 * c, Y.gap N (a + 1) ≤ η) →
        letI Y' := Y.along (M :: T :: l); ∃ (Z : Term _ G _ ι (Unit ⊕ Unit)) (V : Set Site), V.Countable ∧ Z.Valid X.ground V ∧ Z.IsGood X.ground size ∧
          Z.IsSlim X.ground v' ∧ Stop.IsLim (fun _ => F) (fun _ => Y'.toStop) Z.toStop ∧ Z.sites = Y'.sites ∧
          dist Z.top (udiag 𝒰 Ω ((Y'.top c).prod ⊥)) ≤ C * η * rk (spaces (M :: T :: l)) ∧
          dist Z.rel (udiag 𝒰 Ω ((Y'.bounds c).prod ⊥)) ≤ C * η * rk (spaces (M :: T :: l)) := by
  classical
  obtain ⟨s, dim⟩ : ∃ s, s = 2 * G.m * Fintype.card ι + 2 * G.m * Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨r, round⟩ := Small.exists_small G ι (s + 2)
  refine ⟨r + 3 + s, r + s + 2, fun v k => ?_⟩
  obtain ⟨w, W, one, round⟩ := round v (max 1 (reach G ι (max (pathSize G ι (max v 2) (k + (r + s + 4))) β) + 1)) (by positivity)
  refine ⟨w, W, one, fun v' hv => ?_⟩
  obtain ⟨C, round⟩ := round v' hv; obtain ⟨W', all⟩ := exists_surjective_nat (ι → ℚ)
  refine ⟨2 * ((r + s + 2 : ℕ) * (|C| + 1)), by positivity, max 2 (pathSize G ι v' (k + (r + s + 4))), ?_⟩
  intro Ω K _ _ _ _ _ _ P _ S _ F 𝒜 𝒰 X U Y p M T l η tied free u y hp len sub path q hl hw narrow turns pos small gaps
  have := Fact.mk tied.1
  have pρ := (units_pos _).trans_le ((isPath_append (l := [M, T])).1 q).1.units_le
  have ρ : rk (spaces (M :: T :: l)) = _ := q.rk_spaces (p := [M, T])
  have u' := u.union (countable_sitesOf (M :: T :: l))
  choose N mem width off using fun x => F.exists_tuple u' (w := fun i _ => max 1 (min 2 (W' x i : ℝ))) fun i a => by positivity
  have slim (x) : Stop.IsSlim ⟨N x, 0⟩ F 2 := ⟨mem x, by simp [width], by simp, by simp⟩
  have pl := (units_pos l).trans_le q.2.2.2.2.units_le
  have y' := y.along (l := [M, T]) (((path 0).isSlim hp).mono hv) ((isPath_append (l := [M, T])).1 q).1
  have key (j : ℕ) : ∃ (B : Complex Ω G P ι Unit) (g : _) (V : Set Site), V.Countable ∧ U ∪ sitesOf (M :: T :: l) ⊆ V ∧ Disjoint V (⋃ x, (N x).sites) ∧
      B.Valid F V ∧ ((Y.along (M :: T :: l)).cone B g).Valid F V ∧ (∀ a, rk (B.top a) ≤ l.length * ((|C| + 1) * η * rk (spaces [M, T])) * rk (spaces l) ∧
        (B.term a).OnPath F V (p ++ M :: T :: l)) ∧
        ∀ x < j, ∀ a ∈ Finset.Ioc (r + 3) (r + 3 + s), ((Y.along (M :: T :: l)).cone B g).gap (N x) a ≤ 1 / (j + 1) := by
    obtain ⟨_, _, A, f, V, c, m, q', d, z, h, hung, zero, a, b⟩ := round (tied.2 _ _) u y hp (by omega) path q (by omega) hw narrow turns pos.le
      (fun x m => (gaps x m).imp fun _ h => ⟨h.1, h.2.1, fun a m => h.2.2 a (by omega)⟩) (Set.countable_iUnion fun x => (N x).countable) (Set.disjoint_iUnion_right.2 off)
      (.image N (.range j)) (Finset.forall_mem_image.2 fun x _ => ⟨slim x, Set.subset_iUnion (N · |>.sites) x⟩)
      (min (1 / (j + 1)) (η * rk (spaces [M, T]) * rk (spaces l))) (by positivity)
    obtain ⟨B, g, V', c', m', d', b₁, b₂, b₃, b₄⟩ := h.exists_small (δ := (|C| + 1) * η * rk (spaces [M, T])) (y'.1.mono (by simpa [Set.union_assoc] using m)) z y'.2 q' c
      (Set.countable_iUnion fun x => (N x).countable) (d.union_left (Set.disjoint_iUnion_right.2 fun x => (off x).mono_left fun _ m => .inr (.inr (.inr m))))
      hung zero (fun l' x i e => (a l' x i (by omega)).trans <| by
        obtain ⟨l₂, rfl⟩ := x
        have h := ((isPath_append (l := M :: T :: l')).1 q).1
        have h : rk (spaces (M :: T :: l')) = _ := h.rk_spaces (p := [M, T])
        have := rk_nonneg (spaces (M :: T :: l'))
        grw [min_le_right, le_abs_self C, h, spaces_append, inf_le_left]; exact le_of_eq (by ring)) (by grw [hl, rk_le_one]; linarith) (p ++ [M])
    refine ⟨B, g, V', c', by simp only [sitesOf_cons]; sites, d', b₁, b₂, by simpa [Complex.hang] using b₃, fun x lt a m => ?_⟩
    rw [Finset.mem_Ioc] at m
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ a by omega)
    exact (b₄ _ _ (slim x) (Set.subset_iUnion (fun x => (N x).sites) x) a (by omega)).trans ((b _ (Finset.mem_image_of_mem _ (by simpa)) _ (by simp; omega)).trans (min_le_left ..))
  clear round
  choose B g V c m d b cone rank gap using key
  have i := Set.subset_iUnion V
  have stop (j) : (B j).toStop = (Y.along (M :: T :: l)).toStop := by
    have := (rank j 0).2.last.symm.trans ((path 0).along q).last; rw [← along_term] at this; exact Option.some_injective _ this
  obtain ⟨Z, lim, same, z, t, good, p', hp', eq, parts⟩ := exists_good_limit (k := k + (r + s + 4)) X (Set.countable_iUnion c) (isPath_append.2 ⟨hp.mono hv, q.anti (by simpa)⟩)
    (by simp; omega) ((y.along (((path 0).isSlim hp).mono hv) q).1.mono ((m 0).trans (i 0))) (fun j => (b j).mono (i j)) (fun j => (cone j).mono (i j))
    (fun a => by rw [along_term]; exact ((path a).along q).mono ((m 0).trans (i 0))) fun j a => (rank j a).2.mono (i j)
  refine ⟨Z.coker (r + 3 + s), _, Set.countable_iUnion c, z.coker _, ?_, t, (lim.term 0).stop, same, ?_, ?_⟩
  · rw [show r + 3 + s = r + 3 + 2 * G.m * Fintype.card ι + 2 * G.m * Fintype.card ι by omega]
    refine z.isGood_coker (good · |>.mono (le_max_right 2 _)) le_rfl fun a j x big => ?_
    rw [Finset.mem_Ioc] at j; obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 * G.m * Fintype.card ι ≤ a by omega)
    refine z.isExact_of_narrow (Set.countable_iUnion c) hp' (by rw [eq, sitesOf_append]; exact (Set.union_subset_union_left _ sub).trans ((m 0).trans (i 0))) parts
      (fun x range => ?_) x (le_of_max_le_left <| big ·)
    obtain ⟨x, rfl⟩ := all x
    obtain ⟨N', h, e, k⟩ := X.exists_tuple (mem x)
    have o : Disjoint (⋃ j, V j) N'.sites := e ▸ Set.disjoint_iUnion_left.2 fun j => Set.disjoint_iUnion_right.1 (d j) _
    refine ⟨N', o, fun i => ⟨k i, fun b => by rw [← h.width 0 i, width, min_eq_right (mod_cast (range i).2), max_eq_right (mod_cast (range i).1)]⟩,
      fun n _ => tendsto_nhds_unique (lim.gap X.isLim h
      ⟨o.mono_left (z.term 0).sites, t.fits t, fun i => t.fits_of i (k i) fun a => h.width 0 i ▸ ((slim _).width i a).1⟩ _) ?_⟩
    exact squeeze_zero' (.of_forall fun _ => div_nonneg (exc_nonneg ..) (N _).unit_pos.le) (free ((eventually_gt_atTop x).mono (gap · x · _ (Finset.mem_Ioc.2 (by omega)))))
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left free)
  · refine le_of_tendsto' ((lim.term _).top.dist ⟨inferInstance, ulim_const_eq_ultrapowerDiagonal ..⟩) fun j => ?_
    change dist (((Y.along (M :: T :: l)).cone (B j) (g j)).top (r + 3 + s)) _ ≤ _
    rw [cone_top (stop j), dist_prod_bot, ← hl, ρ]; linarith [(rank j (r + 3 + s - 1)).1, rk_nonneg ((B j).top (r + 3 + s - 1))]
  · refine le_of_tendsto' ((lim.bounds _).dist ⟨inferInstance, ulim_const_eq_ultrapowerDiagonal ..⟩) fun j => (dist_bounds_cone (stop j) (b j) _).trans ?_
    rw [← hl, ρ]; linarith [(rank j (r + 3 + s - 1)).1, (rank j (r + 3 + s)).1]

end SteinbergForms.Cycle
