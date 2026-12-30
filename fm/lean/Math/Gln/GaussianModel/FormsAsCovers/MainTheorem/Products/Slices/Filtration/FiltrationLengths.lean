import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.ApproximateSummand

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.Flight
open Grand.Limit Stage Finset Row Slices

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F} {g g' t o : Point}
  {I J T A B Y Z : W.Part} {η τ ρ : ℝ} {R q : ℕ} {f u v : ℚ≥0} {b : Bridge 𝒟 R (Dir.fast.by (R * f))} {S : Stairs 𝒟 (g + Dir.fast.by (R * f)) f R}
set_option linter.unusedSectionVars false

theorem excess_le_excess_map_add_excess_inf_comap (z : W.Scalar t) (g) (I J K : W.Part) : exc g I J ≤ exc (g + t) (z.endo.map I) K + exc g (I ⊓ z.endo.comap K) J := by
  rw [z.scalar_excess_map_eq_comap, ← excess_inf_right₂]; exact excess_mono₂ le_rfl inf_le_right g

theorem steady_le (h : 𝒟.Steady g A T v τ) (s : Sits g B T) (z : W.Scalar t) (eq : t = Dir.fast.by u) (l : u ≤ v) (unit : z.IsFixed) :
    exc g B A ≤ exc (g + t) (z.endo.map B) (𝒟.span t A) + τ := by
  subst eq
  exact (excess_le_excess_map_add_excess_inf_comap z ..).trans (add_le_add le_rfl (((s.inf (.of_le le_rfl)).excess_le_excess₂ (.of_le le_rfl)).trans (h.into z l unit)))

theorem moved_mono : Monotone b.moved := fun I J l => le_sup_left.trans ((moved_sup b I J).symm.trans (congrArg _ (sup_of_le_right l))).le

theorem moved_le (h : Held b g T I η τ) (l : u ≤ 3 * R * f) :
    exc (g + Dir.fast.by (R * f) + Dir.fast.by u) (𝒟.span (Dir.fast.by u) (b.moved I)) (𝒟.span (Dir.fast.by (R * f) + Dir.fast.by u) I) ≤ τ := by
  rw [add_assoc, by_add]
  exact (excess_sup_left_le ..).trans ((add_le_add (h.moved u l) (excess_eq_zero_of_le le_sup_right _).le).trans_eq (add_zero τ))

theorem rise [fits : Δ.Fits 𝒟] {A B Y : Δ.At 𝒟 g} (hA : Held b g T A.1 η τ) (hB : Held b g T B.1 η τ) (le : A ≤ B) (l : f ≤ 3 * R * f) (upper : Y.1 ≤ b.roof ⊓ B.1 ⊔ A.1) (c) :
    ex (generatedRow b f rfl Y) (generatedRow b f rfl A) ≤ ex Y A + ex ((proj b A.2.has c).map B) ((proj b A.2.has c).map Y) + 4 * η := by
  obtain ⟨y, unit⟩ := exists_unit W f
  have t := drift hA hB y l unit rfl
  have fills := ((roofed hA hB le).fills c).1
  have sup I J : generatedRow (Δ := Δ) (g := g) b f rfl (I ⊔ J) = generatedRow b f rfl I ⊔ generatedRow b f rfl J :=
    Deform.At.ext ((congrArg (𝒟.span _) (moved_sup b I.1 J.1)).trans (𝒟.span_sup ..))
  obtain ⟨G, eq⟩ : ∃ G : Δ.At 𝒟 g, ⟨_, hA.respects.isDef⟩ = G := ⟨_, rfl⟩
  replace upper : Y ≤ G ⊓ B ⊔ A := eq ▸ upper
  have has := (generatedRow b f rfl A).2.has
  have graph : (proj b has c).Into (generatedRow b f rfl G) η := fun I J i j => by
    subst eq
    have k := (proj b has c).le_ex (A := ⟨_, .bot has⟩) (Slices.bot_le J) i j le_rfl
    rw [sup_of_le_left ((proj b has c).mono (a := ⟨_, .bot has⟩) (Slices.bot_le J)), ex_val _ ⟨_, .bot has⟩] at k
    exact k.trans (add_le_add le_rfl ((excess_mono₂ (inf_le_inf_left _ ((b.π c).gc.monotone_u (sup_le (fits.fine.map_bot (b.op_π c)) le_rfl))) le_rfl _).trans
      (hA.respects.later c (u := f) (by simp))))
  set z := times (Δ := Δ) (b.x.mul y) A.2.has (by simp) (add_assoc ..).symm
  have comm I : (proj b has c).map (z.map I) = z.map ((proj b A.2.has c).map I) := Deform.At.ext <| by
    change (b.π c).map ((b.x.mul y).endo.map I.1 ⊔ 𝒟.bot) ⊔ 𝒟.bot = (b.x.mul y).endo.map ((b.π c).map I.1 ⊔ 𝒟.bot) ⊔ 𝒟.bot
    rw [map_sup_bot fits.fine (b.op_π c), map_sup_bot fits.fine (fits.fine.scalar _), Scalar.map_comm]
  rw [eq] at fills
  clear_value z
  generalize generatedRow (Δ := Δ) (g := g) b f rfl = L at *
  generalize proj (Δ := Δ) b has c = π' at *
  generalize proj (Δ := Δ) b A.2.has c = π at *
  have a := (ex_mono ((t.mono upper).trans_eq (sup ..)) (le_refl (L A))).trans (ex_sup_le ..)
  have k := (ex_mono (π'.mono (t.mono (inf_le_right (a := G) (b := B)))) (π'.mono (t.le (G ⊓ A)))).trans (ex_trans _ (π'.map (z.map B)) _)
  have m : ex (π'.map (z.map B)) (π'.map (z.map (G ⊓ A))) ≤ ex (π.map B) (π.map (G ⊓ A)) := by rw [comm, comm]; exact z.ex_le ..
  linarith [ex_of_le (le_refl (L A)), ex_mono (le_refl (L (G ⊓ B))) (t.mono (inf_le_right (a := G) (b := A))), graph (t.mono (inf_le_left (b := B))) (t.mono (inf_le_left (b := A))),
    (π'.ex_le ..).trans t.right, ex_trans (π.map B) (π.map Y) (π.map (G ⊓ A)), ex_trans (π.map Y) (π.map A) (π.map (G ⊓ A)), π.ex_le Y A, hA.small]

theorem _root_.FormsAsCovers.Summit.Products.Lat.Bridge.climbs (b : Bridge 𝒟 R (Dir.fast.by (R * f))) (Δ : Deform F) [fits : Δ.Fits 𝒟] (big : 1 ≤ R) (a : 𝒟.Def g A) (h : 𝒟.Def g B)
    (y : 𝒟.Def g Y) (le : A ≤ B) (held : ∀ i ≤ q, ∀ j ≤ 2 * q, ∃ T, ∀ I ∈ [A, B], Held b (g + grid q i j 0) T (𝒟.span (grid q i j 0) I) η τ) (lower : A ≤ Y)
    (upper : Y ≤ b.roof ⊓ B ⊔ A) (loss : ∀ i ≤ q, ∀ j ≤ q, ∀ c, letI o := grid q i j 0; exc (g + o) ((b.π c).map (𝒟.span o B)) ((b.π c).map (𝒟.span o Y) ⊔ 𝒟.bot) ≤ ρ)
    (base : gap (g + Dir.fast.by (R * f)) S.A (𝒟.span (Dir.fast.by (R * f)) A) = 0) (top : gap (g + Dir.fast.by (R * f)) S.Z (b.moved Y ⊔ S.A) = 0) :
    S.Climbs q A B (ρ + 9 * η) τ := by
  have fine := fits.fine
  have inside : Y ≤ B := upper.trans (sup_le inf_le_right le)
  have row t o : g + Dir.fast.by (R * f) + (t + o) = g + o + Dir.fast.by (R * f) + t := by abel
  have span {I} (h : 𝒟.Def g I) t o : Same (g + Dir.fast.by (R * f) + (t + o)) (𝒟.span (Dir.fast.by (R * f) + (t + o)) I) (𝒟.span (Dir.fast.by (R * f) + t) (𝒟.span o I)) :=
    (same_spans fine h (by abel) (add_assoc ..).symm).symm
  have left t o := (((Same.of base).span (𝒟 := 𝒟) (t + o)).trans (same_spans fine a rfl (add_assoc ..).symm)).trans (span a t o)
  have right t o : Same (g + Dir.fast.by (R * f) + (t + o)) (𝒟.span (t + o) S.Z) (𝒟.span t (b.moved (𝒟.span o Y)) ⊔ 𝒟.span (Dir.fast.by (R * f) + t) (𝒟.span o A)) := by
    have k := same_spans fine (moved_def b y) (add_comm o t) rfl
    refine ((Same.of top).span (𝒟 := 𝒟) _).trans ?_
    rw [𝒟.span_sup, ← span_moved b fine]
    exact ⟨k.2.sup (left t o).1, k.1.sup (left t o).2⟩
  have short {n : ℕ} (l : n ≤ R + 2) : n * f ≤ 3 * R * f := mul_le_mul_of_nonneg_right (by norm_cast; omega) (by simp)
  refine ⟨base, fun n l i li j lj => ?_, fun i li j lj => ?_⟩ <;> obtain ⟨T, k⟩ := held i li j (by omega)
  · rw [(right ..).exc (span h ..), row]
    refine (excess_sup_left_le ..).trans ?_
    rw [excess_eq_zero_of_le (𝒟.span_mono _ (𝒟.span_mono _ le)), add_zero]
    exact (excess_mono₂ (𝒟.span_mono _ (moved_mono (𝒟.span_mono _ inside))) le_rfl _).trans (moved_le (k B (by simp)) (short l))
  have hA := k A (by simp)
  have hB := k B (by simp)
  have flat := grid_flat q i j
  replace loss := loss i li j lj true
  generalize grid q i j 0 = o at *
  have l : f ≤ 3 * R * f := by simpa only [Nat.cast_one, one_mul] using short (n := 1) (by omega)
  have r := rise (Δ := Δ) (A := ⟨_, a.span fine flat⟩) (B := ⟨_, h.span fine flat⟩) (Y := ⟨_, y.span fine flat⟩) hA hB (𝒟.span_mono o (lower.trans inside)) l
    ((𝒟.span_mono o upper).trans (span_inf_sup_le o)) true
  rw [ex_val, ex_val, ex_val] at r
  replace r := (excess_triangle₃ ..).trans (add_le_add (r.trans (add_le_add (add_le_add le_rfl ((excess_sup_left_le ..).trans (add_le_add loss (excess_eq_zero_of_le le_sup_right _).le))) le_rfl)) (moved_le hA l))
  have zero := (right 0 o).exc (left 0 o)
  rw [zero_add, add_zero, excess_sup_self₂, (moved_def b (y.span fine flat)).span_zero fine] at zero
  dsimp only
  rw [zero, (right ..).exc (left ..), excess_sup_self₂, row, add_right_comm g _ o]
  refine r.trans ?_
  have s := (steady_le hA.steady (hB.sits.mono (𝒟.span_mono o inside) le_rfl) b.x rfl (mul_le_mul_of_nonneg_right (by norm_cast; omega) (by simp)) b.fixed).trans
    (add_le_add (excess_mono₂ (le_sup_left.trans (first_le b _)) le_rfl _) le_rfl)
  dsimp only
  linarith only [s, hA.small, (excess_nonneg₃ ..).trans hA.respects.move]

theorem _root_.FormsAsCovers.Summit.Products.Lat.Stairs.Climbs.copy {W' : Stage F} {𝒟' : Family W'} (h : S.Climbs q A B ρ τ) (fine : 𝒟.IsFine) (a : 𝒟.Def g A) (b : 𝒟.Def g B)
    (t : Transfer 𝒟 𝒟') : (S.copy t).Climbs q (t.map g A) (t.map g B) ρ τ := by
  have key {g g' I J} e e' (i : 𝒟.Def g I) (j : 𝒟.Def g' J) (eq : g' + e' = g + e) (x : e .slow = 0 ∧ e .round = 0 ∧ e .rest = 0) (y : e' .slow = 0 ∧ e' .round = 0 ∧ e' .rest = 0) :
      exc (g + e) (𝒟'.span e (t.map g I)) (𝒟'.span e' (t.map g' J)) = exc (g + e) (𝒟.span e I) (𝒟.span e' J) := by
    have k := Same.of (t.span y.1 y.2.1 y.2.2 j)
    rw [eq] at k
    rw [← (Same.of (t.span x.1 x.2.1 x.2.2 i)).exc k, t.exc (i.span fine x.1) (eq ▸ j.span fine y.1)]
  refine ⟨?_, fun n l i li j lj => (key _ _ S.right b (add_assoc ..).symm (by simp [grid]) (by simp [grid])).trans_le (h.inside n l i li j lj), fun i li j lj => ?_⟩
  · have d := a.span fine (e := Dir.fast.by (R * f)) rfl
    have k := (Same.of (show gap _ (t.map _ S.A) (t.map _ _) = 0 by rw [gap, t.exc S.left d, t.exc d S.left]; exact h.base)).trans (.of (t.span rfl rfl rfl a))
    exact gap_eq_zero.2 ⟨k.1, k.2⟩
  · dsimp only [Stairs.copy]
    rw [key _ _ S.right S.left rfl, key _ _ S.right S.left rfl]
    · exact h.first i li j lj
    all_goals simp [grid]

theorem into_le {z : W.Scalar (Dir.fast.by f)} {n i j : ℕ} (h : S.Climbs q A B ρ τ) (s : 𝒟.Still g q A B T (4 * R * f) τ) (fine : 𝒟.IsFine) (a : 𝒟.Def g A) (b : 𝒟.Def g B) (big : 2 ≤ R)
    (unit : z.IsFixed) (l : n ≤ R + 2) (li : i ≤ q) (lj : j ≤ 2 * q) : letI o := grid q i j 0; letI t (n : ℕ) := Dir.fast.by (n * f) + o
    exc (g + Dir.fast.by (R * f) + t n) (𝒟.span (t n) S.Z) (𝒟.span (t n) S.A) ≤ exc (g + o) (𝒟.span o B) (𝒟.span o A) + 2 * τ ∧
    exc (g + Dir.fast.by (R * f) + t n) (𝒟.span (t n) S.Z ⊓ z.endo.comap (𝒟.span (t (n + 1)) S.A)) (𝒟.span (t n) S.A) ≤ 3 * τ := by
  have inside := h.inside n l i li j lj
  have hA := s.steady A (by simp) i li j lj
  have hB := s.steady B (by simp) i li j lj
  generalize grid q i j 0 = o at *
  have span {I} (h : 𝒟.Def g I) u : Same (g + Dir.fast.by (R * f) + (Dir.fast.by u + o)) (𝒟.span (Dir.fast.by (R * f) + (Dir.fast.by u + o)) I)
      (𝒟.span (Dir.fast.by (R * f + u)) (𝒟.span o I)) := (same_spans fine h (by rw [← by_add]; abel) (add_assoc ..).symm).symm
  have left u := (((Same.of h.base).span (𝒟 := 𝒟) _).trans (same_spans fine a rfl (add_assoc ..).symm)).trans (span a u)
  have next : Sits (g + Dir.fast.by (R * f) + (Dir.fast.by (n * f) + o) + Dir.fast.by f) (𝒟.span (Dir.fast.by ((n + 1 : ℕ) * f) + o) S.A)
      (𝒟.span (Dir.fast.by (R * f + n * f) + Dir.fast.by f) (𝒟.span o A)) := by
    rw [by_add, add_assoc (R * f), Nat.cast_succ, add_one_mul]; exact ((left _).cast (by rw [← by_add]; abel)).1
  refine And.imp_right (((Sits.of_le le_rfl).inf (next.comap z)).excess_le_excess₂ (.of_le le_rfl)).trans ?_
  have row : g + Dir.fast.by (R * f) + (Dir.fast.by (n * f) + o) = g + o + Dir.fast.by (R * f + n * f) := by rw [← by_add]; abel
  rw [(Same.refl _).exc (span b _), row] at inside
  rw [(Same.refl _).exc (left _), (Same.refl _).exc (left _), row]
  have short : R * f + n * f + f ≤ 4 * R * f := by rw [← add_mul, ← add_one_mul]; exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (by simp)
  have sits : Sits (g + o) (𝒟.span o B) (𝒟.span o T) := (s.sits.span o).sup (.of_le le_rfl)
  clear row next left span
  generalize R * f + n * f = u at *
  generalize 𝒟.span (Dir.fast.by (n * f) + o) S.Z = Z at *
  generalize 𝒟.span o A = A at *
  generalize 𝒟.span o B = B at *
  generalize g + o = g at *
  obtain ⟨y, yu⟩ := exists_unit W u
  have long := steady_le hA sits (y.mul z) (by_add ..) short (yu.mul unit)
  rw [y.map_mul, ← add_assoc, z.scalar_excess_map_eq_comap] at long
  have le := z.endo.gc.le_u (map_spans (𝒟 := 𝒟) (o := Dir.fast.by u) z rfl A)
  generalize z.endo.comap _ = K at *
  have near := (excess_mono₂ le_rfl (sup_le_sup_left (le_sup_right : 𝒟.bot ≤ 𝒟.span (Dir.fast.by u) A) _) _).trans
    ((excess_triangle₃ ..).trans (add_le_add inside (hB.onto y (le_self_add.trans short) yu)))
  have size := (excess_sup_self₂ ..).trans_le ((excess_mono₂ le_rfl ((map_le_span y A).trans le_sup_left : _ ≤ 𝒟.span _ A) _).trans (y.excess_scalar_map_le g B A))
  replace long := long.trans (add_le_add (excess_mono₂ (le_sup_left (b := 𝒟.span (Dir.fast.by u) A)) le_rfl _) le_rfl)
  change exc _ _ (_ ⊔ 𝒟.span _ A) ≤ _ at near
  change exc _ (_ ⊔ 𝒟.span _ A) (𝒟.span _ A) ≤ _ at size
  generalize 𝒟.span (Dir.fast.by u) A = A' at *
  generalize y.endo.map B ⊔ A' = V at *
  generalize g + Dir.fast.by u = g' at *
  have eq := excess_inf_right₂ g' V K A'
  rw [inf_of_le_right le] at eq
  exact ⟨by linarith [excess_triangle₃ g' Z V A'], by linarith [excess_triangle₃ g' (Z ⊓ K) (V ⊓ K) A', excess_inf_inf_le₂ g' Z K V K, excess_self₂ g' K]⟩

end FormsAsCovers.Summit.Products.Lat.Flight
