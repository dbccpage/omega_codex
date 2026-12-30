import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.BaseInclusion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.Rays

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Good
open Filter Topology Summit.Main _root_.FormsAsCovers.Summit.Joint Far.Short
open Real (exp)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Summit.Fibres (polars)
open Summit.Prime.Strong (AreInnerWalls SlopedWallSystem lineTest)
open Summit.Near.Top (IsShape IsFit)
variable {G : Given} {C : Choices G} {Θ : Polytopes.Thetas G.n} {P : Type} [Divisors P]

theorem poly_of_shape {ι : Type} {d n k} {X : Summit.Model P d} {u : ι → P → ℝ} (h : IsShape n X u k) (i) : Link.IsPoly X (u i) := by
  classical
  obtain ⟨κ, _, _, -, v, top⟩ := h
  have := Fintype.ofFinite κ
  refine ⟨n, _, ⟨Finset.univ.image (v i), Finset.univ_nonempty.image _, rfl⟩, funext fun p => ?_⟩
  obtain ⟨⟨j, e⟩, le⟩ := top i p
  exact (Finset.sup'_le _ _ (Finset.forall_mem_image.2 fun j _ => le ⟨j, rfl⟩)).antisymm (e.ge.trans (Finset.le_sup' (X.val n p) (Finset.mem_image_of_mem _ (Finset.mem_univ j))))

theorem free_of {H : P × ℝ → ℝ} (large : ∃ δ > (0 : ℝ), δ • majorant ≤ H) (p : P) {a b c u v : ℝ} (ne : v ≠ 0) (e : ∀ t, a * H (p, t) + b * v + c * (u + max t 0) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨δ, δ0, le⟩ := large
  obtain rfl : a = 0 := by
    by_contra zero
    have pos := div_nonneg (abs_nonneg (H (p, 0))) δ0.le
    have far := e (-(|H (p, 0)| / δ)); have near := e 0
    rw [max_eq_right (neg_nonpos.2 pos)] at far; rw [max_self] at near
    have l : δ * (majorant p + |(-(|H (p, 0)| / δ))|) ≤ H (p, 0) := (le (p, _)).trans (mul_left_cancel₀ zero (by linarith only [far, near])).le
    rw [abs_neg, abs_of_nonneg pos, mul_add, mul_div_cancel₀ _ δ0.ne'] at l
    linarith only [l, mul_pos δ0 (Grand.Limit.majorant_pos p), le_abs_self (H (p, 0))]
  have near := e 0; have far := e 1
  rw [max_eq_left zero_le_one] at far; rw [max_self] at near
  obtain rfl : c = 0 := by linarith only [far, near]
  exact ⟨rfl, (mul_eq_zero_iff_right ne).1 (by linarith only [near])⟩

theorem turned_one {d} {H : (convex (P × ℝ)).Convex} (t : Transport.Test H) : Prime.Strong.turned d 1 0 t = t :=
  LinearMap.ext fun χ => congrArg t (by rw [map_one, map_one]; exact funext fun _ => congrArg χ (add_zero _))

theorem _root_.FormsAsCovers.Summit.Prime.Strong.Ribs.turn_one {d} [NeZero d] {X : Summit.Model P d} {H} {W : Deg H} (Λ : Prime.Strong.Ribs X W) (f : (P → ℝ) → P → ℝ) :
    Λ.turn (MvPolynomial.rename f 1) = Λ := by rw [map_one, Prime.Strong.Ribs.turn, turned_one]

variable (C Θ) in
theorem eventually_ne : ∀ᶠ j in atTop, Θ.Q (fun p => (C.pr p).chain) j ≠ 0 := by
  obtain ⟨v, pos, lim⟩ := (C.T.isShtukas C.atlases.one).exists_volume Θ
  refine (lim.eventually_const_lt pos).mono fun j l zero => l.ne' ((congrArg _ (zero.trans (zero_smul ℝ 0).symm)).trans ?_)
  rw [Polytopes.volOn_smul, zero_pow (by have := C.T.rank; omega), zero_mul]

variable (G) in
theorem eventually_below : ∀ᶠ C : Choices G in choices G, Prime.Strong.Below C.top ((C.fast + C.slow) ∘ C.place 0) (tameSize C ∘ C.place 0) :=
  (Prime.Strong.eventually_low G).mono fun C ⟨r, e⟩ => ⟨r, e.pull (C.onPlace 0)⟩

variable [C.HasGrids]

variable (C Θ) in
def _root_.FormsAsCovers.Summit.Main.Choices.IsKeeled (u : Fin 2) (x : ℂ) (s : ℚ) (Ω : ℕ → C.T.P × ℝ → ℝ) (F : C.T.P → ℝ) (J o M N₁ N₂ : ℕ) : Prop := letI π := C.place u
  ∃ R K : ℕ, (0 < R ∧ 0 < K) ∧ ∀ᶠ c : ℝ in atTop, ∀ α > 0, ∀ S : ℕ, ∃ δ ≥ 0, ∀ᶠ j in atTop, ∃ (ι : Type) (_ : Finite ι), ∃ η > 0, ∃ ω : ℝ → ℝ, (∀ B, 0 < ω B) ∧
  ∃ B : (convex (C.T.P × ℝ)).Convex, ∃ᶠ E : ℕ in atTop, ∃ V : ℕ → C.T.P → ℝ, (∀ l, (IsSolid C (V l) ∧ ∃ a > (0 : ℝ), tameSize C ≤ a • V l) ∧
    (∃ c : ℝ, V l ≤ c • tameSize C) ∧ ∃ c : ℝ, IsConvex (c • V l + (C.bandData.B s - (l : ℝ) • C.fast)⁺)) ∧
  ∀ᶠ H : (convex _).Convex in polars C.Top, ∀ [Fact (C.top.IsBig H.1)], (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
  ∃ (q : Deg H) (Z : ℕ → Deg H), (q.1 = C.polytope Θ K j ∘ π + (C.nearLine 1 ⊔ 0) ∧ ∀ l, (Z l).1 = V l ∘ C.place 0) ∧
  ∀ {z W U : Deg H} {N t T 𝓦 k a σ} (Λ : SlopedWallSystem (X := C.top) N z W t T U 𝓦 k a σ S), B.1 ∘ Prod.map π (id : ℝ → ℝ) ∈ Deg Λ.H' →
    (Λ.τ = (exp s)⁻¹ • lineTest (dim C.top) ((C.bandData.ζ x s).pull π) (C.bandData.B s ∘ π) (exp s) Λ.H' ∧ (Λ.F 1).1 = F ∘ π ∧
      ∀ i, (Λ.Ω i).1 = (S : ℝ) • Ω i ∘ Prod.map π id ∧ (Λ.w i).K.1 = equation C s i ∘ Prod.map π id) → M ≤ N → Covers.Cvx ((R : ℝ) • q - U) →
    ∀ {A : C.base.counted.Atlas} {g : A.model.Hom C.total C.base.pull}, g.change = C.base.hom.change → ∀ (Φ : Prime.Term.Footing C.toScene A C.surface.F) y, |y| ≤ 1 →
      Λ.Decides ι (Degrees.coords (dim C.top) N₁ N₂) (Prime.Term.bareRing Φ.holds (g.lower.trans C.lower)) ((R : ℝ) • q) q Z E J o M δ y c η α ω

set_option maxHeartbeats 3200000 in
theorem Eleven.isKeeled (X : Eleven C Θ) {a} (short : IsSound (C.shortWing a)) (fit : ∀ r > (0 : ℕ), ∃ k > 0, ∀ᶠ j in atTop, IsFit C k (C.polytope Θ r j)) (J) :
    ∃ o M N₁ N₂, ∀ (u x) {s : ℚ} {Ω F σ}, AreInnerWalls C s (equation C s) Ω F σ → C.IsKeeled Θ u x s Ω F J o M N₁ N₂ := by
  obtain ⟨o, M, N₁, N₂, c, c0, main⟩ := Prime.Strong.exists_decides (dim C.top) J
  refine ⟨o, M, N₁, N₂, fun u x s Ω F σ ribs => ?_⟩
  obtain ⟨⟨K, K0, r, r0, t, t0, bases⟩, b, mix⟩ := And.intro (X.exists_bases s ribs) (exists_mix short x s)
  obtain ⟨⟨R, large, R0⟩, _, -, fit⟩ := And.intro (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (2 * (dim C.total + 2) * Degrees.stretch (dim C.top))).and (eventually_gt_atTop 0)).exists (fit K K0)
  obtain ⟨n, m, n0, m0, et⟩ : ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ (t : ℝ) * m = n := ⟨t.num.toNat, t.den, by simpa, t.den_pos,
    by rw [← Int.cast_natCast t.num.toNat, Int.toNat_of_nonneg (Rat.num_pos.2 t0).le]; exact_mod_cast t.mul_den_eq_num⟩
  replace t0 : (0 : ℝ) < t := mod_cast t0
  refine ⟨R, K, ⟨R0, K0⟩, (main r r0).mono fun size main α α0 S => ?_⟩
  obtain ⟨β, β0, small⟩ := exists_pos_mul_lt α0 (c * (R * K * t * ∑ p, |b p|))
  obtain ⟨J₀, 𝓣, unit, δ, δ0, bases⟩ := bases β β0
  obtain ⟨σ', σ0, bases⟩ := bases (R * K) (by positivity) S S.cast_nonneg
  refine ⟨σ' + 1, by positivity, ?_⟩
  filter_upwards [bases, fit, eventually_ne C Θ] with j bases fit ne
  have point : Link.IsPoly C.top (C.nearLine 1 ⊔ 0) :=
    let ⟨_, k⟩ := (Summit.Near.Top.shape_segment (Summit.Near.Top.inChart_unit C 0) fun _ : Unit => 1).exists; by simpa only [Nat.cast_one, one_smul] using! poly_of_shape k ()
  obtain ⟨ι, fin, main⟩ := main (C.onPlace u) J₀ R (q₀ := C.polytope Θ K j ∘ C.place u + (C.nearLine 1 ⊔ 0)) (U₀ := C.polytope Θ K j) (by have := C.T.rank; dsimp only [dim]; omega) large unit
    (poly_of_shape (fit.shape.choose_spec u).exists.choose_spec 0) (by rwa [add_sub_cancel_left])
    (let ⟨j⟩ := C.two.line.line.hasPower; let ⟨T, k, _⟩ := Prime.StrongRankDescent.exists_grounded j (Link.copier C.top.self); ⟨_, T, k⟩)
  obtain ⟨ε, ε0, rfl⟩ : ∃ ε > 0, c * (R * K * t * (∑ p, |b p|) * |β|) + ε = α := exists_pos_add_of_lt' (by rw [abs_of_pos β0]; exact lt_of_eq_of_lt (by ring) small)
  obtain ⟨η, η0, ζ, ζ0, ω, ω0, main⟩ := main δ δ0 ε ε0
  obtain ⟨B, ⟨Q, h, eQ, am, bases⟩, mix⟩ := (bases.and_eventually mix).exists
  have grows {k} (z : 0 < k) : Tendsto (k * ·) atTop atTop := tendsto_atTop_mono (Nat.le_mul_of_pos_left · z) tendsto_id
  have whole := grows (show 0 < R * K * n by positivity)
  refine ⟨ι, fin, η, η0, ω, ω0, B, whole.frequently (Eventually.frequently ?_)⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.comp (grows m0)).eventually bases, eventually_gt_atTop 0,
    ((tendsto_natCast_atTop_atTop.comp whole).const_mul_atTop ζ0).eventually_ge_atTop (2 * (σ' + 1))] with e bases e0 long
  have eE : ((R * K * n * e : ℕ) : ℝ) = R * K * t * (m * e : ℕ) := by push_cast; rw [← et]; ring
  replace e0 := Nat.mul_pos m0 e0
  dsimp only [Function.comp_apply] at bases long
  generalize R * K * n * e = E at eE long ⊢; generalize m * e = e at eE e0 bases
  rw [← eE] at bases
  obtain ⟨Z, z, ⟨Z₀, _, slight, y, y0, form⟩, each, decided⟩ := bases
  have E0 : 0 < (E / t : ℝ) := by rw [eE]; positivity
  let V (l) : C.T.P → ℝ := (E / t : ℝ) • ((Z l).1 ⟨·, 0⟩)
  obtain ⟨flat, walls⟩ := ribs.middle (Prime.Term.solidCone C) (by
    simp only [List.forall_mem_cons]; exact ⟨IsSolid.wall X.inner s, IsSolid.isSolid_neg_of_isConvex X.inner s (Prime.Strong.convex_base s).1, IsSolid.fast, IsSolid.slow, IsSolid.size, nofun⟩)
  have solid (l) : IsSolid C (V l) := .smul (by rw [form]; exact slight.middle.1.2.add ((IsSolid.smul flat (mul_pos two_pos t0).le).add (IsSolid.smul (walls l) y0.le))) E0.le
  have above (l) : ∃ a > (0 : ℝ), tameSize C ≤ a • V l := by
    obtain ⟨a, a0, le⟩ := (each l).2.mem.1.2
    refine ⟨a / (E / t), div_pos a0 E0, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ E0.ne']
    exact fun p => by simpa [Diagonal.True.Footed.size_line, X.inner.size_eq] using! le (p, 0)
  have below (l) : ∃ a : ℝ, V l ≤ a • tameSize C := by
    obtain ⟨a, -, le⟩ := (each l).2.mem.1.1.exists_abs_le
    refine ⟨E / t * a, le_of_le_of_eq (smul_le_smul_of_nonneg_left (fun p => ?_) E0.le) (mul_smul ..).symm⟩
    simpa [Diagonal.True.Footed.size_line, X.inner.size_eq] using! le_of_abs_le (le (p, 0))
  have roof (l) : IsConvex ((e / (E / t) : ℝ) • V l + (C.bandData.B s - (l : ℝ) • C.fast)⁺) := by
    refine ((Summit.Line.isConvex_middle (each l).2.small.1).const_mul e.cast_nonneg).congr fun p => ?_
    have key {z w v : ℝ} (k : w = (e : ℝ)⁻¹ * (v - max (exp s * 0) 0)⁺) : e * (z + w) = e / (E / t) * (E / t * z) + v⁺ := by
      rw [k, mul_zero, max_self, sub_zero, mul_add, mul_inv_cancel_left₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ E0.ne']
    exact key (congrFun (each l).1 (p, 0))
  refine ⟨V, fun l => ⟨⟨solid l, above l⟩, below l, _, roof l⟩, ?_⟩
  have mem {v : C.Top → ℝ} (k : IsConvex v) := Summit.Fibres.polars_mem (FormsAsCovers.Tests.Space.mem_div (Y := convex _) k)
  have up {v} (k : IsConvex v) : IsConvex (v ∘ C.place u) := (C.onPlace u).isPull.convex k
  filter_upwards [mem ((up fit.plus.1).add (show IsConvex (C.nearLine 1 ⊔ 0) from let ⟨_, _, k, e⟩ := point; e ▸ C.top.isConvex k)), eventually_countable_forall.2 fun l => mem (up (solid l).convex)] with H mq mV _ major
  refine ⟨⟨_, mq⟩, (⟨_, mV ·⟩), ⟨rfl, fun l => Prime.Term.solid_place (solid l) u⟩, ?_⟩
  rintro _ W U N _ _ _ _ _ _ Λ dom ⟨eτ, eF, eΩ⟩ deep high A g inclusion Φ
  refine main Λ (k := K) (e := e) (dom := dom) (τ := fun b i => prime C s b B (i + 1)) (Q := Q) (h := h) (Z := Z) (z := z)
    ⟨⟨K0, t0, e0, σ0⟩, Set.image_subset_range _ _, fun i _ V => by rw [eτ]; exact mix (C.onPlace u) dom _ V, ⟨am, ?_⟩, fun l => ?_, fun l => ?_, decided⟩ (X.hasBase inclusion Φ u) major
    ⟨deep, eE, long⟩ ⟨congrArg ((K : ℝ) • ·) eQ, fun zero => ne (funext fun p => (mul_eq_zero_iff_left (Nat.cast_ne_zero.2 K0.ne')).1
      (congrFun zero ((((((Twin.diag _ p, 0), 0), 0), 0), 0), 0))), rfl, add_nonneg (fun _ => fit.plus.2 _) le_sup_right, high⟩ fun l => ⟨rfl, fun a b c zero => ?_⟩
  · exact (congrArg IsConvex eQ).mpr (Summit.Line.isConvex_fst (Polytopes.isHull_hull (C.T.isShtukas C.atlases.one).units (Θ.finite j) (Θ.nonempty j) _).convex)
  · obtain ⟨eq, k⟩ := each l
    exact ⟨k.mem.2.comes.convex, k.nonneg, eq ▸ smul_nonneg (by positivity) (posPart_nonneg _), k.lean, by rw [Covers.In, one_smul]; exact k.small⟩
  · refine ⟨Subtype.ext ((congrArg (· ∘ Prod.map (C.place u) id) (each l).1).trans (congrArg ((e : ℝ)⁻¹ • ·) (eΩ l).2.symm)),
      ((C.onPlace u).line.isPull.convex (each l).2.above).congr fun p => ?_⟩
    have key {z a f f' w w' : ℝ} (x : f' = f) (y : w' = S * w) : z - t * a - t * (2 * f + S / E * w) = z - t * a - t * (2 * f' + (E : ℝ)⁻¹ * w') := by rw [x, y]; ring
    exact key (congrFun eF p.1) (congrFun (eΩ l).1 p)
  obtain ⟨⟨p⟩, _, _, le⟩ := And.intro (Divisors.nonempty (C.T.tameBase C.target.square.full).Place) (above l)
  exact free_of major (((((Twin.diag _ p.1, 0), 0), 0), 0), 0) (c := c) (u := C.polytope Θ K j p.1) (right_ne_zero_of_mul ((Grand.Limit.majorant_pos p).trans_le (le p.1)).ne')
    fun t => congr($(zero).1 ((((((Twin.diag _ p.1, 0), 0), 0), 0), 0), t))

omit [C.HasGrids] in
variable (G) in
theorem exists_keeled : ∃ Θ : Choices G → Polytopes.Thetas G.n, (∀ C A, Θ { C with atlases := A } = Θ C) ∧ ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids] J,
    ∃ o M N₁ N₂, ∀ (u x) {s : ℚ} {Ω F σ}, AreInnerWalls C s (equation C s) Ω F σ → C.IsKeeled (Θ C) u x s Ω F J o M N₁ N₂ := by
  obtain ⟨Θ, early, eleven⟩ := exists_eleven G
  refine ⟨Θ, early, ?_⟩
  filter_upwards [eleven, points G, Summit.Near.Top.eventually_isFit Θ early] with C eleven sound fit grids
  exact (eleven grids).elim fun X => X.isKeeled (sound.1 ⟨1, by simp⟩).1.1 fit

end FormsAsCovers.Summit.Robustness.Good
