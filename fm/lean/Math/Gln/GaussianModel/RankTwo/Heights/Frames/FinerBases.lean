import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesInBases
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.FlatProducts
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.SmallBases

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Set
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)
  {y z ξ σ ε κ : ℝ} {O F D X : Sys (Fun E)}

structure Full (y ξ σ : ℝ) (F : Sys (Fun E)) : Prop where
  pos : 0 < y
  degrees : Degrees S j (fun _ => (1 + ξ) * σ) F
  hull : (1 - ξ) * σ ^ 2 ≤ (surface S j).hull F (fun _ => y) (σ ^ 2)

theorem exists_exact (q : 0 < σ) {δ : ℝ} (d : 0 < δ) : ∃ s, Plain δ δ (fun _ => σ) s := by
  obtain ⟨L, l, k⟩ := exists_plain (div_pos d q)
  exact (k σ q δ d (fun _ => σ) fun _ => ⟨q.le, le_rfl⟩).imp fun _ P => P.1.mono (by rw [div_mul_cancel₀ _ q.ne']; exact div_le_self d.le l)

theorem eventually_full (p : 0 < y) (x : 0 < ξ) (q : 0 < σ) : ∀ᶠ δ in 𝓝[>] 0, ∀ s, Plain δ δ (fun _ => σ) s → Full S j y ξ σ (prod S j s) := by
  filter_upwards [(plainFlat S j).exact σ (ξ * σ ^ 2) (by positivity) y p, eventually_small (ξ * σ)] with δ h d s P
  exact ⟨p, P.degrees.mono fun _ => by linarith [d.2], by rw [sq]; linarith [h _ s (fun _ => ⟨q.le, le_rfl⟩) P]⟩

variable {S j}

theorem Full.le_hull {t} (f : Full S j y ξ σ F) (b : (surface S j).IsBaseAt t y z z O κ) (d : D.Over (surface S j).const (surface S j).field) (l : z ≤ ξ) :
    (1 - 2 * ξ) * (σ ^ 2 * κ) ≤ (O * F * D).hull (surface S j).const (σ ^ 2 * κ) := by
  have := b.pos
  refine le_trans ?_ (Sys.hull_le_mul (surface S j).rich (b.over.mul f.degrees.over).source d (by positivity))
  rw [← mul_assoc, ← le_div_iff₀ this]
  linarith [f.hull.trans (b.lower f.degrees.over (fun _ => ⟨f.pos, le_rfl⟩) (sq_nonneg σ)), mul_le_mul_of_nonneg_right l (sq_nonneg σ)]

theorem Full.near {t} (f : Full S j y ξ σ F) (b : (surface S j).IsBaseAt t y z z O κ) (d : Degrees S j (fun _ => 2 * (ξ * σ)) D) (m : F * D ∈ t)
    (l : z ≤ min ξ (ξ * σ)) (o : ξ ≤ 1) (q : 0 < σ) : Bases.Near (surface S j).const (O * F * D) (κ * σ ^ 2) (52 * ξ) := by
  intro Λ p
  rw [le_min_iff] at l
  have := b.pos; have x := b.isUpperBaseAt_of_isBaseAt.degree_pos.trans_le l.1
  have lo := f.le_hull b d.over l.1
  have u : 0 < σ ^ 2 * κ := by positivity
  have hi := b.isUpperBaseAt_of_isBaseAt.hull (μ := (1 + 24 * ξ) * σ ^ 2) (η := 26 * ξ) (Λ := Λ / κ) m (f.degrees.mul d)
    ((mul_self_le_mul_self (b := (1 + 4 * ξ) * σ) (by have := b.isUpperBaseAt_of_isBaseAt.degree_pos; positivity) (by linarith [l.2])).trans (by rw [← sq, mul_pow]; gcongr; nlinarith))
    (mul_assoc O .. ▸ le_trans (by linarith [mul_nonneg (sq_nonneg ξ) u.le]) (lo.trans (Sys.hull_mono u.le (by linarith [mul_pos x u])))) (by positivity)
  rw [add_mul, mul_assoc (26 * ξ + 2 * z), div_mul_cancel₀ _ this.ne', ← mul_assoc O] at hi
  have le := ((b.over.mul f.degrees.over).mul d.over).hull_le p
  have := mul_nonneg x.le p
  rw [mul_comm κ, abs_le]
  obtain c | c := le_total Λ (σ ^ 2 * κ)
  · have k := (mul_le_mul_of_nonneg_left lo (div_nonneg p u.le)).trans (Sys.mul_hull_le u.le (div_nonneg p u.le) ((div_le_one u).2 c))
    rw [mul_left_comm, div_mul_cancel₀ _ u.ne'] at k
    rw [min_eq_right c]; constructor <;> linarith
  · have := lo.trans (Sys.hull_mono u.le c); have := mul_le_mul_of_nonneg_left c x.le; have := mul_le_mul_of_nonneg_right l.1 p
    rw [min_eq_left c]; constructor <;> linarith

namespace Sizes.HasBases
variable {𝒮 : Sizes S j} (h : 𝒮.HasBases)
include h

theorem hull_le (e : 0 < ε) (o : ε ≤ 1) : ∃ ξ > 0, ξ ≤ 1 / 2 ∧ ∀ σ > 0, ∃ y₁ > 0, ∀ y, ∀ z ≤ min ξ (ξ * σ), ∀ F, Full S j y ξ σ F → Full S j y₁ ξ σ F → ∀ᶠ O in 𝒮.late y z z,
    ∀ D X a Λ, Degrees S j (fun _ => ξ * σ) D → X.Over (surface S j).const (surface S j).field → (∀ i, 0 < a i ∧ a i ≤ y₁) → 0 ≤ Λ →
      (surface S j).hull (D * X) a Λ ≤ (O.1 * F * X).hull (surface S j).const (Λ * O.2) / O.2 + ε * Λ := by
  classical
  obtain ⟨ξ, ⟨x, x₁⟩, -, x₂⟩ := ((eventually_small (ε / 2)).and (eventually_small ((ε / 2 / 9) ^ 6 / 156))).exists
  have x₃ : ξ ≤ 1 := by linarith
  refine ⟨ξ, x, by linarith, fun σ q => ?_⟩
  have p : 0 < min ξ (ξ * σ) := by positivity
  obtain ⟨y₁, y0, _⟩ := h _ p _ p
  refine ⟨y₁, y0, fun y z l F f f' => ?_⟩
  have q' := div_pos q x
  obtain ⟨δ, m, m', d, -⟩ := ((eventually_full S j f.pos x q').and ((eventually_full S j y0 x q').and (eventually_small 1))).exists
  obtain ⟨s, P⟩ := exists_exact q' d
  filter_upwards [𝒮.eventually_isBaseAt {F * 1, prod S j s * F}] with O b D X a Λ d ov small n
  obtain ⟨T, b'⟩ := (𝒮.eventually_isBaseAt (y := y₁) (z := min ξ (ξ * σ)) (ε := min ξ (ξ * σ)) {F * (D * O.1)}).exists
  have := b'.pos
  have k := Bases.below (T := O.1 * F) (V := T.1 * D) (η := 52 * ξ) (surface S j).rich (b.over.mul f.degrees.over) (b'.over.mul d.over) (over_prod S j s) (half_pos e)
    (by linarith) le_rfl (by positivity) (by linarith) b.pos b'.pos (pow_pos q 2) (pow_pos q' 2)
    (by simpa using f.near b (Degrees.one.mono fun _ => by simp; positivity) (by simp) l x₃ q)
    (mul_right_comm O.1 .. ▸ (m s P).near b (f.degrees.mono fun _ => by rw [mul_div_cancel₀ _ x.ne']; nlinarith) (by simp)
      (l.trans (by gcongr; exact le_div_self q.le x x₃)) x₃ q')
    (fun Λ n => by
      have := le_of_abs_le (f'.near b' ((d.mul b.isUpperBaseAt_of_isBaseAt.degrees).mono fun _ => by linarith [(le_min_iff.1 l).2]) (by simp) le_rfl x₃ q Λ n)
      rw [show T.1 * D * (O.1 * F) = T.1 * F * (D * O.1) by ac_rfl]; linarith [min_le_left (T.2 * σ ^ 2) Λ])
    (by rw [one_mul, mul_right_comm T.1, mul_comm T.2]; exact le_trans (by gcongr; linarith) ((m' s P).le_hull b' d.over (min_le_left ..))) X ov.top Λ n
  simp only [Bases.padHull, mul_assoc T.1] at k
  linarith [b'.lower (d.over.mul ov) small n, mul_le_mul_of_nonneg_right ((min_le_left ξ (ξ * σ)).trans x₁) n]

theorem hull_mul_le (p : 0 < z) (e : 0 < ε) (o : ε ≤ 1) : ∃ c > 0, ∀ D X a b Λ, Degrees S j (fun _ => c) D → X.Over (surface S j).const (surface S j).field →
    (∀ i, 0 < b i ∧ b i ≤ c) → (∀ i, z ≤ a i) → 0 ≤ Λ → (surface S j).hull (D * X) b Λ ≤ (surface S j).hull X a Λ + 3 * ε * Λ := by
  obtain ⟨γ, _, narrow⟩ := Varieties.hullAt_le_hull_mul (surface S j).family e
  obtain ⟨ξ, x, _, k⟩ := h.hull_le e o
  have q := half_pos p
  obtain ⟨y₁, y1, k⟩ := k _ q
  refine ⟨min y₁ (ξ * (z / 2)), by positivity, fun D X a b Λ d ov small large n => ?_⟩
  obtain ⟨w, ⟨w0, w₁⟩, ⟨-, w₂⟩, -, w₃⟩ := ((eventually_small (min ξ (ξ * (z / 2)))).and ((eventually_small ε).and (eventually_small (γ * (z / 2))))).exists
  obtain ⟨y, y0, _⟩ := h w w0 w w0
  obtain ⟨δ, t, full⟩ := exists_seq_forall_of_frequently (((eventually_full S j y0 x q).and (eventually_full S j y1 x q)).and (eventually_small 1)).frequently
  replace t : Tendsto δ (hyperfilter ℕ) (𝓝 0) := t.mono_left Nat.hyperfilter_le_atTop |>.mono_right nhdsWithin_le_nhds
  choose s P using fun n => exists_exact q (full n).2.1
  choose u eq Q using fun n => (P n).split
  have B := Varieties.box_of_factors (X := fun n => prod S j (s n)) (fun i => Cuts.even_exact (S := S) (j := j) (a := Pi.single i (z / 2)) t (by simpa using t.const_mul 2)
    (fun _ => tendsto_const_nhds) fun n => Q n i) (.of_forall fun n => by simp [eq n])
  have pos (i) : 0 < a i - z / 2 := by linarith [large i]
  obtain ⟨T, B'⟩ := Varieties.exists_box (surface S j).family fun i => (pos i).le
  have over' := B.even.over.mul (Bases.over_family ov)
  have narrow := narrow (b := fun _ => w) over' B' (fun i => ⟨w0, w₃.trans (by gcongr γ * ?_; linarith [large i])⟩) n
  have e := (Variety.modest ov).hullAt_eq (a := a) (by convert B'.mul B; ext; simp) (fun i => p.trans_le (large i)) n
  rw [mul_comm _ T, ← mul_assoc, ← e, Bases.hullAt_family] at narrow
  refine le_trans (ge_of_tendsto' ((Cuts.tendsto_hull over' (fun _ => w0) (fun _ => n) tendsto_const_nhds).add_const (2 * ε * Λ)) fun m => ?_) (by linarith)
  obtain ⟨O, k, base⟩ := ((k y w w₁ _ ((full m).1.1 _ (P m)) ((full m).1.2 _ (P m))).and (𝒮.eventually_isBaseAt {prod S j (s m) * X})).exists
  rw [Pi.mul_apply]; simp only [mul_assoc O.1] at k
  linarith [k D X b Λ (d.mono (by simp)) ov (fun i => ⟨(small i).1, (le_min_iff.1 (small i).2).1⟩) n, mul_le_mul_of_nonneg_right w₂ n,
    base.upper (a := fun _ => w) (Finset.mem_singleton_self _) ((over_prod ..).mul ov) (fun _ => le_rfl) n]

theorem fine : ∀ z > 0, ∃ y > 0, ∀ᶠ z' in 𝓝[>] 0, ∀ y' > 0, ∃ D, Degrees S j (fun _ => z) D ∧ Tendsto (fun p => (p.1 * D, p.2)) (𝒮.late y' z' z') (𝒮.late y z z) := by
  classical
  intro z p
  obtain ⟨ε, ⟨e, o⟩, -, e₁⟩ := ((eventually_small 1).and (eventually_small (z / 4))).exists
  obtain ⟨⟨c, c0, upper⟩, ξ, x, x₁, lower⟩ := And.intro (h.hull_mul_le p e o) (h.hull_le e o)
  obtain ⟨ζ, ζ0, _, flat⟩ := (plainFlat S j).seeded.exists x x₁
  obtain ⟨r, l, l'⟩ := exists_ge_ge ζ⁻¹ (ζ ^ 2 / 16)⁻¹
  obtain ⟨r₁, r₂, r₃⟩ := skew_small (ξ := ζ / 2) l' (by linarith) (by linarith)
  obtain ⟨C, C1, size⟩ := 𝒮.exists_hasSize_prod {1}
  obtain ⟨σ, ⟨q, σ₁⟩, ⟨-, σ₂⟩, -, σ₃⟩ := ((eventually_small (c / 2)).and ((eventually_small (z / 4)).and (eventually_small (z / 4 / (C * (1 + Real.log r)))))).exists
  rw [le_div_iff₀ (by positivity)] at σ₃
  obtain ⟨y, y0, lower⟩ := lower σ q
  refine ⟨y, y0, ?_⟩
  filter_upwards [eventually_small (min ξ (ξ * σ)), eventually_small σ] with w ⟨w0, w₁⟩ ⟨_, w₂⟩ y' y0'
  obtain ⟨d, d0, n, rfl, f, f'⟩ := exists_scale ((flat σ σ q r l y' y0').and (flat σ σ q r l y y0)) q
  have P := plain_square (n := n) (ζ := ζ * (n * d)) ⟨d0, le_rfl⟩ r₁ r₃ (by linarith)
  have deg : Degrees S j (fun _ => 2 * (n * d)) _ := P.degrees.mono fun _ => by nlinarith
  refine ⟨_, deg.mono fun _ => by linarith, tendsto_iInf.2 fun t => tendsto_principal.2 ?_⟩
  have seed : HasSeed r (n * d) (blocks d r n n) := ⟨d, d0, n, le_rfl, le_rfl⟩
  filter_upwards [lower y' w w₁ _ ⟨y0', P.degrees.mono fun _ => by nlinarith, sq (n * d) ▸ f _ _ (fun _ => ⟨le_rfl, le_rfl⟩) P seed⟩
    ⟨y0, P.degrees.mono fun _ => by nlinarith, sq (n * d) ▸ f' _ _ (fun _ => ⟨le_rfl, le_rfl⟩) P seed⟩,
    𝒮.eventually_isBaseAt (t.image (prod S j (blocks d r n n) * ·)), 𝒮.eventually_hasSize] with O lower b s
  have := b.pos
  refine ⟨⟨b.over.mul deg.over, this, b.one_le.trans (by gcongr; linarith), ((b.isUpperBaseAt_of_isBaseAt.degrees.mul deg).mono fun _ => by linarith).tilt, fun {X a Λ} ov k n => ?_,
    fun {X a Λ} m ov k n => ?_⟩, fun i => ((s i).mul (size i _ (by simpa using P.main))).mono ?_⟩
  · exact (one_mul X ▸ lower 1 X a Λ (Degrees.one.mono fun _ => (mul_pos x q).le) ov k n).trans (by gcongr; linarith)
  · rw [mul_assoc]
    linarith [b.upper (a := fun _ => w) (Finset.mem_image_of_mem _ m) (deg.over.mul ov) (fun _ => le_rfl) n, mul_le_mul_of_nonneg_right (show w + 3 * ε ≤ z by linarith) n,
      upper _ X a (fun _ => w) Λ (deg.mono fun _ => by linarith) ov (fun _ => ⟨w0, by linarith⟩) k n]
  · rw [Multiset.map_congr rfl (g := fun m => m.scale i * (1 + Real.log r)) fun m x => by rw [Member.sizeIn, skew_blocks d0 r₁ m x], Multiset.sum_map_mul_right]
    grw [(P.sum_le i).trans (show _ ≤ 2 * (n * d) by nlinarith)]; linarith

end RankTwoForms.Heights.Sizes.HasBases
