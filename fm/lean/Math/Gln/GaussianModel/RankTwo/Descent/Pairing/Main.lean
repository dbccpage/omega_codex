import Gln.GaussianModel.RankTwo.Descent.Pairing.VolumeLimit
import Gln.GaussianModel.RankTwo.Descent.Pairing.Volume
import Gln.GaussianModel.RankTwo.Descent.Pairing.Newton.Main
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.EvenPowers
import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.ShallowField
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.Basic
import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.ConstantSides
import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.TailEmbeddings

namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Points Near Surf
open scoped RealInnerProductSpace
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Quadrics S f}
  {Y : Presented K S} {M : Y.Fibre f} {X : ℕ → Sys (Fun K)} {U : Set Lattices.Lat} {s : ℝ × ℝ} {c : Fin 2 → ℝ} {ν : (S.surf.map f).SystemClass₂} {b d m z ε θ Λ : ℝ}

namespace Pairing

theorem fine_of {P : ℝ → ℝ × ℝ → Prop} (h : ∀ᶠ a in atTop, ∀ᶠ p in late, P a p) : ∀ᶠ q in fine, 0 ≤ q.2.1 ∧ P q.2.1 q.2.2 :=
  eventually_curry_iff.2 (.of_forall fun _ => eventually_curry_iff.2 (((eventually_ge_atTop 0).and h).mono fun _ h => h.2.mono fun _ => .intro h.1))

variable (s0 : 0 < s.1 ∧ 0 < s.2) (u : MeasurableSet U)
include s0 u

variable (Q) in
theorem tails (e : 0 < ε) : ∃ Λ ≥ 0, ∀ᶠ q in fine, ∀ A, Q.Typed s A U q.2.1 q.2.2 q.1 → ∀ A', Q.Typed s A' Uᶜ q.2.1 q.2.2 q.1 →
    ∀ i, ((S.surf.map f).cls A).1 i - ε ≤ ((S.surf.map f).V.height i).tilt A Λ := by
  obtain ⟨δ, δ0, Λ, l, h⟩ := Q.exists_tilt s0 u e
  exact ⟨Λ, l.le, ((fine_of h).and (eventually_le δ0)).mono fun q ⟨⟨a0, h⟩, l⟩ A a A' a' => h A A' (a.mono s0 a0 l) (a'.mono s0 a0 l)⟩

variable (c0 : ∀ i, 0 < c i) (sum : 2 * c 0 + 3 * s.1 = z ∧ 2 * c 1 + 3 * s.2 = z)
include c0 sum

variable (Q) in
theorem embeds (e : 0 < ε) : letI T := S.surf.map f
    ∃ τ > 0, ∀ᶠ q in fine, ∀ ⦃A A' F W⦄, Q.Typed s A U q.2.1 q.2.2 q.1 → Q.Typed s A' Uᶜ q.2.1 q.2.2 q.1 → Q.Framed F c q.2.1 q.2.2 τ →
      T.Fixed W → (∀ i, (T.cls W).1 i ≤ τ) → ∀ᶠ p in T.V.pads (z + ε), Sys.Embeds T.V.const ε (A * F * W * (A' * F)) p.1 := by
  obtain ⟨δ, δ0, h⟩ := Q.exists_embeds s0 u c0 sum e
  exact ⟨δ, δ0, ((fine_of h).and (eventually_le δ0)).mono fun q ⟨⟨a0, h⟩, l⟩ A A' F W a a' => h A A' F W (a.mono s0 a0 l) (a'.mono s0 a0 l)⟩

variable (S f X s c ν m z ε Λ) in
structure Stage where
  (A A' F W : Sys (Fun K))
  V : Sys Ω
  d : ℝ
  fixed : (S.surf.map f).Fixed A ∧ (S.surf.map f).Fixed A' ∧ (S.surf.map f).Fixed W
  near : dist ((S.surf.map f).cls A) ν ≤ ε ∧ dist ((S.surf.map f).cls A') (nearSum s - ν) ≤ ε ∧ dist d z ≤ ε
  box : ∃ B, Height.IsBox (S.surf.map f).V.height B c ε ε ∧ ∏ i, B i = F
  small (i) : ((S.surf.map f).cls W).1 i ≤ ε
  pad : IsBox S d ε V
  embeds : Sys.Embeds (S.surf.map f).V.const ε (A * F * W * (A' * F)) ((S.toMap f).sys V)
  hull (a : ℚ) : 0 < a → a ≤ 1 → (family S f).hullAt (X * fun _ => (S.toMap f).sys V) (fun _ => a) Λ + m <
    (family S f).hullAt (X * fun _ => A * F * W) (fun _ => a) Λ + ((d + a + 1) ^ 2 + ε)

variable (x : M.IsModel 1 X) (newton : M.Newton Q s c U m) (near : Q.IsNear s U ν) (z1 : 1 ≤ z)
include x newton near z1

theorem exists_stage (l : 0 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ q in fine, ∃ D : Stage S f X s c ν m z ε Λ, Q.Typed s D.A U q.2.1 q.2.2 q.1 ∧ Q.Typed s D.A' Uᶜ q.2.1 q.2.2 q.1 := by
  obtain ⟨Λ', l', newton⟩ := newton
  obtain ⟨ε₁, p₁, tiny⟩ := exists_pos_mul_lt e (1 + Λ + ((z + ε) ^ 2 + Λ + Λ'))
  obtain ⟨η, η0, tr⟩ := x.transport p₁
  obtain ⟨δ, δ0, newton⟩ := newton ε₁ p₁
  obtain ⟨τ, τ0, emb⟩ := embeds Q s0 u c0 sum (lt_min (half_pos δ0) e)
  obtain ⟨t, total, newton⟩ := newton _ (lt_min τ0 e)
  filter_upwards [near.fine, fine_of newton, emb, fine_of (Q.exists_framed c0 (lt_min δ0 (lt_min τ0 e))), eventually_le δ0, eventually_le (half_pos e),
    Q.fine_add s0 u (half_pos e)] with q ⟨A, A', a, a', close⟩ ⟨a0, newton⟩ emb ⟨_, F, fr⟩ q₁ q₂ add
  have fr' {δ'} (h : min δ (min τ ε) ≤ δ') : Q.Framed F c q.2.1 q.2.2 δ' := ⟨fr.box.imp fun _ b => ⟨b.1.mono h h, b.2⟩,
    fr.lattice.imp fun _ k => ⟨k.1, fun U u => (k.2 U u).mono a0 h (by have := c0 0; gcongr) (by have := c0 1; gcongr)⟩⟩
  have w := fixed_prod S f t
  have small (i) := (degrees_prod_le S f t i).trans ((Member.degree_le_total t i).trans total)
  have oF : F.Over (S.surf.map f).V.const (S.surf.map f).V.field := let ⟨_, b, e⟩ := fr.box; e ▸ Sys.Over.prod fun i _ => b.over i
  have o := (a.fixed.isOver.mul oF).mul w.isOver
  have d0 : 0 < z + min (δ / 2) ε := by positivity
  have := S.variety.pads_neBot d0
  obtain ⟨⟨V, κ⟩, ⟨em, pad⟩, ⟨v, -⟩, thin⟩ := (((((S.toMap f).tendsto_pads d0).eventually (emb a a' (fr' (by simp)) w fun i => (small i).trans (min_le_left ..))).and
    (S.variety.pads_isPad ∅ _ (lt_min η0 e))).and ((S.variety.pads_over _).and ((S.variety.tendsto_rank_pads d0).eventually_le_const (half_pos o.pos)))).exists
  have box {η'} (h : min η ε ≤ η') : IsBox S (z + min (δ / 2) ε) η' V := pad.box.imp fun _ b => ⟨b.1.mono h h, b.2⟩
  refine ⟨⟨A, A', F, _, V, _, ⟨a.fixed, a'.fixed, w⟩, ⟨by linarith, ?_, by simp [abs_of_pos (lt_min (half_pos δ0) e)]⟩, (fr' (by simp)).box,
    fun i => (small i).trans (min_le_right ..), box (min_le_right ..), em.mono (min_le_right ..), fun r r0 r1 => ?_⟩, a, a'⟩
  · rw [← dist_sub_left (nearSum s), sub_sub_cancel]
    linarith [dist_triangle_left (nearSum s - (S.surf.map f).cls A') ν ((S.surf.map f).cls A), add a a']
  obtain ⟨T, N, B, Z, ct, dis, oN, oB, oZ, rfl, le, cov, sp⟩ := newton A F V (a.mono s0 a0 q₁) (fr' (min_le_left ..)) v (by linarith) <| by
    rw [← toMap_eq_sysOver S f V]
    exact ((Sys.incl_mul (S.surf.map f).rich (S.surf.map f).V.swaps _ (a'.fixed.isOver.mul oF)).embeds.trans em le_rfl).mono (by linarith [min_le_left (δ / 2) ε])
  rw [Image.fn_eq] at le cov
  have := tr (θ := 1) (ε' := ε₁ * Λ) (Λ := Λ) (L := Λ) (by linarith [lt_min (half_pos δ0) e]) (box (min_le_left ..)) ct dis oN oB oZ le sp o (fun W w κ p => by
    have h := Sys.hull_nonneg (X := W * sys (Fun.const K Z) (Image.up f B)) (k := (S.surf.map f).V.const) (mul_nonneg l p.le)
    have := w.pos; have := exc_nonneg N B
    rw [← Sys.rank_mul_hull (Sys.source_mem_mul w.source (Sys.source_mem_sys.2 ((S.surf.map f).const_eq ▸ ⟨Z, trivial, rfl⟩))) (by positivity), Sys.rank_mul,
      Sys.rank_sys, one_mul, mul_assoc ε₁]
    gcongr _ * ?_ * ?_
    exacts [(excess_mono₃ le le_rfl).trans_eq (Emb.excess_hom_eq ..), (cov.mul_left w).hull_le (by positivity)]) zero_le_one l l r0 r1
  have sq : (z + min (δ / 2) ε) ^ 2 ≤ (z + ε) ^ 2 := by gcongr; exact min_le_right ..
  linear_combination this + tiny + ε₁ * sq

theorem le_dot (deg : ν.1 0 + ν.1 1 + 2 ≤ d) (low : ∀ i, b ≤ c i) (b1 : 1 ≤ b) (big : (c 0 + d) * (c 1 + d) ≤ b * (c 0 + c 1 - 1)) (spread : M.HasSpread θ) :
    letI ξ := (S.surf.map f).proj ((family S f).cls X) + (ν + (c, 0))
    m - (5 + 10 * z + 10 * (4 + z) ^ 2) * θ ^ 2 ≤ dot ξ ξ / 2 := by
  have pos (j : ℕ) : (0 : ℝ) < 1 / (j + 1) := by positivity
  choose L L0 t using fun j => tails Q s0 u (pos j)
  choose L' L0' t' using fun j => tails Q s0 u.compl (pos j)
  choose q h using fun j => ((exists_stage s0 u c0 sum x newton near z1 (sq_nonneg (4 + z)) (pos j)).and
    ((Set.finite_Iic j).eventually_all.2 fun i _ => (t i).and (t' i))).exists
  choose D a a' using fun j => (h j).1
  have oF (j) : (D j).F.Over (S.surf.map f).V.const (S.surf.map f).V.field := let ⟨_, b, e⟩ := (D j).box; e ▸ Sys.Over.prod fun i _ => b.over i
  choose B pad eB using fun j => (D j).pad
  have oV (j) := (S.toMap f).over_sys (eB j ▸ Sys.Over.prod fun i _ => (pad j).over i : (D j).V.Over _ _)
  have oP (j) := ((D j).fixed.1.isOver.mul (oF j)).mul (D j).fixed.2.2.isOver
  have lim {P : ℕ → Sys (Fun K)} (o : ∀ j, (P j).Over (S.surf.map f).V.const (S.surf.map f).V.field) {r : ℚ} (p : 0 < r) :=
    tendsto_family_hull (a := r) (x.rational.over.mul (.of_forall o)) (by positivity) (sq_nonneg (4 + z))
  obtain ⟨k, top, slow⟩ := (slow_tendsto.and (eventually_countable_forall.2 fun r : Set.Ioc (0 : ℚ) 1 => slow_of_eventually (l := (hyperfilter ℕ : Filter ℕ)) <| .of_forall fun j =>
    ((lim (fun _ => oV j) r.2.1).add_const _).eventually_lt ((lim (fun _ => oP j) r.2.1).add_const _) ((D j).hull r r.2.1 r.2.2))).exists
  have zero : Tendsto (fun n => 1 / (k n + 1 : ℝ)) (hyperfilter ℕ) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp top
  have conv {α : Type} [PseudoMetricSpace α] {g : ℕ → α} {y} (h : ∀ j, dist (g j) y ≤ 1 / (j + 1)) : Tendsto (fun n => g (k n)) (hyperfilter ℕ) (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => h _) zero)
  have app {A : ℕ → Sys (Fun K)} {ν} {L : ℕ → ℝ} (a : ∀ j, (S.surf.map f).Fixed (A j)) (c : ∀ j, dist ((S.surf.map f).cls (A j)) ν ≤ 1 / (j + 1)) (l : ∀ j, 0 ≤ L j)
      (t : ∀ j, ∀ n ≤ j, ∀ i, ((S.surf.map f).cls (A j)).1 i - 1 / (n + 1 : ℝ) ≤ ((S.surf.map f).V.height i).tilt (A j) (L n)) :
      (S.surf.map f).Approaches (fun n => A (k n)) ν := ⟨fun _ => a _, conv c, fun ε e => let ⟨n, lt⟩ := exists_nat_one_div_lt e
    ⟨_, l n, (top.eventually_ge_atTop n).mono fun _ h i => by linarith [t _ n h i]⟩⟩
  have oW : (family S f).Over fun n => (D (k n)).W := .of_forall fun _ => (D _).fixed.2.2.isOver
  obtain ⟨w, w0⟩ := oW.rational (a := 0) fun i Λ => le_of_forall_pos_le_add fun ε e => oW.tilt_le Λ.cast_nonneg <| (zero.eventually_le_const e).mono fun n l =>
    ((D _).fixed.2.2.tilt_le_fst i ((family S f).mul_unit_nonneg_for_price Λ.cast_nonneg n)).trans ((((D _).small i).trans l).trans_eq ((mul_one _).trans (zero_add ε)).symm)
  have deg' := conv fun j => (D j).near.2.2
  have box : S.variety.family.Box (fun n => (D (k n)).V) fun _ => z := Varieties.box_of_factors (V := fun i n => B (k n) i)
    (Varieties.even_of_isBox (d := fun n _ => (D (k n)).d) (fun _ => deg') fun ε e => (zero.eventually_le_const e).mono fun n l => by
      show Height.IsBox S.height _ (fun _ => _ * 1) (ε * 1) ε; simpa only [mul_one] using (pad _).mono l l) (.of_forall fun _ => eB _)
  refine le_dot_of_hull (x.extremal spread) (app (fun j => (D j).fixed.1) (fun j => (D j).near.1) L0 fun j n l => ((h j).2 n l).1 _ (a j) _ (a' j))
    (app (fun j => (D j).fixed.2.1) (fun j => (D j).near.2.1) L0' fun j n l => ((h j).2 n l).2 _ (a' j) (D j).A (by simpa using a j)) (F := fun n => (D (k n)).F)
    (fun ε e => (zero.eventually_le_const e).mono fun n l => (D (k n)).box.imp fun B b => ⟨by
      show Height.IsBox (S.surf.map f).V.height B (fun i => c i * 1) (ε * 1) ε; simpa only [mul_one] using b.1.mono l l, b.2⟩)
    w (Varieties.cls_eq_zero fun i => (w0 i).antisymm (Varieties.deg_nonneg ..)) ((S.toMap f).family.box box)
    (fun i => by fin_cases i <;> simp [nearSum] <;> linarith [sum.1, sum.2]) (fun ε e => (zero.eventually_le_const e).mono fun n l => (D _).embeds.mono l) ?_
    deg low b1 big (by linarith)
  refine le_of_eq_of_le (by rw [add_zero]; rfl) (le_hull_of_rat (x.rational.over.mul (.of_forall fun n => oP (k n))) (sq_nonneg _)
    (fun r => (family S f).hull (X * fun n => (S.toMap f).sys (D (k n)).V) ((4 + z) ^ 2) + m - (z + r + 1) ^ 2) (by fun_prop) fun r r0 r1 => ?_)
  linear_combination le_of_tendsto_of_tendsto ((lim (fun n => oV (k n)) r0).add_const m) ((lim (fun n => oP (k n)) r0).add
    ((((deg'.add_const (r : ℝ)).add_const 1).pow 2).add zero)) ((slow ⟨r, r0, r1⟩).mono fun _ h => h.le) +
    Varieties.hull_le_hullAt (a := fun _ => r) (x.rational.over.mul (.of_forall fun n => oV (k n))) (fun _ => by positivity) (sq_nonneg (4 + z))

end Pairing

theorem exists_pairing (s0 : 0 < s.1 ∧ 0 < s.2) : ∃ z ≥ 2 * (s.1 + s.2), ∃ C, ∀ {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω}
    {f : SitedFieldEmbedding S.const.lin K} {Q : Quadrics S f} {Y : Presented K S} {M : Y.Fibre f} {X θ U ν} {g : Lattices.Lat → ℝ}, M.IsModel 1 X → M.HasSpread θ →
    M.HasDegrees Q (fun Λ => 1 - g Λ) (fun Λ => 1 + g Λ) (θ ^ 2) → Measurable g → Bdd g → ∫ Λ, g Λ = 0 → MeasurableSet U → Q.IsNear s U ν →
    -(s.1 + s.2) * (∫ Λ in U, g Λ) - (C * θ ^ 2 + ∫ Λ, g Λ ^ 2) ≤
      dot (ν - (2⁻¹ : ℝ) • nearSum s + (fun _ => z, 0)) ((S.surf.map f).proj ((family S f).cls X) - (1, 0)) := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * (s.1 + s.2) + 2 = d := ⟨_, rfl⟩
  have ⟨s₁, s₂⟩ := s0
  let c : Fin 2 → ℝ := ![8 * d - 3 / 2 * s.1, 8 * d - 3 / 2 * s.2]
  have low (i) : 7 * d ≤ c i := by fin_cases i <;> simp [c] <;> linarith
  have c0 (i) : 0 < c i := by linarith [low i]
  refine ⟨8 * d, by linarith, 2 * (1 + c 0 + 2 * s.1) * (1 + c 1 + 2 * s.2) + (5 + 10 * (16 * d) + 10 * (4 + 16 * d) ^ 2), ?_⟩
  intro Ω K _ _ _ _ S f Q Y M X θ U ν g x spread degrees mg bg mean u near
  have u0 : 0 ≤ volume.real U := by positivity
  have u1 : volume.real U ≤ 1 := measureReal_le_one
  have h := Pairing.le_dot (z := 16 * d) (d := d) s0 u c0 (by constructor <;> simp [c] <;> ring) x
    (degrees.newton (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (sq_nonneg θ) u s₁.le s₂.le fun i => (c0 i).le) near (by linarith)
    (by simp [near.fst s0 u, nearDegrees]; nlinarith) low (by linarith) (by simp only [c, ← hd]; simp; nlinarith [mul_pos s₁ s₂]) spread
  have area : area s c (fun Λ => 1 - g Λ) (fun Λ => 1 + g Λ) U = (1 + c 0 + 2 * s.1) * (1 + c 1 + s.2) +
      (s.2 * (1 + c 0) - s.1 * (1 + c 1)) * volume.real U - (s.1 + s.2) * (∫ Λ in U, g Λ) - ∫ Λ, g Λ ^ 2 := by
    have l₂ : MemLp g 2 := .of_bound mg.aestronglyMeasurable _ (.of_forall bg.choose_spec)
    have i₁ := l₂.integrable one_le_two
    have i₂ := l₂.integrable_sq
    have i₃ := ((integrable_const (s.2 * (1 + c 0) - s.1 * (1 + c 1))).sub' (i₁.const_mul (s.1 + s.2))).indicator u
    trans ∫ Λ, ((1 + c 0 + 2 * s.1) * (1 + c 1 + s.2) + (c 0 + 2 * s.1 - c 1 - s.2) * g Λ - g Λ ^ 2) +
      U.indicator (fun Λ => s.2 * (1 + c 0) - s.1 * (1 + c 1) - (s.1 + s.2) * g Λ) Λ
    · exact integral_congr_ae (.of_forall fun Λ => by by_cases m : Λ ∈ U <;> simp [m] <;> ring)
    rw [integral_add (by fun_prop) i₃, integral_sub (by fun_prop) i₂, integral_add (by fun_prop) (by fun_prop), integral_indicator u,
      integral_sub (by fun_prop) (i₁.const_mul _).restrict]
    simp [integral_const_mul, mean]; ring
  have norm := near.inner s0 u near u
  rw [real_inner_self_eq_norm_sq, Set.inter_self] at norm
  have deg := (x.extremal spread).deg
  have p (i) : 0 ≤ (family S f).degree i ((family S f).cls X) := by simpa using Varieties.degree_mono i (Varieties.Nef.cls (𝓕 := family S f) X).nonneg
  rw [Varieties.dot_rulings] at deg
  simp only [← proj_fst] at deg p
  generalize (S.surf.map f).proj _ = ξ at h deg p
  rw [area, dot_self] at h
  simp [dot, nearSum, near.fst s0 u, nearDegrees, c, norm_add_sq_real, norm, real_inner_comm ξ.2] at h ⊢
  linarith [sq_nonneg ‖ξ.2‖, show ξ.1 0 * ξ.1 1 ≤ 1 by clear * - deg p; nlinarith [p 0, p 1, sq_nonneg (ξ.1 0 - 1)]]

end RankTwoForms.Descent
