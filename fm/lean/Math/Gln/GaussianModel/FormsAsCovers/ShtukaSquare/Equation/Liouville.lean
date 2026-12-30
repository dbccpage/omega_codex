import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Cells
namespace FormsAsCovers.Blur.Equation
open Curves Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open FunField
open scoped Pointwise

section
open Grand.Ball CompactlySupportedFunctions
variable {X : Type} [Ball.Space X] {f : ℝ} {g : C(X, ℝ)}

theorem bumpMean_eq (φ : CompactlySupportedFunctions (Space.n X)) (a) : bumpMean f φ a g = ∫ u, φ u * conv (rad X f) g (tor (a + u)) := avg_tr_apply ..

@[fun_prop] theorem continuous_bumpMean (φ : CompactlySupportedFunctions (Space.n X)) : Continuous fun a => bumpMean f φ a g := by
  have e (a) : bumpMean f φ a g = conv (avg φ) (conv (rad X f) g) (tor a) := by simp [bumpMean, avg_tr]
  simp only [e]; fun_prop

theorem abs_bumpMean_le {φ : CompactlySupportedFunctions (Space.n X)} (p : φ.Nonneg) (a) : |bumpMean f φ a g| ≤ (∫ u, φ u) * ‖g‖ := by
  simpa [bumpMean_eq 0] using bumpMean_near (ψ := 0) p f a g

theorem bumpMean_swap (φ ψ : CompactlySupportedFunctions (Space.n X)) (a) : ∫ u, ψ u * bumpMean f φ (a + u) g = ∫ u, φ u * bumpMean f ψ (a + u) g := by
  have e (φ : CompactlySupportedFunctions _) (a) : bumpMean f φ a g = conv (avg φ) (conv (rad X f) g) (tor a) := by simp [bumpMean, avg_tr]
  simp only [e, ← avg_tr_apply]
  simp [avg_tr, conv_comm (avg φ) (avg ψ)]

theorem bumpMean_level {φ ψ : CompactlySupportedFunctions (Space.n X)} {Q : Set (Ball.V X)} {δ r : ℝ} (p : φ.Nonneg) (l : ‖g‖ ≤ r)
    (near : ∀ f r, Continuous f → (∀ u, |f u| ≤ r) → |(∫ u in Q, f u) - ∫ u, ψ u * f u| ≤ 2 * δ * r)
    (calm : ∀ a, |bumpMean f ψ a g - bumpMean f ψ 0 g| ≤ δ * r) (a) :
    |(∫ u in Q, bumpMean f φ (a + u) g) - (∫ u, φ u) * bumpMean f ψ 0 g| ≤ (∫ u, φ u) * (3 * δ * r) := by
  have one := near (fun u => bumpMean f φ (a + u) g) ((∫ u, φ u) * r) ((continuous_bumpMean φ).comp (continuous_const_add a)) fun u =>
    (abs_bumpMean_le p _).trans (mul_le_mul_of_nonneg_left l (integral_nonneg p))
  have two := norm_integral_le_of_norm_le (f := fun u => φ u * bumpMean f ψ (a + u) g - φ u * bumpMean f ψ 0 g) (φ.integrable (μ := volume).mul_const (δ * r)) <|
    .of_forall fun u => by rw [← mul_sub]; exact norm_mul_le_of_le (abs_of_nonneg (p u)).le (calm _)
  rw [integral_sub (φ.integrable_mul (f := fun u => bumpMean f ψ (a + u) g) ((continuous_bumpMean ψ).comp (continuous_const_add a))) (φ.integrable.mul_const _),
    integral_mul_const, integral_mul_const, Real.norm_eq_abs, bumpMean_swap] at two
  exact (abs_sub_le ..).trans ((add_le_add one two).trans_eq (by ring))

end

variable {E L E' : Type} [VField E] [VField L] [VField E'] {n : ℕ} [NeZero n] {α α' : Profile (FarGroup n)} {B K U Q : Set (V n)}

theorem exists_exponent {F : FunField (lin L) (FarGroup n)} [F.Line] [HasPure L] [F.Closed] {η δ τ k C f M W : ℝ} [P : Fact (0 < η)] {A : F.K.Sub Unit} {y : F.VPoint E'}
    {S : Shape α δ C} (h : Steady η k M W B A y S) (d : Disc F.Space K f τ) (e : y.space = d.e) (sub : (B + S.Q) - (B + S.Q) ⊆ K) (p : 0 < α.mass) (q : 0 < δ) (pC : 0 < C)
    (pM : 0 ≤ M) (pW : 0 ≤ W) (Λ : 𝒪 L) : ∃ g ∈ F.laplacian.D, ‖g‖ ≤ η ∧ ‖F.laplacian.Δ g‖ ≤ 2 * (k * W) ∧ TranslateVolumeLe B (k * M + C * (2 * k * W * τ * C / (δ * η)))
      {a | (6 * k + 2) * δ * (1 - rk A) < |length η ((plus (F.point 0) a).pt A) (Λ : L) - (η - bumpMean (X := F.Space) f S.φ a g / ∫ u, S.φ u) * (1 - rk A) / η|} := by
  have pη := P.out
  have pτ := d.pos
  have pk := h.nonneg
  obtain rfl | top := eq_or_ne A ⊤
  · exact ⟨0, zero_mem _, by simp [pη.le], by simp; positivity, TranslateVolumeLe.empty.sub fun a => by
      simpa using le_antisymm ((length_le (η := η) (X := ⊤) (a := (Λ : L))).trans (by simp [exc])) length_nonneg⟩
  have pκ := Sections.unit_pos top
  let sys : F.System := ⟨⊤, A, h.isBundleBase, by simpa using top.lt_top⟩
  have unit : sys.unit = 1 - rk A := by simp [System.unit, sys]
  obtain ⟨mem, deg⟩ := exponent_mem (S := sys) (a := Λ) le_top pη.le
  replace deg := deg.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ sys.unit_pos).2 (unit ▸ h.ht)) zero_le_two)
  have norm : ‖sys.exponent Λ η‖ ≤ η := (ContinuousMap.norm_le _ pη.le).2 fun x => (abs_of_nonneg (sys.exponent_nonneg x le_top pη.le)).trans_le (sys.exponent_le x)
  let s (a) := length η ((plus y a).pt A) (y.hom Λ)
  have value (a : V n) : sys.exponent Λ η (Ball.tor (X := F.Space) a + d.e) = η - η / (1 - rk A) * s a := by
    rw [← e, ← plus_space, sys.exponent_apply, unit]; simp only [s, length, VPoint.lenQuot_space, plus_hom, sys]; field
  generalize sys.exponent Λ η = g at mem deg norm value
  have int : 0 ≤ v (y.hom Λ) := by simp
  have big : α.mass / C ≤ ∫ u, S.φ u := (div_le_iff₀' pC).2 S.bump
  have pI := (div_pos p pC).trans_le big
  let m (a : V n) := (η - bumpMean (X := F.Space) f S.φ a g / ∫ u, S.φ u) * (1 - rk A) / η
  have em (a : V n) : bumpMean (X := F.Space) f S.φ a g = (∫ u, S.φ u) * (η - η / (1 - rk A) * m a) := by simp only [m]; field
  refine ⟨g, mem, norm, deg, ?_⟩
  change TranslateVolumeLe _ _ {a | _ < |_ - m a|}
  clear_value m
  refine (h.few.union (S.translateVolumeLe_of_separated (Z := {a | (3 * k + 2) * δ * (1 - rk A) < |s a - m a|}) p (by positivity) fun z t sub' bad sep => ?_) (by positivity) (by positivity)).sub
    fun a l => or_iff_not_imp_left.2 fun i => ?_
  swap
  · have c : |length η (linEmb y.hom.toOpHom ((plus (F.point 0) a).pt A)) _ - s a| ≤ _ := (not_not.1 i).abs_le int
    rw [length_map] at c
    rw [mem_ofPred] at l ⊢; linarith [abs_sub_le (length η ((plus (F.point 0) a).pt A) (Λ : L)) (s a) (m a)]
  have sum := (Finset.card_nsmul_le_sum t _ (δ * η * ∫ u, S.φ u) fun a i => ?_).trans
    ((d.sum_le (φ := S.φ) S.range S.mem sub sub' sep z (F.laplacian.Δ g)).trans (mul_le_mul_of_nonneg_right deg pτ.le))
  · rw [nsmul_eq_mul] at sum
    rw [le_div_iff₀ (by positivity)]; linear_combination C * sum + t.card * δ * η * S.bump
  replace bad := mem_ofPred.1 (bad a i)
  change _ ≤ |F.laplacian.Δ g (d.pot S.φ (z + a))|
  generalize z + a = a at bad
  have jensen : F.laplacian.Δ g (d.pot S.φ a) = (∫ u : V n, S.φ u * g (Ball.tor (X := F.Space) (a + u) + d.e)) - bumpMean (X := F.Space) f S.φ a g := d.jensen mem S.φ a
  have two := norm_integral_le_of_norm_le (f := fun u : V n => S.φ u * g (Ball.tor (X := F.Space) (a + u) + d.e) - S.φ u * (η - η / (1 - rk A) * s a))
    (S.φ.integrable (μ := volume).mul_const (η / (1 - rk A) * (k * (3 * δ) * (1 - rk A)))) <| .of_forall fun u => by
      by_cases z : S.φ u = 0
      · simp [z]
      rw [value, ← mul_sub, sub_sub_sub_cancel_left, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (S.range u).1, abs_of_pos (div_pos pη pκ), abs_sub_comm]
      gcongr; exacts [(S.range u).1, (h.slow a u z).abs_le int]
  rw [integral_sub (S.φ.integrable_mul (f := fun u : V n => g (Ball.tor (X := F.Space) (a + u) + d.e))
    (g.2.comp (Ball.continuous_tor_add (X := F.Space) (continuous_const_add a) continuous_const))) (S.φ.integrable.mul_const _), integral_mul_const, integral_mul_const, Real.norm_eq_abs] at two
  rw [jensen, em]; clear em
  have c := div_mul_cancel₀ η pκ.ne'
  have pos := div_pos pη pκ
  generalize η / (1 - rk A) = r at *
  rw [abs_le] at two
  obtain b | b := lt_abs.1 bad
  · exact le_abs.2 (.inr (by linear_combination (∫ u, S.φ u) * r * b + mul_pos (mul_pos q pη) pI + two.2 - 2 * δ * (∫ u, S.φ u) * c))
  exact le_abs.2 (.inl (by linear_combination (∫ u, S.φ u) * r * b + mul_pos (mul_pos q pη) pI + two.1 - 2 * δ * (∫ u, S.φ u) * c))

def Even {W : ℝ} (J : Jets E α W) (η δ M : ℝ) (B Q : Set (V n)) : Prop :=
  ∀ Z Λ, On J.frame.sitesᶜ Z → IsLattice (J.N ⊓ Z) Λ → Level B Q δ M (rk Z) (J.share η Λ)

def Even₂ {W : ℝ} (J : Jets E α W) (J' : Jets E α' W) (η δ M : ℝ) (B Q : Set (V n)) : Prop :=
  ∀ Z Λ, On (J.frame.sites ∪ J'.frame.sites)ᶜ Z → IsLattice (J.N ⊓ J'.N ⊓ Z) Λ → ∀ d, Level B Q δ M (rk Z) fun a => J.share₂ J' η Λ a (a + d)

omit [NeZero n] in
theorem Level.div {δ M r c : ℝ} {f : V n → ℝ} (h : Level B Q δ M (c * r) f) (p : 0 < c) : Level B Q δ M r (f · / c) := by
  obtain ⟨m, h⟩ := h
  refine ⟨m / c, fun s x w k => ?_⟩
  simp only [total, integral_div, ← Finset.sum_div, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p]
  exact (h s x w k).trans_eq (by ring)

variable (α₀ : Profile (FarGroup n)) {ε : ℝ} (pε : 0 < ε) (cU : IsCompact U)
include pε cU

theorem uniform_schwarz : ∃ C, ∀ B, IsCompact B → ∃ K, IsCompact K ∧ ∀ α, IsThin α₀ U α →
    ∀ (E : Type) [VField E] W (J : Jets E α W) c, IsChainOf J.line c → ∀ η > 0, ∀ u, Collides c K (C * η) u →
      TranslateVolumeLe B (C * W) {a | ¬Inside η (ε * J.unit) (J.K (a + u)) (J.K a)} := by
  obtain ⟨δ, q, le, half⟩ : ∃ δ > 0, δ ≤ ε / 6 ∧ δ ≤ 1 / 4 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨C, pC, shapes⟩ := exists_small_shapes α₀ q half
  refine ⟨max (32 * C ^ 2 / δ) (2 * C * (32 * C / δ + 1)), fun B b => ?_⟩
  obtain ⟨K, cK, sub, gauge, room⟩ := exists_room (b.add (isCompact_sub cU cU))
  refine ⟨K, cK, fun α thin E _ W J c ⟨L, _, _, j, F, _, _, e, z, fr, he, green⟩ η pη u ⟨s, f, stab, sparse, long⟩ => ?_⟩
  have p := J.pos
  obtain ⟨S, small⟩ := shapes U α thin p
  replace sub : B + S.Q - (B + S.Q) ⊆ K := by grw [small]; exact sub
  have : Fact (0 < η) := ⟨pη⟩
  obtain ⟨d⟩ := exists_disc (X := F.Space) (τ := max (32 * C ^ 2 / δ) (2 * C * (32 * C / δ + 1)) * η) cK gauge room (by unfold Curves.Sparse at sparse; rwa [green] at sparse) (by positivity)
  obtain ⟨E', _, y, ey⟩ := d.e.exists_point
  have t := fr _ J.mem
  have few := schwarz (η := η) t p S (by rw [e.width_eq J.mem, J.width]; exact J.wide) q (by linarith) d ey sub pC (by grw [← le_max_left]; apply le_of_eq; field)
  simp only [e.width_eq J.mem, e.unit_eq J.mem, J.width, origin_K z J.mem t he] at few
  have pW := J.width_pos
  refine (few.union (few.shift u) (by positivity) (by positivity)).mono le_rfl (by grw [← le_max_right]; linarith) fun a bad => not_and_or.1 fun ⟨one, two⟩ => bad fun Λ l => ?_
  have int : 0 ≤ v (j Λ) := by simpa using l.int
  have same : (plus y (a + u)).space = (plus y a).space := by
    rw [plus_space, plus_space, ey]
    exact (congrArg (· + d.e) ((Ball.tor (X := F.Space)).map_add a u)).trans ((add_assoc ..).trans (congrArg _ (d.period (green ▸ long) (green ▸ stab))))
  replace same := congrArg (·.lenQuot η ((e.frame J.frame).K (α.about F.var.pt)) (.mk _ int) / η) same
  simp only [VPoint.lenQuot_space, plus_pt t] at same
  have a₁ := same.ge.trans (two (y.hom (j Λ)) ⟨by simpa using l.int, by simpa using! (linEmb y.hom.toOpHom).mono ((linEmb j.toOpHom).mono l.le)⟩)
  have a₂ := (one.symm (by rw [← origin_K z J.mem t he]; simp [VPoint.rk_K])).le (Λ := y.hom (j Λ)) (by simpa using l.int)
  rw [length_map, length_map] at a₂
  exact (a₂.trans (add_le_add a₁ le_rfl)).trans (by rw [← Jets.unit]; nlinarith [J.unit_pos])

set_option maxHeartbeats 600000 in
theorem uniform_liouville (cQ : IsCompact Q) (vol : 0 < volume.real Q) : ∃ C > 0, ∀ W B, IsCompact B → ∀ᶠ p in deep n, ∀ α, IsThin α₀ U α →
    ∀ (E : Type) [VField E] (J : Jets E α W), IsChainOf J.line p.1 → Even J p.2 ε (C * W) B Q ∧
      ∀ J' : Jets E α W, J'.line = J.line → Disjoint J.frame.sites J'.frame.sites → Even₂ J J' p.2 ε (C * W) B Q := by
  obtain ⟨δ, q, le, half⟩ : ∃ δ > 0, δ ≤ ε / 28 ∧ δ ≤ 1 / 4 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨C, pC, shapes⟩ := exists_small_shapes α₀ q half
  refine ⟨4 * (C * (32 * C / δ + 1) + 64 * C ^ 4 / δ ^ 2), by positivity, fun W B b => ?_⟩
  obtain ⟨K, cK, sub, gauge, room⟩ := exists_room (b.add (isCompact_sub cU cU))
  obtain ⟨H, pH, small⟩ := exists_pos_mul_lt (a := (δ * volume.real Q) ^ 2) (by positivity) (16 * W)
  obtain ⟨ψ, nonneg, test, near⟩ := exists_bump cQ (mul_pos q vol)
  refine mem_of_superset (mem_generate_of_mem ⟨K, ψ, H, cK, nonneg, test, pH, rfl⟩) ?_
  rintro ⟨c, η⟩ ⟨pη, f, sparse, late⟩ α thin E _ J ⟨L, _, _, j, F, _, _, e, z, fr, he, green⟩
  dsimp only at pη sparse late green ⊢
  have : Fact (0 < η) := ⟨pη⟩
  have pW := J.width_pos
  have p := J.pos
  obtain ⟨S, tiny⟩ := shapes U α thin p
  replace sub : B + S.Q - (B + S.Q) ⊆ K := by grw [tiny]; exact sub
  obtain ⟨d⟩ := exists_disc (X := F.Space) (τ := 32 * C ^ 2 * η / δ) cK gauge room (by unfold Curves.Sparse at sparse; rwa [green] at sparse) (by positivity)
  obtain ⟨E', _, y, ey⟩ := d.e.exists_point
  set M := C * ((32 * C / δ + 1) * W)
  have pM : 0 ≤ M := by positivity
  have comes (I : Jets E α W) (m : I.frame ∈ J.line.frames) (x : V n) {R' : Set Site} (c : R'.Countable) (o : Disjoint I.frame.sites R') :
      ∃ R, R.Countable ∧ Disjoint R R' ∧ Comes η 1 M W B y S j R I.N (fun a => I.K (a + x)) I.unit := by
    have t := fr _ m
    have w := (e.width_eq m).trans I.width
    have u : (e.frame I.frame).unit * α.mass = I.unit := by rw [e.unit_eq m]; rfl
    have l : α.mass ≤ W := by linarith [I.wide]
    have two (a : V n) : (α.about (shift x)).about (shift a) = α.about (shift (a + x)) := by rw [Maass.Divisor.about_about, smul_eq_mul, shift_mul, add_comm]
    have top : (e.frame I.frame).K 0 = F.emb (linEmb j.toOpHom I.N) := by simpa [he, Jets.N] using e.K_about m 0 1
    refine exists_comes (A := (e.frame I.frame).K ((α.about (shift x)).about F.var.pt)) I.frame.countable c o (e.sites_eq m ▸ Maass.Frame.on_K ..) I.on_N (fun _ => I.on_K _)
      (F.var.subbundle_kernel t _) (top ▸ Maass.Frame.K_le ..) ?_ (fun a => by rw [plus_pt t, origin_K z m t he, two]; rfl) zero_le_one ?_ (fun a b h => .of_excess_le₂ ?_) ?_
    · rw [Maass.Frame.rk_K_of_le _ (by simpa [w]), I.rk_N, ← u, w, e.unit_eq m]; simp [mul_sub]
    · rw [F.var.ht_K t, w, Maass.Divisor.mass_about, max_eq_left (sub_nonneg.2 l)]; nlinarith [I.unit_pos]
    · rw [plus_pt t, plus_pt t, two, two, add_right_comm]
      exact (excess_shift_le_drift y p (l.trans w.ge) ..).trans (by rw [u]; nlinarith [S.near b h, I.unit_pos])
    simpa only [plus_pt t, two, one_mul, u, w, mem_ofPred] using (schwarz (η := η) t p S (I.wide.trans w.ge) q (by linarith) d ey sub pC (by apply le_of_eq; field)).shift x
  have even {k R N X κ Λ} (h : Comes η k M W B y S j R N X κ) (two : k ≤ 2) (l : IsLattice N Λ) (cont : Continuous fun a => length η (X a) Λ) :
      Level B Q ε (4 * (C * (32 * C / δ + 1) + 64 * C ^ 4 / δ ^ 2) * W) κ fun a => length η (X a) Λ := by
    obtain ⟨A, -, s, rfl, h⟩ := h
    obtain ⟨g, m, norm, deg, few⟩ := exists_exponent s d ey sub p q pC pM pW.le (.mk (j Λ) (by simpa using l.int))
    have calm (a : V n) : |bumpMean (X := F.Space) f ψ a g - bumpMean (X := F.Space) f ψ 0 g| ≤ δ * volume.real Q * η := by
      have sq : _ ≤ F.laplacian.Δ g g * (4 * (H * η)) := bumpMean_sub (X := F.Space) (f := f) (φ := ψ) (green ▸ late) m a
      grw [(le_abs_self _).trans ((F.laplacian.Δ g).le_of_opNorm_le_of_le deg norm), two] at sq
      exact abs_le_of_sq_le_sq (sq.trans (by linear_combination η ^ 2 * small)) (by positivity)
    have same (a) : length η ((plus (F.point 0) a).pt A) (j Λ) = length η (X a) Λ := by
      obtain ⟨-, Y, -, e, same⟩ := h a
      simpa [e] using same ⊥ Λ (Class.bot _) l.le
    have top (a) : length η (X a) Λ ≤ 1 - rk A := by
      grw [← same, length_le, exc, rk_le_one]; simp
    have pI : 0 < ∫ u, S.φ u := (div_pos p pC).trans_le ((div_le_iff₀' pC).2 S.bump)
    have pκ := sub_nonneg.2 (rk_le_one A)
    let G (a : V n) := bumpMean (X := F.Space) f S.φ a g
    have cG : Continuous G := continuous_bumpMean (X := F.Space) S.φ
    have bG (a) : |G a| ≤ (∫ u, S.φ u) * η := (abs_bumpMean_le (X := F.Space) (φ := S.φ) (S.range · |>.1) a).trans (mul_le_mul_of_nonneg_left norm pI.le)
    obtain ⟨m, level⟩ : ∃ m, ∀ a, |(∫ u in Q, G (a + u)) - m| ≤ (∫ u, S.φ u) * (3 * (δ * volume.real Q) * η) :=
      ⟨_, bumpMean_level (X := F.Space) (φ := S.φ) (S.range · |>.1) norm near calm⟩
    change TranslateVolumeLe _ _ {a | _ < |length η _ (j Λ) - (η - G a / _) * _ / η|} at few
    simp only [same] at few
    clear_value G
    generalize ∫ u, S.φ u = I at pI bG level few
    generalize 1 - rk A = κ at top pκ few
    obtain ⟨c, pc, rfl⟩ : ∃ c ≥ 0, c * (I * η) = κ := ⟨_, by positivity, div_mul_cancel₀ _ (by positivity)⟩
    have e (a) : (η - G a / I) * (c * (I * η)) / η = c * (I * η - G a) := by field
    simp only [e] at few
    have pk := s.nonneg
    refine (Level.level_of_few_deviations (Q := Q) (g := fun a => c * (I * η - G a)) (δ := ε / 4) (r := 2 * (c * (I * η))) (m := c * (volume.real Q * (I * η) - m))
      (by positivity) (by positivity) cont (by fun_prop) (fun a => ?_) (few.sub fun a i => mem_ofPred.2 (lt_of_le_of_lt ?_ i)) fun a => ?_).imp
      fun m h s x w cells => (h s x w cells).trans (by grw [two]; apply le_of_eq; simp only [M]; field)
    · have b := abs_le.1 (bG a)
      exact abs_le.2 ⟨by linear_combination c * b.1 + length_nonneg (η := η) (X := X a) (a := Λ), by linear_combination c * b.2 + top a + pκ⟩
    · grw [two, le]; linarith
    rw [integral_const_mul, integral_sub (integrableOn cQ continuous_const) (integrableOn cQ (by fun_prop)), setIntegral_const, smul_eq_mul, ← mul_sub, sub_sub_sub_cancel_left,
      abs_mul, abs_of_nonneg pc, abs_sub_comm]
    grw [level a, le]; linarith [mul_nonneg (mul_pos pε vol).le pκ]
  refine ⟨fun Z Λ o l => ?_, fun J' line dis Z Λ o l x => ?_⟩
  all_goals obtain ⟨T, out, cT, o⟩ := (on_iff_lies.1 o).exists_countable; rw [subset_compl_iff_disjoint_left] at out
  · obtain ⟨R, cR, dR, h⟩ := comes J J.mem 0 cT out
    obtain ⟨R', -, dZ, k⟩ := comes_const η M W B y S j cR (on_iff_lies.2 (o.mono dR.subset_compl_left))
    have := even (h.mul k dZ.symm pM) (by norm_num) l (by simpa [Jets.share, J.unit_pos.ne'] using (J.continuous_share (η := η) Λ).mul_const J.unit)
    exact Level.div (by simpa using this) J.unit_pos
  rw [disjoint_union_left] at out
  obtain ⟨R, cR, dR, h⟩ := comes J J.mem 0 (cT.union J'.frame.countable) (out.1.union_right dis)
  rw [disjoint_union_right] at dR
  obtain ⟨R', cR', dR', h'⟩ := comes J' (line ▸ J'.mem) x (cT.union cR) (out.2.union_right dR.2.symm)
  rw [disjoint_union_right] at dR'
  obtain ⟨_, -, dZ, k⟩ := comes_const η M W B y S j (cR.union cR') (on_iff_lies.2 (o.mono (dR.1.union_left dR'.1).subset_compl_left))
  have pos := mul_pos J.unit_pos J'.unit_pos
  have := even ((h.mul h' dR'.2.symm pM).mul k dZ.symm pM) (by norm_num) l (by
    simpa [Jets.share₂, div_mul_cancel₀ _ pos.ne'] using ((J.continuous_share₂ (η := η) J' Λ).comp₂ continuous_id (continuous_add_const x)).mul_const (J.unit * J'.unit))
  exact Level.div (by simpa using this) pos

end FormsAsCovers.Blur.Equation
