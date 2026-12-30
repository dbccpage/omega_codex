import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.UniformApproximation
import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.FrobeniusContraction
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Main
import Gln.GaussianModel.SteinbergForms.Sheets.CircleGenericPoint
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

noncomputable section

namespace SteinbergForms.Sheets.Split
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Lin.Sub
open Maass.Legs (CoverPoint ConstantOrbits)
open SteinbergForms.Leaf (Roots)

variable {L Ω : Lin} [World L] [Tensor Ω] {Θ : GaussianFoundations.Integers.Theta L} {ι : Type} [Finite ι] {ε : ℝ}

theorem irrational_log {p q : ℕ} (a : p.Prime) (b : q.Prime) (n : p ≠ q) : Irrational (Real.log p / Real.log q) := by
  rintro ⟨r, e⟩
  have pos {p : ℕ} (a : p.Prime) : 0 < Real.log p := Real.log_pos (mod_cast a.one_lt)
  obtain ⟨m, h⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (Rat.cast_nonneg.1 (e ▸ (div_pos (pos a) (pos b)).le)))
  rw [Rat.cast_def, div_eq_div_iff (by simp) (pos b).ne', h, Int.cast_natCast, mul_comm (Real.log p), ← Real.log_pow, ← Real.log_pow] at e
  have k := Real.log_injOn_pos (by simp [b.pos]) (by simp [a.pos]) e
  exact n (Nat.prime_eq_prime_of_dvd_pow a b ((mod_cast k : q ^ m = p ^ r.den) ▸ dvd_pow_self p r.den_nz))

theorem le_of_unit {F G : SubField L} (f : constants L ≤ F) (g : constants L ≤ G) {S : Set Site} (s : S.Countable) (h : ∀ X : L.Sub Unit, F X → On Sᶜ X → G X) :
    F ≤ G := by
  intro ι _ X m
  cases isEmpty_or_nonempty ι
  · rw [show X = ⊤ from top_unique fun x _ => Subsingleton.elim 0 x ▸ zero_mem _]; exact G.top
  obtain ⟨T, t, o⟩ := exists_on X
  obtain ⟨Φ, p, b, z, oΦ⟩ := exists_fresh_packing L ι t
  obtain ⟨π, -, off⟩ := exists_perm_off s (Class.top _ (ι := Unit)) (pack Φ X)
  have k : G (pack Φ X) := by simpa using G.perm_mem π⁻¹ (h _ (F.perm_mem π (Class.pack _ (f ⟨b, z⟩) m)) off)
  exact G.copious.of_inf_pow (On.indep_compl o oΦ).base p.base_ne_bot (p.packs.unpack_pack X ▸ Class.unpack _ (g ⟨b, z⟩) k)

theorem point_ext {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {x y : CoverPoint N Ω} {S : Set Site} (s : S.Countable)
    (c : ∀ {ι : Type} [Finite ι] {C : L.Sub ι}, Neutral C → x C = y C) (h : ∀ X : L.Sub Unit, N.field X → On Sᶜ X → x X = y X) {X : L.Sub ι} (m : N.field X) : x X = y X := by
  cases isEmpty_or_nonempty ι
  · ext v; rw [Subsingleton.elim v 0]; simp
  obtain ⟨T, t, o⟩ := exists_on X
  obtain ⟨Φ, p, b, z, oΦ⟩ := exists_fresh_packing L ι t
  obtain ⟨π, -, off⟩ := exists_perm_off s (Class.top _ (ι := Unit)) (pack Φ X)
  have n : Neutral Φ := ⟨b, z⟩
  have k := Class.pack _ (x.le n) m
  have := h _ (N.field.perm_mem π k) off
  rw [x.map_perm π k, y.map_perm π k, Emb.eq_iff, x.map_pack n p m (On.indep_compl o oΦ), y.map_pack n p m (On.indep_compl o oΦ), c n, ← dist_eq_zero,
    (y.isPacking n p).dist_pack (On.indep_compl (x.on m o) (y.on (y.le n) oΦ)) (On.indep_compl (y.on m o) (y.on (y.le n) oΦ))] at this
  simpa [Nat.card_pos.ne'] using this

variable [GaussianFoundations.Integers.Large L]

theorem hasLength_of_near (x : CoverPoint Θ.cover Ω) {p : ℕ} (prime : p.Prime) {X C : L.Sub Unit} (m : Θ.field X) (n : Neutral C) {u}
    (near : ∀ i : ℕ, dist (x (Θ.cover.act (Flow.line.real (Real.log p) ^ i) X)) (x C) ≤ ε) (far : ε < dist X C) (moved : ε < dist (x (Θ.cover.act u X)) (x C)) :
    Flow.line.HasLength x.periods (Real.log p) := by
  obtain free | ⟨t, l⟩ | all := Legs.length_cases x.isClosed_periods
  · obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out Θ.cover
    rw [← x.extend_periods R] at free
    have c : Θ.cover.field C := Θ.constants_le n
    have lim := ((Legs.Frozen.tendsto_excess₂ free (R.alg m) (R.alg c)).add (Legs.Frozen.tendsto_excess₂ free (R.alg c) (R.alg m))).comp
      (f := fun i : ℕ => Flow.line.real (Real.log p) ^ i) (x := atTop) (tendsto_comap_iff.2 (by
        simpa [Function.comp_def] using tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (Nat.one_lt_cast.2 prime.one_lt))))
    refine (far.not_ge ?_).elim
    rw [← dist_eq_excess_add_excess, Emb.dist_eq] at lim
    refine le_of_tendsto' lim fun i => (near i).trans_eq' ?_
    simp only [Function.comp, ← dist_eq_excess_add_excess, Legs.Frozen.translate_apply, R.extend_apply]
    rw [R.tr_ext m, R.tr_ext c, Θ.cover.act.const _ n, R.lift_ext _ (Θ.cover.act.mem _ m), R.lift_ext _ c, Emb.dist_eq]
  · obtain ⟨q, b, rfl⟩ := ConstantOrbits.prime x l
    obtain rfl | ne := eq_or_ne p q
    · exact l
    have : Fact (0 < Real.log q) := ⟨l.pos⟩
    have dense := denseRange_zsmul_iff_nsmul.1 (AddCircle.denseRange_zsmul_coe_iff.2 (irrational_log prime b ne))
    have op : IsOpen {t : ℝ | ε < dist (x (Θ.cover.act (Flow.line.real t) X)) (x C)} := isOpen_lt continuous_const
      ((x.toPPoint.continuous (fun _ => Θ.cover.act.mem _ m) ((Θ.cover.act.continuous m).comp Flow.line.continuous_real)).dist continuous_const)
    obtain ⟨i, t, lt, e⟩ := dense.exists_mem_open (QuotientAddGroup.isOpenMap_coe _ op) ⟨_, Flow.line.pos u, moved, rfl⟩
    obtain ⟨k, e⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (e.trans (QuotientAddGroup.mk_nsmul ..).symm))
    obtain ⟨z, per, pos⟩ := l.mem
    have := zpow_mem per k _ _ (Θ.cover.act.mem (Flow.line.real t) m)
    rw [Θ.cover.act.apply_apply _ _ m, show Flow.line.real t * z ^ k = Flow.line.real (Real.log p) ^ i from Flow.line.ext (by simp [pos] at e ⊢; linarith)] at this
    exact ((near i).not_gt (this ▸ lt)).elim
  · obtain ⟨z, per, pos⟩ := all (Flow.line.pos u)
    rw [← Flow.line.ext pos, per _ _ m, ← Θ.cover.act.one_apply m] at moved
    exact (moved.not_ge (by simpa only [pow_zero] using near 0)).elim

omit [GaussianFoundations.Integers.Large L] in
theorem on_const {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} (x : CoverPoint N Ω) {X C : L.Sub ι} {S} (m : N.field X) (n : Neutral C) (e : x X = x C) (o : On S X) : On S C :=
  let ⟨T, l, c, h⟩ := x.on m o
  ⟨T, l, c, fun g f => eq_of_dist_eq_zero <| by
    rw [← x.constEmb.dist_eq ((constants L).perm_mem g n) n, x.constEmb.map_perm g n]; exact dist_eq_zero.2 (show perm g (x C) = x C from e ▸ h g f)⟩

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {𝒦 : Ultrafilter ℕ} {P P' : Power K 𝒦}

variable [AdicField σ K] {e : Maass.PPoint Θ.cover.field K} (s : Sheet Θ.cover e (Flow.line.real (Real.log ℓ)) 𝒦)

structure Steady : Prop where
  flat : Flat Θ.cover e
  contracts : Contracts Θ (Real.log ℓ)
  frobenius {P : Power K 𝒦} (F : Fibre P) : HasFrobenius Θ.cover (s.leg F).toPPoint (Flow.line.real (Real.log ℓ))
  divisor : ∃ Δ : Divisor e, ∀ (P : Power K 𝒦) (F : Fibre P), rk (s.leg F Δ.X ⊔ Δ.range F) < 1

variable {s} {X : L.Sub Unit}

theorem dist_red_le (h : s.NearConstant X ε) (m : Θ.field X) (F : Fibre P) : dist (red (s.leg F X)) (red (P.diag (e X))) ≤ 2 * ε := by
  obtain ⟨c, d, le, lt, b, eq, h⟩ := h
  have := (excess_mono₃ (fib_le_range F le lt b) le_rfl).trans ((red.toSpec.excess_spec_le _ _).trans (h P F))
  rw [eq, fib_lat, IsScalingEmbedding.res_red] at this
  rw [dist_eq_excess_add_excess, excess_swap₂, Spec.rk_eq, Spec.rk_eq, Emb.rk_eq, e.rk_eq m, (s.leg F).rk_eq m]; linarith

theorem steady {φ u} (fr : HasFrobenius Θ.cover e φ) (con : Contracts Θ (Real.log ℓ)) (m : Θ.field X) (p : 0 < ε) (h : s.NearConstant X ε)
    (h' : s.NearConstant (Θ.cover.act u X) ε) (moved : 16 * ε ≤ dist (red (e (Θ.cover.act u X))) (red (e X))) : Steady s := by
  obtain ⟨C, n, (eq : red (e X) = red (e C))⟩ := ConstantOrbits.const fr.flat.reduce fr.length fr.unramified m
  have mC : Θ.cover.field C := Θ.constants_le n
  have m' := Θ.cover.act.mem u m
  have far : 8 * ε ≤ dist X C := by
    have := (Θ.cover.act u).dist_eq m mC
    rw [Θ.cover.act.const u n] at this
    linarith [(red.toSpec.dist_le _ _).trans (e.dist_le m' m), dist_triangle_right (Θ.cover.act u X) X C]
  refine ⟨fr.flat, con, fun {P} F => ?_, ?_⟩
  · have dg := P.V.isScalingEmbedding₂ one_pos
    have c : red (s.leg F C) = red (P.diag (e X)) := by rw [s.const F n, ← dg.res_red, ← dg.res_red, eq]
    have l := hasLength_of_near (s.flat F fr.flat).reduce (Fact.out : Nat.Prime ℓ) m n (u := u) (ε := 2 * ε) (fun i => by
      obtain ⟨F', k⟩ := F.exists_multiple (c := (ℓ : ℚ_[ℓ]) ^ i) (pow_ne_zero _ (mod_cast (Fact.out : Nat.Prime ℓ).ne_zero))
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le)
      simpa [s.smul k m, c] using dist_red_le h m F') (by linarith) (by
      rw [← dg.res.dist_eq, dg.res_red, dg.res_red] at moved
      simp only [Flat.reduce_apply, PartialFieldEmb.toPPoint_apply, c]
      linarith [dist_red_le h' m' F, dist_triangle_left (red (P.diag (e (Θ.cover.act u X)))) (red (P.diag (e X))) (red (s.leg F (Θ.cover.act u X)))])
    exact ⟨s.flat F fr.flat, l.mem.elim fun _ k => Flow.line.ext (k.2.trans (Flow.line.pos_real _).symm) ▸ k.1, l, CoverPoint.unramified_line _⟩
  obtain ⟨c, d, le, lt, b, lc, h⟩ := h
  obtain ⟨Y, ⟨mY, bY⟩, near⟩ : ∃ Y, (Θ.field Y ∧ Bdl Y) ∧ dist X Y < ε :=
    let ⟨n, g, t, R, r, d⟩ := (constants L).exists_expr_pi (A := Θ.A) m p
    ⟨_, (Θ.field.toClass ⊓ Bdl).relImage ⟨Θ.constants_le r, r.1⟩ (Class.pi _ fun a => ⟨Θ.field.perm_mem _ (Θ.mem _), Invariant.bdl_perm _ (Θ.ht_le.choose_spec _).1⟩), d⟩
  replace near := near.le
  obtain ⟨D, (nD : Neutral D), -, -, full, rD⟩ := (GaussianFoundations.Integers.rich (L := L) le_rfl).exists_compl_in (X := Y ⊔ C)
    (le_baseConstants_of_swaps (F := ⊤) (.of_hasSwaps HasCopies.swaps) trivial) (Class.top _)
  have mD : Θ.cover.field D := Θ.constants_le nD
  obtain ⟨⟨a, la⟩, c', lc'⟩ := And.intro (Bop.exists_lattice (lat (e D))) (Bop.exists_lattice (lat (e X) ⊔ lat (e D)))
  obtain ⟨v, w, hv, hw, sum⟩ := (Bop.lattice_le_sup₂_iff (a := c') (b := c) (b' := a)).1 (by rw [lc', lc, la])
  have ha : ‖a‖ ≤ 1 := Bop.norm_le_one_iff.2 (la.trans_le (lat_le_ball _))
  have hc : ‖c'‖ ≤ 1 := Bop.norm_le_one_iff.2 (lc'.trans_le (sup_le (lat_le_ball _) (lat_le_ball _)))
  refine ⟨⟨Y, C ⊔ D, mY, bY, Class.sup _ n nD, by simpa [sup_assoc] using full, c', d, hc, lt, b * .const v hv, ?_⟩, fun P F => ?_⟩
  · rw [lc', fib_sup (lat_le_ball _), fib_lat, fib_lat, eq]; exact (fr.flat.reduce.const.map_sup n nD).le
  have form : Form.const c' hc + .const d lt.le * (b * .const v hv) = (.const c le + .const d lt.le * b) * .const v hv + .const a ha * .const w hw :=
    funext fun k => Subtype.ext (funext fun z => show c' + d * ((b k).1 z * v) = (c + d * (b k).1 z) * v + a * w by rw [sum]; noncomm_ring)
  have range : (Bop.val (F.value (Form.const c' hc + .const d lt.le * (b * .const v hv)))).range ≤
      (Bop.val (F.value (.const c le + .const d lt.le * b))).range ⊔ P.diag (e D) := by
    rw [form, map_add, map_mul, map_mul, ← Bop.span_lattice, ← Bop.span_lattice]
    grw [Bop.lattice_add_le, Bop.lattice_mul_le _ (norm_value ..), Bop.lattice_mul_le _ (norm_value ..), Hom.map_sup]
    rw [Bop.span_lattice (F.value (.const a ha)), value_const, show e D = (Bop.val a).range by simp [← Bop.span_lattice, la]]
    simp
  have r : rk X = rk C := by simpa [e.rk_eq m, e.rk_eq mC] using congrArg rk eq
  have one := (excess_triangle₄ _ _ (s.leg F Y)).trans (add_le_add (h P F) (((s.leg F).exc_apply_apply m mY).trans_le ((excess_le_dist₂ ..).trans near)))
  refine (rk_mono (sup_le_sup_left range (s.leg F Y))).trans_lt ?_
  grw [← sup_assoc, rk_sup_le, Emb.rk_eq, e.rk_eq mD, sup_comm]
  rw [exc, (s.leg F).rk_eq mY] at one
  have two := excess_triangle₄ C Y X
  rw [show exc C Y = rk (Y ⊔ C) - rk Y by rw [exc, sup_comm]] at two
  simp [exc] at rD
  linarith [dist_eq_excess_add_excess X C, excess_swap₂ X C, (excess_le_dist₂ Y X).trans ((dist_comm ..).trans_le near)]

namespace Steady
variable (h : Steady s)
include h

theorem const_eq : ∃ T : Set Site, T.Countable ∧ ∀ {P P' : Power K 𝒦} (F : Fibre P) (F' : Fibre P') (X C C' : L.Sub Unit), Θ.field X → On Tᶜ X → Neutral C → Neutral C' →
    red (s.leg F X) = red (s.leg F C) → red (s.leg F' X) = red (s.leg F' C') → C = C' := by
  obtain ⟨Δ, ne⟩ := h.divisor
  obtain ⟨T, w⟩ := Δ.exists_within 𝒦
  refine ⟨T, w.countable, fun {P P'} F F' X C C' m o n n' r r' => dist_le_zero.1 (ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε : ℝ => 2 * (2 * ε + ε ^ 2))
    ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left inf_le_left) (eventually_nhdsWithin_of_forall fun ε p => ?_))⟩
  obtain ⟨τ, t⟩ := F.exists_transport F'
  have := slowly_neBot P.free
  obtain ⟨U, l, u, oU⟩ := On.exists_countable o
  obtain ⟨D, mem, near⟩ := Δ.exists_near (N := Θ.cover) s h.flat F (ne _ F) w u (Set.subset_compl_iff_disjoint_left.1 l) (A := ⊤) (Y := ⊥) (Q := X) (Q' := X) (C := ⊥)
    (φ := (Flow.line.real (Real.log ℓ) ^ ·)) (by simp [m, o]) (Class.bot _) (Class.bot _) (by simp) (fun _ => by simp; positivity)
    (fun j g z => by simp [show g = 1 from Flow.line.ext (by simpa using z), Θ.cover.act.one_apply (Θ.cover.act.mem _ m)]) p
  have key {P' : Power K 𝒦} {G : Fibre P'} {τ} (t : F.IsTransport G τ) {C : L.Sub Unit} (n : Neutral C) (r : red (s.leg G X) = red (s.leg G C)) :
      ∀ᶠ k in slowly 𝒦, dist (τ (D k)) (P'.diag (e C)) ≤ 2 * ε + ε ^ 2 := by
    have fr := h.frobenius G
    rw [← s.const G n]
    refine near t ⟨_, .id _, .id, s.leg G, fun _ => rfl⟩ (s.leg G C) ((s.leg G).toPPoint.on (Θ.constants_le n) (on_const fr.flat.reduce m n r oU))
      (fun θ p => squeeze_zero (fun _ => excMod_nonneg _ _) (fun j => by simpa using excMod_le_distMod _ _) (fr.tendsto_distMod h.contracts m n r p)) fun j => ?_
    have : red (s.leg G (Θ.cover.act (Flow.line.real (Real.log ℓ) ^ j) X)) = red (s.leg G X) := pow_mem fr.period j _ _ m
    simp only [top_inf_eq, this, r]; simp; positivity
  obtain ⟨k, a, b⟩ := ((key F.isTransport_refl n r).and (key t n' r')).exists
  rw [PartialFieldEmb.refl_apply, ← τ.dist_eq (mem k) (diag_mem F _), t.diag] at a
  rw [← (s.leg F').dist_eq (Θ.constants_le n) (Θ.constants_le n'), s.const F' n, s.const F' n']
  linarith [dist_triangle_left (P'.diag (e C)) (P'.diag (e C')) (τ (D k))]

theorem red_eq (F : Fibre P) {X : L.Sub ι} (m : Θ.field X) : red (s.leg F X) = red (P.diag (e X)) := by
  obtain ⟨T, t, same⟩ := h.const_eq
  have fl : Flat Θ.cover (e.push P.diag) := fun _ _ _ _ f C n => by simpa only [Maass.PPoint.push_apply, (P.V.isScalingEmbedding₂ one_pos).rk_map_red] using h.flat f n
  refine point_ext (x := (s.flat F h.flat).reduce) (y := fl.reduce) t (fun n => congrArg (red ·) (s.const F n)) (fun X m o => ?_) m
  have const {P : Power K 𝒦} (F : Fibre P) : ∃ C : L.Sub Unit, Neutral C ∧ red (s.leg F X) = red (s.leg F C) :=
    ConstantOrbits.const _ (h.frobenius F).length (h.frobenius F).unramified m
  obtain ⟨C, n, r⟩ := const F
  suffices red (e C) = red (e X) by simp [r, s.const F n, ← (P.V.isScalingEmbedding₂ one_pos).res_red, this]
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨c, q, near⟩ := s.near m ε p
  obtain ⟨M, near, pos⟩ := (tendsto_natCast_atTop_atTop.eventually (near.and (eventually_gt_atTop 0))).exists
  obtain ⟨G, on⟩ := exists_onCircle K P.free M
  obtain ⟨C', n', r'⟩ := const G
  rw [← ((Power.plain K P.free).V.isScalingEmbedding₂ one_pos).res.dist_eq, IsScalingEmbedding.res_red, IsScalingEmbedding.res_red, same F G X C C' m o n n' r r', ← s.const G n', ← r']
  exact (dist_red_le_distMod _ _).trans (near _ G on)

end Steady

end SteinbergForms.Sheets.Split
