import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.InvariantCover
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.ThetaDegrees
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.CountableRestriction
import Gln.GaussianModel.Ramanujan.Automorphic.Main

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Filter Set NumberField Hodge FormsAsCovers.Blur.True
open GaussianFoundations (Lin World)
open GaussianFoundations.Laurent (Op UltraPower OpField)
open GaussianFoundations.Ideles (Place)
open Grand.Variety (late Consts)
open Grand.Volume (vol)
open Grand.Toric (lin seg)
open Grand.Chow (of)
open scoped Pointwise Grand.Volume GaussianFoundations.Laurent

open QuaternionForms GaussianFoundations.Laurent in
theorem norm_isUnit_mul {F : Type} [OpField F] {a : F} (u : IsUnit a) (z : F) : ‖a * z‖ = ‖z‖ :=
  (rank_mul_le_right ..).antisymm (by simpa [← mul_assoc] using rank_mul_le_right u.unit⁻¹.1 (a * z))

theorem IsFamily.mul {K F E E' : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [AddCommGroup E'] {N} {x : AddChar E F} {x' : AddChar E' F} {S S' σ} {a : F}
    (h : IsFamily K N x S σ) (l : ∀ φ ∈ S, ∃ ψ ∈ S', x' ψ = a * x φ) : IsFamily K N x' S' (UltraPower.diag late a * σ) := by
  obtain ⟨s, rfl, h⟩ := h
  refine ⟨(fun _ => a) * s, map_mul .., fun δ p => (h δ p).mono fun i => .imp fun N => .imp_right fun m => ?_⟩
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (Variety.lmul K a) m)
  rintro _ ⟨_, ⟨_, ⟨φ, i, rfl⟩, z, j, rfl⟩, rfl⟩
  exact ⟨_, l φ i, z, j, mul_assoc ..⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {V : Submodule ℚ (Test (Fin n) ℝ)} {v v' : Place (Fld n)}
  {C : Cone (Sht.Ground L n) (Op (Sht (matrices L) n)) V} {t : ℚ} {σ : UltraPower C.G late}

theorem convex_degree : Convex ℚ (degree n t) := (convex_thetas.smul t).add (Submodule.convex _)

theorem IsFamily.isTotal (mem : bell n ∈ V) {x : AddChar (exponents V) C.G} (ex : ∀ ψ, x ψ = C.x (include' V ψ)) {D} (p : IsPolytope D)
    (deg : ∀ ψ ∈ Toric.points D, t • bell n + ψ.1.val ∈ degree n t) (h : IsFamily (Sht.Ground L n) (Narrow 𝓖 C) x (Toric.points D) σ) :
    IsTotal 𝓖 C t (UltraPower.diag late (C.x (t • ⟨_, mem⟩)) * σ) := by
  classical
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
  let β : V := t • ⟨_, mem⟩
  let S := s.image fun ψ => β + include' V ψ
  have sub : Toric.points D ⊆ include' V ⁻¹' ((β + ·) ⁻¹' convexHull ℚ (S : Set V)) := by
    rw [Toric.points_eq a b]
    refine convexHull_min (fun ψ m => ?_) (((convex_convexHull ℚ _).translate_preimage_right β).linear_preimage (include' V))
    rw [mem_preimage, mem_preimage]; exact subset_convexHull ℚ _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨ψ, m, rfl⟩))
  obtain ⟨z, h⟩ := h.mul (x' := C.x) (S' := convexHull ℚ (S : Set V)) (a := C.x β) fun ψ m => ⟨β + include' V ψ, sub m, by rw [ex, AddChar.map_add_eq_mul]⟩
  refine ⟨S, z, fun φ m => ?_, h⟩
  obtain ⟨ψ, m, rfl⟩ := Finset.mem_image.1 m
  exact deg ψ (a ψ ‹_›)

theorem IsTotal.exists_family (mem : bell n ∈ V) {x : AddChar (exponents V) C.G} (ex : ∀ ψ, x ψ = C.x (include' V ψ)) (h : IsTotal 𝓖 C t σ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (y : ι → exponents V), (∀ i, t • bell n + (y i).1.val ∈ degree n t) ∧
      IsFamily (Sht.Ground L n) (Narrow 𝓖 C) x (Toric.points (hull y)) (UltraPower.diag late (C.x (-(t • ⟨_, mem⟩))) * σ) := by
  obtain ⟨S, s, deg, h⟩ := h
  have (φ : S) : ∃ ψ : exponents V, t • bell n + ψ.1.val = φ.1.1 := by
    obtain ⟨_, ⟨θ, m, rfl⟩, χ, k, e⟩ := deg _ φ.2
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 k
    have e : t • bell n + (t • ofTheta ⟨θ, m⟩ + (a • ζ n + b • (ζ n).exponentFieldMirror)).val = φ.1.1 :=
      .trans (show t • bell n + (t • (θ - bell n) + (a • (ζ n).val + b • (ζ n).exponentFieldMirror.val)) = t • θ + _ by rw [smul_sub]; abel) e
    exact ⟨⟨_, (V.add_mem_iff_right (V.smul_mem t mem)).1 (e ▸ φ.1.2)⟩, e⟩
  choose y e using this
  refine ⟨Option S, inferInstance, inferInstance, (·.elim 0 y), ?_, IsFamily.mul (x := C.x) (S := convexHull ℚ S) ⟨s, h⟩ fun φ m => ?_⟩
  · rintro (_ | φ)
    exacts [⟨_, ⟨bell n, ⟨isTheta_bell, by simp⟩, rfl⟩, 0, zero_mem _, rfl⟩, (e φ).symm ▸ deg _ φ.2]
  obtain ⟨ψ, m, e⟩ := convexHull_min (t := (-(t • ⟨_, mem⟩) + ·) ⁻¹' (include' V '' Toric.points (hull fun i : Option S => i.elim 0 y)))
    (fun φ m => ⟨y ⟨φ, m⟩, le_hull (fun i : Option S => i.elim 0 y) (some ⟨φ, m⟩), eq_neg_add_of_add_eq (Subtype.ext (e ⟨φ, m⟩))⟩)
    (((Toric.convex_points _).linear_image _).translate_preimage_right _) m
  exact ⟨ψ, m, by rw [ex, e, AddChar.map_add_eq_mul]⟩

theorem exists_body {ι : Type} [Fintype ι] [Nonempty ι] (φ : ι → thetas n) (mem : ∀ i, (ofTheta (φ i)).val ∈ V) (a : (ζ n).val ∈ V) (b : (ζ n).exponentFieldMirror.val ∈ V) (p : 0 < t) (M : ℕ) :
    ∃ D : Val (exponents V) → ℝ, IsPolytope D ∧ (∀ ψ ∈ Toric.points D, t • bell n + ψ.1.val ∈ degree n t) ∧
      ∀ G : Val _, D (G.comp (exponents V).subtype.toAddMonoidHom) = t * hull (ofTheta ∘ φ) G + M * (seg (ζ n) G + seg (ζ n).exponentFieldMirror G) := by
  let y (i) : exponents V := ⟨ofTheta (φ i), mem i⟩
  have q := (isPolytope_hull y).ratCast_smul p.le
  refine ⟨(t : ℝ) • hull y + (seg (M • (⟨ζ n, a⟩ : exponents V)) + seg (M • (⟨(ζ n).exponentFieldMirror, b⟩ : exponents V))), q.add (by fun_prop), ?_,
    fun G => by rw [Toric.seg_nsmul, Toric.seg_nsmul, ← nsmul_add, ← nsmul_eq_mul]; rfl⟩
  rw [Toric.points_add q (by fun_prop), Toric.points_add (by fun_prop) (by fun_prop), Grand.Volume.points_smul p]
  rintro _ ⟨_, ⟨ψ, m, rfl⟩, _, ⟨_, i, _, j, rfl⟩, rfl⟩
  obtain ⟨⟨r, -, rfl⟩, s, -, rfl⟩ := And.intro (Toric.mem_points_seg.1 i) (Toric.mem_points_seg.1 j)
  have m : bell n + ψ.1.val ∈ thetas n := points_hull ((convex_thetas.translate_preimage_right (bell n)).linear_preimage (V.subtype ∘ₗ include' V))
    (fun i => show bell n + ((φ i).1 - bell n) ∈ thetas n by simp) m
  refine ⟨_, ⟨_, m, rfl⟩, r • M • (ζ n).val + s • M • (ζ n).exponentFieldMirror.val, add_mem (Submodule.smul_mem _ _ (nsmul_mem (Submodule.subset_span (.inl rfl)) _))
    (Submodule.smul_mem _ _ (nsmul_mem (Submodule.subset_span (.inr rfl)) _)), ?_⟩
  simp only [smul_add, add_assoc]; rfl

variable (two : 2 ≤ frank n) (ne : v ≠ v') (good : (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal) (good' : (latticeDenominator n : 𝓞 (Fld n)) ∉ v'.asIdeal)
include two

set_option maxHeartbeats 1600000 in
variable (L) in
include ne good good' in
theorem generates_at : ∃ T' : Set (GL (Fin n) 𝔸), T'.Countable ∧ T' ⊆ group v v' ∧ ∀ 𝓖 : Setting L n, ∃ T : Set (Test (Fin n) ℝ), T.Countable ∧
    ∀ (V : Submodule ℚ (Test (Fin n) ℝ)) (𝔾 : Subgroup (GL (Fin n) 𝔸)) [Countable V] [Countable 𝔾] (C : Cone (Sht.Ground L n) (Op (Sht (matrices L) n)) V)
      (γ : 𝔾 → C.G →ₒ C.G), T ⊆ V → T' ⊆ 𝔾 → Acts 𝓖 C γ → Generates 𝓖 C fun g : 𝔾.subgroupOf (group v v') => γ ⟨g.1.1, g.2⟩ := by
  obtain ⟨⟨p⟩, ⟨p'⟩⟩ : Nonempty (Parameter v) ∧ Nonempty (Parameter v') := ⟨inferInstance, inferInstance⟩
  obtain ⟨T', count', T, count, restrict⟩ := (models p p' two ne good good').restrict
  choose ι _ _ Φ span using fun j : ℕ => exists_thetas p p' two ne good good' (Nat.one_div_pos_of_nat (n := j))
  refine ⟨Subtype.val '' T', count'.image _, image_subset_iff.2 fun g _ => g.2, fun 𝓖 => ?_⟩
  obtain ⟨ι₀, _, _, Ψ, big⟩ := exists_generic_big 𝓖
  obtain ⟨K, pK, base⟩ := exists_base_le p p'
  refine ⟨insert (bell n) (Exponent.val '' (T ∪ {p.ϖ, p'.ϖ.exponentFieldMirror, ζ n, (ζ n).exponentFieldMirror} ∪ range (ofTheta ∘ Ψ) ∪ ⋃ j, range (ofTheta ∘ Φ j))),
    .insert _ (.image (by simp [count, countable_range]) _), fun V 𝔾 _ _ C γ sub sub' A => ?_⟩
  simp only [insert_subset_iff, image_subset_iff, union_subset_iff, singleton_subset_iff, iUnion_subset_iff, range_subset_iff, mem_preimage, SetLike.mem_coe] at sub
  obtain ⟨mem, ⟨⟨sub, mϖ, mϖ', mζ, mζ'⟩, mΨ⟩, mΦ⟩ := sub
  let H := 𝔾.subgroupOf (group v v')
  let r : H →* 𝔾 := ⟨⟨fun g => ⟨g.1.1, g.2⟩, rfl⟩, fun _ _ => rfl⟩
  have : Countable H := Function.Injective.countable (f := r) fun _ _ e => Subtype.ext (Subtype.ext (congrArg (·.1) e :))
  have : Countable (exponents V) := Function.Injective.countable (f := include' V) fun _ _ h => Subtype.ext (Exponent.ext (congrArg Subtype.val h))
  have : Nonempty (Fin (frank n)) := ⟨0, by omega⟩
  let : DistribMulAction H (exponents V) := {
    smul g ψ := ⟨g.1.1 • ψ.1, A.stable (r g) (include' V ψ)⟩
    one_smul ψ := Subtype.ext (one_smul _ ψ.1), mul_smul g h ψ := Subtype.ext (mul_smul g.1.1 h.1.1 ψ.1)
    smul_zero g := Subtype.ext (smul_zero g.1.1), smul_add g ψ χ := Subtype.ext (smul_add g.1.1 ψ.1 χ.1) }
  obtain ⟨Y, c, pc, num, J, U, B, ex, I⟩ := A.exists_invariant two r fun _ _ => rfl
  set f := (exponents V).subtype.toAddMonoidHom
  obtain ⟨π, inv⟩ : ∃ π : Exponent n →+ exponents V, ∀ ψ : Exponent n, ψ.val ∈ V → f (π ψ) = ψ :=
    let ⟨π, e⟩ := (exponents V).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _); ⟨π, fun ψ m => congrArg Subtype.val (LinearMap.congr_fun e ⟨ψ, m⟩)⟩
  have h : f (π (point p p').ϖ) = (point p p').ϖ ∧ f (π (point p p').ϖ') = (point p p').ϖ' := ⟨inv _ mϖ, inv _ mϖ'⟩
  obtain ⟨P, elam, eh, twist⟩ := restrict (f.comp π) (fun ψ m => inv ψ (sub m)) f π h rfl H fun g m => sub' ⟨g, m, rfl⟩
  have fixed (g : H) {G} (m : G ∈ places n) : G (f (g • π (point p p').ϖ)) = G (point p p').ϖ ∧ G (f (g • π (point p p').ϖ')) = G (point p p').ϖ' := by
    change G (g.1 • f (π _)) = _ ∧ G (g.1 • f (π _)) = _; rw [h.1, h.2]; exact (point_fixed p p').base g.1 G m
  have fix : ((point p p').restrict f π h).Fixed H := ⟨fun g c ψ => (point_fixed p p').val g.1 c ψ.1,
    fun g => forall_mem_image.2 fun G m => (fixed g m).imp (·.trans (congrArg G h.1.symm)) (·.trans (congrArg G h.2.symm)), fun c => ⟨_, (point_fixed p p').mem c, rfl⟩⟩
  have eA (G : Val _) : ((point p p').restrict f π h).A (G.comp f) = (point p p').A G := by simp only [Point.A, Point.B, Point.restrict, AddMonoidHom.comp_apply, h]
  have sees : Volume.Sees Y ((·.comp f) '' places n) := fun D z x => by
    obtain t | t := em (IsToric D)
    · rw [num, map_mul (Chow.map _), Chow.map_of f t, Volume.sees 𝓖 _ fun G m => z _ ⟨G, m, rfl⟩, mul_zero]
    · simp [Chow.of_eq_zero_of_not_isToric t]
  intro w t e ε σ pw pe et large pε unit total
  have pt := pe.trans_le et
  choose D poly deg val using exists_body Ψ mΨ mζ mζ' pe
  have vols : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ 2 * (c * (Volume.genericVol 𝓖 ((e : ℝ) • hull (ofTheta ∘ Ψ)) / 2)) ≤ vol Y (D M) := by
    filter_upwards [eventually_gt_atTop 0, (Volume.tendsto_genericVol 𝓖 ((isPolytope_hull _).ratCast_smul pe.le)).eventually_const_le (half_lt_self (big e pe))] with M pM l
    grw [l]
    rw [vol, vol, num, map_pow (Chow.map _), Chow.map_of f (poly M).toric, show (fun G : Val _ => D M (G.comp f)) = (e : ℝ) • hull (ofTheta ∘ Ψ) + M • Lower.cube ![ζ n, (ζ n).exponentFieldMirror] from
      funext fun G => (val M G).trans (by simp [Lower.cube, mul_add])]
    exact le_of_eq (by field_simp)
  have pv := big e pe
  obtain ⟨ι', _, _, y, hy, family⟩ := total.exists_family mem ex
  obtain ⟨C₁, le₁⟩ := (eventually_all.2 fun i => eventually_pole_le p p' ne good good' pw (hy i)).exists
  let u : AddChar V (UltraPower C.G late) := (UltraPower.diag late).toRingHom.toMonoidHom.compAddChar C.x
  obtain ⟨δ, pδ, g, τ, hτ, gen⟩ := I.generate (m := 2 * (frank n - 1)) (by omega)
    (let ⟨M, p, l⟩ := ((eventually_gt_atTop 0).and vols).exists; ⟨_, poly M, lt_of_lt_of_le (by positivity) l⟩) sees fix P (C := C₁)
    (c := c * (Volume.genericVol 𝓖 ((e : ℝ) • hull (ofTheta ∘ Ψ)) / 2) / K ^ 2) pw pt (by simpa [sq] using large) pε (by positivity)
    ((u.val_isUnit _).mul unit) (isPolytope_hull y) family fun c => by
      obtain ⟨i, e⟩ := exists_hull y ((point p p').restrict f π h c)
      rw [← e, elam]; simpa only [Point.e, Point.restrict, AddMonoidHom.comp_apply, h, Rat.cast_natCast] using! le₁ i c
  simp only [twist] at hτ
  choose j hτ using hτ
  refine ⟨g, fun φ ⟨θ, mθ, eφ⟩ => ?_⟩
  obtain ⟨ψ, eψ⟩ : ∃ ψ : exponents V, (w + t - e) • bell n + ψ.1.val = φ.1 :=
    have e : (w + t - e) • bell n + ((w + t - e) • ofTheta ⟨θ, mθ⟩).val = φ.1 := .trans (show _ + (w + t - e) • (θ - bell n) = (w + t - e) • θ by rw [smul_sub]; abel) eφ
    ⟨⟨_, (V.add_mem_iff_right (V.smul_mem _ mem)).1 (e ▸ φ.2)⟩, e⟩
  obtain ⟨C₂, le₂, le₃⟩ := ((eventually_pole_le p p' ne good good' (t := w + t - e) (ψ := ψ) (by linarith) ⟨_, ⟨θ, mθ, eφ⟩, 0, zero_mem _, (add_zero _).trans eψ.symm⟩).and
    (eventually_all.2 fun i => eventually_pole_le p p' ne good good' (ψ := e • ofTheta (Ψ i)) pe.le
      ⟨_, ⟨_, (Ψ i).2, rfl⟩, 0, zero_mem _, show e • (Ψ i).1 + 0 = _ + e • ((Ψ i).1 - bell n) by rw [smul_sub]; abel⟩)).exists
  obtain ⟨k, small⟩ := exists_nat_one_div_lt (div_pos pδ (Rat.cast_pos.2 pt))
  choose D' poly' deg' val' using exists_body (Φ k) (mΦ k) mζ mζ' pt
  have gen := gen ψ (D 0) (D' 0) (C₂ + C₂) (poly 0) (poly' 0) (fun c => by
    obtain ⟨i, eq⟩ := exists_hull (ofTheta ∘ Ψ) (point p p' c)
    have := le₃ i c
    rw [Val.map_rat] at this
    simp only [elam, Point.e, Point.restrict, AddMonoidHom.comp_apply, h]
    rw [val, ← eq]
    change point p p' c ψ + (e * point p p' c (ofTheta (Ψ i)) + _) ≤ (w + t) * divisor c.1 (bell n) + _ * (point p p').e c
    poles [this, le₂ c]) fun c => by
      rw [elam, eh]; refine le_trans ?_ (val' 0 (point p p' c)).ge
      change t * divisor c.1 (bell n) - δ * divisor c.1 (bell n) ≤ _
      poles [mul_le_mul_of_nonneg_left (span k c) (Rat.cast_nonneg.2 pt.le),
        mul_le_mul_of_nonneg_right ((lt_div_iff₀ (Rat.cast_pos.2 pt)).1 small).le (isTheta_bell.divisor_nonneg c.1)]
  obtain ⟨M, vols, gen⟩ := (vols.and ((tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.2 pK)).eventually gen)).exists
  obtain ⟨M', big'⟩ := (eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2 * (w * j i) + M * K) * K : ℝ)).exists
  obtain ⟨s, b, hs, rank, hb, near⟩ := gen (D M) (D' M') (fun i => -(w • (τ i + j i • (π (point p p').ϖ + π (point p p').ϖ')))) (poly M) (poly' M')
    (le_of_eq_of_le (by push_cast; field_simp) vols) (forall_mem_image.2 fun G m => by
      rw [eA, val, val]; poles [mul_le_mul_of_nonneg_left (base G m).2 M.cast_nonneg]) fun i => forall_mem_image.2 fun G m => by
      have pj : (0 : ℝ) ≤ w * j i := by positivity
      have : G.comp f (g i • (-(w • τ i) - -(w • (τ i + j i • (π (point p p').ϖ + π (point p p').ϖ'))))) = w * j i * (G (point p p').ϖ + G (point p p').ϖ') := by
        rw [smul_add w, neg_sub_neg, add_sub_cancel_left, ← (fixed (g i) m).1, ← (fixed (g i) m).2]
        exact (Val.map_rat ((G.comp f).comp (DistribSMul.toAddMonoidHom _ (g i))) w _).trans (by rw [map_nsmul, map_add, nsmul_eq_mul, mul_assoc]; rfl)
      rw [eA, val', val', this]
      poles [mul_le_mul_of_nonneg_left ((point p p').le_B G) pj, mul_le_mul_of_nonneg_left ((point p p').B_le_A G) pj,
        mul_le_mul_of_nonneg_left (base G m).1 (show (0 : ℝ) ≤ 2 * (w * j i) + M * K by positivity),
        mul_le_mul_of_nonneg_right (big' i) (add_nonneg (Toric.seg_nonneg (ζ n) G) (Toric.seg_nonneg (ζ n).exponentFieldMirror G))]
  have norm (χ) := norm_isUnit_mul (u.val_isUnit χ)
  have comm (χ) : ∀ z, Commute (u χ) z := (isScalar_mk (.of_forall fun _ => C.out.scalar χ)).commute
  have eu (χ) : UltraPower.diag late (C.x χ) = u χ := rfl
  refine ⟨_, _, hs.isTotal mem ex (poly M) (deg M), rank.trans_eq (norm _ s).symm, fun i => (hb i).isTotal mem ex (poly' M') (deg' M'), ?_⟩
  rw [← norm ((w + t) • ⟨_, mem⟩), mul_sub, Finset.mul_sum] at near
  refine le_of_eq_of_le (congrArg _ (congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_))) near
  · simp only [ex, eu, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; rw [← show (w + t - e) • ⟨_, mem⟩ + include' V ψ = φ from Subtype.ext eψ]; module
  have act (χ : V) : UltraPower.map late (γ (r (g i))) (u χ) = u ⟨_, A.stable (r (g i)) χ⟩ := (UltraPower.map_diag ..).trans (congrArg _ (A.hom_x ..))
  change UltraPower.map late (γ (r (g i))) σ * _ = _
  rw [ex, eu, eu, map_mul, map_mul, act, act, (comm _ (UltraPower.map _ _ σ)).eq, mul_assoc, mul_assoc, (comm _ (UltraPower.map _ _ σ)).left_comm]
  refine congrArg _ ?_
  simp only [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2; refine Subtype.ext ?_
  change t • bell n = (w + t) • bell n + ((g i).1.1 • -((w : ℝ) • bell n) + (g i).1.1 • -((w : ℝ) • (f (τ i) + j i • (f (π (point p p').ϖ) + f (π (point p p').ϖ'))).val))
  rw [h.1, h.2, show (f (τ i) + j i • ((point p p').ϖ + (point p p').ϖ')).val = _ from hτ i]
  simp only [smul_neg, smul_sub, smul_comm (g i).1.1 (w : ℝ), smul_inv_smul, add_smul, show w • bell n = (w : ℝ) • bell n from rfl]; abel

variable (L) in
theorem generates : ∃ T' : Set (GL (Fin n) 𝔸), T'.Countable ∧ (∀ g ∈ T', g ∈ linearGL n ∧ 𝔸.absDet g = 1) ∧
    ∀ 𝓖 : Setting L n, ∃ T : Set (Test (Fin n) ℝ), T.Countable ∧
    ∀ (V : Submodule ℚ (Test (Fin n) ℝ)) (𝔾 : Subgroup (GL (Fin n) 𝔸)) [Countable V] [Countable 𝔾] (C : Cone (Sht.Ground L n) (Op (Sht (matrices L) n)) V)
      (γ : 𝔾 → C.G →ₒ C.G), T ⊆ V → T' ⊆ 𝔾 → Acts 𝓖 C γ → Generates 𝓖 C γ := by
  have := RamanujanBound.Cusp.infinite_places (Fld n)
  obtain ⟨v, good, v', good', ne⟩ : {v : Place (Fld n) | (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal}.Nontrivial :=
    ((Ideal.finite_factors (I := .span {(latticeDenominator n : 𝓞 (Fld n))}) (by simpa using latticeDenominator_ne_zero n)).subset fun _ => Ideal.dvd_span_singleton.2).infinite_compl.nontrivial
  obtain ⟨T', b, sub, h⟩ := generates_at L two ne good good'
  exact ⟨T', b, fun _ m => of_mem_group (sub m), fun 𝓖 => (h 𝓖).imp fun _ =>
    And.imp_right fun h V 𝔾 _ _ C γ s s' A _ _ _ _ _ a b c d e f k => let ⟨_, h⟩ := h V 𝔾 C γ s s' A a b c d e f k; ⟨_, h⟩⟩

end FormsAsCovers.Blur.Periods
