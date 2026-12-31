import Gln.GaussianModel.SteinbergForms.TrueCovers.RamifiedCharacter.Main
import Gln.GaussianModel.SteinbergForms.TrueCovers.RamifiedCharacter.Hecke
import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.DeepLevel

noncomputable section
namespace SteinbergForms.Actual.Sign
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard Module ComplexConjugate
open Definite.Forms (auto shift shift_apply ofLevel mem_ofLevel action)
open MeasureTheory hiding integral
open RamanujanBound.Statement (maximalCompact)
variable [Datum] {v : Place F} {φ : auto} {f : Analysis.Standard.Frame} {W : Submodule ℂ auto} {S : Finset (Place F)} {k : (Full D)ˣ}
local notation "K" => v.adicCompletion F

theorem fullUnits_atPrime (a) : fullUnits (atPrime v a) = Addr.unitAt v (Finset.notMem_empty v) a := fullUnits.apply_symm_apply _

theorem fin_full (x) : Addr.fin v (Finset.notMem_empty v) (full x) = part v x := Alg.ext_coord fun i => by
  rw [Addr.coords_fin, full_apply, Alg.coord_map, coords_part]; simp

theorem gl_eq (ι : Statement.Splitting n v D) (a) : gl ι a = atPrime v (Units.map (Analysis.Standard.equiv ι).toRingEquiv.toMonoidHom a) := Units.ext <| by
  rw [val_gl, ← mat_emb ι (a.1 - 1), emb_mat, ← singleAt_part, ← equiv_apply, val_atPrime]; simp

theorem isBounded (φ : auto) : IsBounded fun g => φ.1 (fullUnits g) :=
  ⟨φ.2.1.comp fullUnits.continuous, φ.2.bounded.imp fun _ h _ => h _, fun δ g => by
    rw [map_mul, show fullUnits (rational δ) = Alg.unitOf FullAdeleRing δ from Units.ext (by simp [val_fullUnits, full_apply]), φ.2.2]⟩

theorem move_eq (h : Fixed φ.1) (l : (ℓ : 𝓞 F) ∈ v.asIdeal) {a b} (e : unitReducedNorm a = unitReducedNorm b) : move (atPrime v a) φ = move (atPrime v b) φ :=
  Subtype.ext <| funext fun g => by
    show φ.1 (g * fullUnits (atPrime v a)) = φ.1 (g * fullUnits (atPrime v b))
    simpa [fullUnits_atPrime, mul_assoc] using! h.ramified (g * Addr.unitAt v (Finset.notMem_empty v) b) (k := b⁻¹ * a) l
      (congrArg Units.val (show unitReducedNorm (b⁻¹ * a) = 1 by simp [e]))

theorem exists_acts (ne : φ ≠ 0) (h : ∀ a, ∃ c : ℂ, move (atPrime v a) φ = c • φ) (order : ∀ a, move (atPrime v (a ^ n)) φ = φ) :
    ∃ x θ, φ.1 (fullUnits x) ≠ 0 ∧ Acts (v := v) (fun g => φ.1 (fullUnits g)) θ ∧ ∀ᶠ a in 𝓝 1, θ a = 1 := by
  obtain ⟨x, ne⟩ := fullUnits.surjective.exists.1 (Function.ne_iff.1 (Subtype.coe_ne_coe.2 ne))
  obtain ⟨θ, e⟩ := exists_local (v := v) (isBounded φ) ne fun a => (h a).imp fun c e g => by rw [← move_apply, e]; rfl
  have c : Continuous fun a => ∑ i ∈ .range n, (θ a : ℂ) ^ i := by fun_prop
  refine ⟨x, θ, ne, e, (c.continuousAt.eventually_ne (y := 0) (by simp [-Nat.cast_add])).mono fun a z => Circle.ext (sub_eq_zero.1 ((mul_eq_zero_iff_left z).1 ?_))⟩
  rw [Circle.coe_one, geom_sum_mul, sub_eq_zero, ← Circle.coe_pow, ← map_pow]
  exact (mul_eq_right₀ ne).1 ((e _ x).symm.trans (by rw [← move_apply, order]))

variable (S) in
def operators : Subalgebra ℂ (End ℂ auto) := Algebra.adjoin ℂ (shift '' (⨆ v ∉ S, (Addr.unitAt v (Finset.notMem_empty v)).range : Subgroup (Full D)ˣ))

theorem mat_atPrime (l : (ℓ : 𝓞 F) ∈ v.asIdeal) {w} (ι : Statement.Splitting n w D) (a) : mat ι (atPrime v a).1 = 1 := by
  rw [val_atPrime, map_add, map_one, mat_apply, part_singleAt_of_ne (by rintro rfl; exact (isEmpty_splitting l).1 ι), map_zero, add_zero]

theorem Acts.eq {θ} (h : Acts (v := v) (fun g => φ.1 (fullUnits g)) θ) (a) : move (atPrime v a) φ = (θ a : ℂ) • φ :=
  Subtype.ext (funext (fullUnits.surjective.forall.2 fun g => (move_apply ..).trans (h a g)))

set_option maxHeartbeats 400000 in
theorem exists_operator [FiniteDimensional ℂ W] (fixed : ∀ φ ∈ W, Fixed φ.1) (un : ∀ v h, ∀ φ ∈ W, Spherical (f.ι v h) φ)
    (keeps : ∀ v h j, ∀ φ ∈ W, hecke (f.ι v h) j φ ∈ W) (l : (ℓ : 𝓞 F) ∈ v.asIdeal) (stable : ∀ a, ∀ φ ∈ W, move (atPrime v a) φ ∈ W) (a) :
    ∃ b ∈ operators f.S, ∀ φ ∈ W, b φ = move (atPrime v a) φ := by
  have order (a φ) (i : φ ∈ W) : move (atPrime v (a ^ n)) φ = φ := Subtype.ext <| funext <| (fixed _ i).of_pow (h := fullUnits (atPrime v (a ^ n)))
    (by rw [fullUnits_atPrime]; exact Definite.Forms.scalar_unitAt l _) fun w _ => by
      rw [fullUnits_atPrime, map_pow, Units.val_pow_eq_pow_val, map_pow, map_pow]; exact ⟨_, rfl⟩
  have le : Algebra.adjoin ℂ (.range fun i : {v // v ∉ f.S} × ℕ => hecke (f.ι _ i.1.2) i.2) ≤ operators f.S := Algebra.adjoin_le <| Set.range_subset_iff.2 fun i =>
    (operators f.S).sum_mem fun A _ => Algebra.subset_adjoin ⟨fullUnits (gl (f.ι _ i.1.2) A.rep),
      Subgroup.mem_iSup_of_mem i.1.1 (Subgroup.mem_iSup_of_mem i.1.2 (by rw [gl_eq, fullUnits_atPrime]; exact ⟨_, rfl⟩)), rfl⟩
  refine (exists_adjoin W (fun i : {v // v ∉ f.S} × ℕ => hecke (f.ι _ i.1.2) i.2) (fun a => move (atPrime v a)) a n_ne_zero (fun i => keeps _ i.1.2 i.2) stable ?_
    (fun a i => commute_hecke _ (mat_atPrime l _ a) i.2) (fun a b φ i => ?_) (fun φ i => ?_) fun x ix y iy nx ny t p q => ?_).imp fun b => .imp_left (@le b)
  · rintro ⟨v, i⟩ ⟨w, j⟩ φ mem
    obtain rfl | n := eq_or_ne w v
    · exact (un _ w.2 _ mem).comm i j
    have : Commute (hecke (f.ι v v.2) i) (hecke (f.ι w w.2) j) := .sum_left _ _ _ fun _ _ => commute_hecke _ (mat_gl_ne _ _ (Subtype.coe_ne_coe.2 n) _) j
    simp only [← End.mul_apply, this.eq]
  · simp only [← map_mul move, ← map_mul (atPrime v)]; exact move_eq (fixed _ i) l (by rw [map_mul, map_mul, mul_comm])
  · rw [← map_pow move, ← map_pow (atPrime v), order a φ i]
  choose! α val norm using fun v h => (un v h _ ix).exists_values nx fun j => (t (⟨v, h⟩, j)).imp fun _ => And.left
  have val' (v h j) : hecke (f.ι v h) j y = RamanujanBound.heckeValue (pnorm v) (α v) j • y := by
    obtain ⟨c, a, b⟩ := t (⟨v, h⟩, j)
    rwa [smul_left_injective ℂ nx ((val v h j).symm.trans a)]
  obtain ⟨_, θ, ne, acts, near⟩ := exists_acts nx p (order · x ix)
  obtain ⟨_, η, ne', acts', near'⟩ := exists_acts ny q (order · y iy)
  obtain rfl := IsEigen.unique (f := f) ⟨isBounded x, fun v h => (un v h _ ix).satake (val v h), norm⟩ ⟨isBounded y, fun v h => (un v h _ iy).satake (val' v h), norm⟩
    ne ne' (ramified_D l) acts acts' ((near.and near').mono fun _ h => h.1.trans h.2.symm)
  exact ⟨_, acts.eq a, acts'.eq a⟩

theorem exists_large (S) {N : ℕ} (pos : N ≠ 0) : ∃ f : Analysis.Standard.Frame, S ⊆ f.S ∧ ∀ v h, ‖(N : v.adicCompletion F)‖ = 1 ∧
    ∀ x, mat (f.ι v h) x ∈ whole n v ↔ ‖Alg.coords (part v x)‖ ≤ 1 := by
  obtain ⟨f⟩ := nonempty_frame
  have h := (eventually_norm_nat F pos).and (eventually_whole f)
  obtain ⟨T, a, b, c⟩ := ((eventually_ge_atTop f.S).and ((eventually_ge_atTop S).and (eventually_ge_atTop (eventually_cofinite.1 h).toFinset))).exists
  exact ⟨f.enlarge a, b, fun v s => (not_not.1 fun n => s (c ((eventually_cofinite.1 h).mem_toFinset.2 n))).imp_right fun k x =>
    (k _ x).trans (by simp only [Alg.norm_coords_le, coords_part])⟩

theorem conj_atPrime (a) (g : (Full D)ˣ) : ∃ b : (Alg D K)ˣ, reducedNorm₂ b.1 = 1 ∧
    g * fullUnits (atPrime v a) = fullUnits (atPrime v a) * (g * Addr.unitAt v (Finset.notMem_empty v) b) := by
  obtain ⟨g, rfl⟩ := fullUnits.surjective g
  obtain ⟨c, e⟩ := g.isUnit.map (part v)
  have : atPrime v a * g = g * atPrime v (c⁻¹ * a * c) := Units.ext <| by
    rw [Units.val_mul, Units.val_mul, mul_atPrime, val_atPrime, one_add_mul, localExtendByZero_mul, ← e]; simp [mul_sub, sub_mul, mul_assoc, -map_sub]
  refine ⟨(c⁻¹ * a * c)⁻¹ * a, congrArg Units.val (show unitReducedNorm ((c⁻¹ * a * c)⁻¹ * a) = 1 by simp [-mul_inv_rev]), ?_⟩
  simp only [← fullUnits_atPrime, ← map_mul fullUnits]
  rw [← mul_assoc, this, mul_assoc, ← map_mul, mul_inv_cancel_left]

open Definite (IsTest act) in
set_option maxHeartbeats 600000 in
theorem exists_hecke {U e N} (t : IsTest U e) (support : ∀ g, e (Full.toGc g) ≠ 0 → g ∈ Definite.Tests.silent ⊔ NormOneGroup.level D ∅ 1) (pos : N ≠ 0)
    (sub : Adelic.level D ∅ N ≤ U.group) (s : Full.Scalar k) (S : Finset (Place F)) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (g : ι → (Full D)ˣ),
      (∀ i, g i ∈ ⨆ v ∉ S, (Addr.unitAt v (Finset.notMem_empty v)).range) ∧ ∀ φ ∈ ofLevel N, ∀ x, ∑ i, c i * act e φ.1 (x * g i) = act e φ.1 (x * k) := by
  obtain ⟨f, le, large⟩ := exists_large S pos
  obtain ⟨X, big⟩ : ∃ X : Submodule ℂ auto, ∀ {φ}, φ ∈ X ↔ ∀ v h, Spherical (f.ι v h) φ :=
    ⟨⨅ (v) (h), ⨅ k ∈ maximalCompact n v, (move (gl (f.ι v h) k)).eqLocus 1, by simp [Spherical]⟩
  let W := X.map (action t) ⊓ ofLevel N
  have lev : W ≤ ofLevel N := inf_le_right
  have := Definite.Forms.finite_forms t pos
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (inf_le_inf_right _ LinearMap.map_le_range)
  have fixed : ∀ φ ∈ W, Fixed φ.1 := fun _ ⟨⟨φ, _, e⟩, _⟩ => e ▸ t.fixed_act φ.2
  have inside (v h k) (i : k ∈ maximalCompact n v) : fullUnits (gl (f.ι v h) k) ∈ Adelic.level D ∅ N := by
    have {k} (i : k ∈ maximalCompact n v) : (fullUnits (gl (f.ι v h) k)).1 - 1 ∈ Adelic.lattice D ∅ N := by
      rw [gl_eq, fullUnits_atPrime, Addr.val_unitAt, add_sub_cancel_left, Addr.single_mem_lattice, (large v h).1]
      simpa [← equiv_apply] using ((large v h).2 (emb (f.ι v h) (k.1 - 1))).1 (by rw [mat_emb]; exact sub_mem (mem_compact.1 i).1 (one_mem _))
    exact ⟨this i, by simpa only [map_inv] using! this (inv_mem i)⟩
  have un (v h φ) (l : φ ∈ ofLevel N) : Spherical (f.ι v h) φ := fun k i => mem_ofLevel.1 l _ (inside v h k i)
  have integral (v h) {M g} (l : g ∈ Adelic.level D ∅ M) : glAt (f.ι v h) (fullUnits.symm g) ∈ maximalCompact n v := by
    have {x} (l : x - 1 ∈ Adelic.lattice D ∅ M) : mat (f.ι v h) (full.symm x) ∈ whole n v := by
      simpa using add_mem (((large v h).2 (full.symm (x - 1))).2 (by
        rw [← fin_full, full.apply_symm_apply]; exact (Addr.mem_multiples_iff_fin.1 l.2 v _).trans (norm_nat_le ..))) (one_mem _)
    exact mem_compact.2 ⟨this l.1, this l.2⟩
  have silent (v h) {g} (l : g ∈ Definite.Tests.silent) : mat (f.ι v h) (fullUnits.symm g.1).1 ∈ whole n v := by
    obtain ⟨r, eq⟩ := Alg.exists_eq_algebraMap fun x => (Definite.Tests.mem_silent.1 l v (fun l => (isEmpty_splitting l).1 (f.ι v h)) (Alg.of _ x)).eq
    have : r ^ n = 1 := by rw [← reducedNorm_algebraMap₅ (B := D), ← eq]; simp
    rw [mat_apply, ← fin_full, ← val_fullUnits, fullUnits.apply_symm_apply, eq, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
    exact smul_mem_whole (isOfFinOrder_iff_pow_eq_one.2 ⟨n, NeZero.pos n, this⟩).norm_eq_one.le (one_mem _)
  replace support (v h g) (z : e (Full.toGc g) ≠ 0) : glAt (f.ι v h) (fullUnits.symm g.1) ∈ maximalCompact n v := by
    obtain ⟨a, i, b, j, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (support g z)
    have x := silent v h i; have y := silent v h (inv_mem i)
    rw [Subgroup.coe_inv, map_inv] at y
    rw [Subgroup.coe_mul, map_mul, map_mul]
    generalize fullUnits.symm a.1 = a at x y
    exact mul_mem (mem_compact.2 ⟨x, y⟩) (integral v h (M := 1) j)
  have commute (v h j) {φ g} (l : φ ∈ X) (i : glAt (f.ι v h) (fullUnits.symm g) ∈ maximalCompact n v) :
      shift g (hecke (f.ι v h) j φ) = hecke (f.ι v h) j (shift g φ) := fullUnits.apply_symm_apply g ▸ (big.1 l v h).commute i j
  have keeps (v h j) : ∀ φ ∈ W, hecke (f.ι v h) j φ ∈ W := by
    refine fun ψ ⟨i, l⟩ => ⟨?_, mem_ofLevel.2 fun k i => by rw [commute v h j (big.2 (un · · _ l)) (integral v h i), mem_ofLevel.1 l k i]⟩
    clear l
    obtain ⟨φ, l, rfl⟩ := i
    refine ⟨hecke (f.ι v h) j φ, big.2 fun w o k i => (commute v h j l (integral v h (inside w o k i))).trans (congrArg _ (big.1 l w o k i)), Subtype.ext (funext fun x => ?_)⟩
    have val (φ) : (hecke (f.ι v h) j φ).1 x = ∑ A ∈ RamanujanBound.Lat.down j (RamanujanBound.Lat.std _ _ n : RamanujanBound.Cusp.LatAt n v), φ.1 (x * fullUnits (gl (f.ι v h) A.rep)) := by
      rw [hecke, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]; rfl
    refine (integral_congr_ae (.of_forall fun g => ?_)).trans ((integral_finsetSum _ fun _ _ => φ.2.integrable t.isFinite.integrable _).trans (val (action t φ)).symm)
    refine (mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)).trans (Finset.mul_sum ..)
    simpa only [shift_apply, val] using congr($(commute v h j l (support v h g (mod_cast z))).1 x)
  have stable {v : Place F} (l : (ℓ : 𝓞 F) ∈ v.asIdeal) (a) : ∀ φ ∈ W, move (atPrime v a) φ ∈ W := fun ψ i => by
    refine ⟨?_, mem_ofLevel.2 fun k j => Subtype.ext (funext fun x => ?_)⟩; swap
    · obtain ⟨b, one, e⟩ := conj_atPrime a k
      show ψ.1 (x * k * fullUnits (atPrime v a)) = _
      rw [mul_assoc, e, ← mul_assoc, ← mul_assoc, (fixed ψ i).ramified _ l one]; exact congr($(mem_ofLevel.1 i.2 k j).1 (x * fullUnits (atPrime v a)))
    obtain ⟨φ, j, rfl⟩ := i.1
    refine ⟨move (atPrime v a) φ, big.2 fun w h k i => ?_, Subtype.ext (funext fun x => ?_)⟩
    · rw [← End.mul_apply, ((commute_gl _ (mat_atPrime l _ a) k).map move).eq, End.mul_apply, big.1 j w h k i]
    have moves := conj_atPrime a
    show ∫ g : NormOneGroup D FullAdeleRing, e (Full.toGc g) * φ.1 (x * g * fullUnits (atPrime v a)) = act e φ.1 (x * fullUnits (atPrime v a))
    generalize fullUnits (atPrime v a) = h at *
    rw [eq_comm, act, ← (G.measurePreserving_conj h⁻¹).integral_comp
      (equivOfBijective (G.conj h⁻¹).toMonoidHom (G.continuous_conj continuous_const continuous_id) (G.conj h⁻¹).bijective).toHomeomorph.measurableEmbedding]
    refine congrArg _ (funext fun g => congrArg₂ _ ?_ (by simp only [G.val_conj]; simp [mul_assoc]))
    obtain ⟨b, one, eq⟩ := moves g
    rw [← t.central (g := ⟨_, Addr.unitAt_mem (Finset.notMem_empty v) one⟩) (Full.toGc g) (Definite.Forms.scalar_unitAt l b), ← map_mul]
    exact congrArg (e <| Full.toGc · : _ → ℂ) (Subtype.ext (by simp only [G.val_conj]; simp [mul_assoc, eq]))
  have (T : Finset (Place F)) {k} (s : Full.Scalar k) (h : ∀ v ∉ T, (ℓ : 𝓞 F) ∈ v.asIdeal → Addr.fin v (Finset.notMem_empty v) k.1 = 1) :
      ∃ a ∈ operators f.S, ∀ φ ∈ W, shift k φ = a φ := by
    induction T using Finset.cons_induction generalizing k with
    | empty => exact ⟨1, one_mem _, fun φ i => Subtype.ext (funext ((fixed _ i).of_pow s fun v l => ⟨1, by rw [← Addr.reducedNorm_finiteComponent, h v (by simp) l, map_one, one_pow]⟩))⟩
    | cons v T _ ih =>
      by_cases l : (ℓ : 𝓞 F) ∈ v.asIdeal
      swap; exact ih s fun w o i => h w (by simp [o]; rintro rfl; exact l i) i
      let u := k.map (Addr.fin v (Finset.notMem_empty v)).toMonoidHom
      have r := Definite.Forms.scalar_unitAt l u⁻¹
      obtain ⟨a, i, e⟩ := ih (k := k * Addr.unitAt v (Finset.notMem_empty v) u⁻¹) ⟨fun w x => by rw [Units.val_mul, map_mul]; exact (s.1 w x).mul_right (r.1 w x),
          fun w i x => by rw [Units.val_mul, map_mul]; exact (s.2 w i x).mul_right (r.2 w i x)⟩ fun w o i => by
        rw [Units.val_mul, map_mul]
        obtain rfl | n := eq_or_ne w v
        · rw [Addr.fin_unitAt]; exact u.mul_inv
        · rw [Addr.fin_unitAt_ne _ _ n, mul_one, h w (by simp [n, o]) i]
      obtain ⟨b, j, eq⟩ := exists_operator fixed (fun v h φ i => un v h φ (lev i)) keeps l (stable l) u
      refine ⟨a * b, mul_mem i j, fun φ i => ?_⟩
      rw [End.mul_apply, eq φ i, ← e _ (stable l u φ i), show move (atPrime v u) = shift _ from congrArg shift (fullUnits_atPrime u), ← End.mul_apply, ← map_mul, map_inv,
        inv_mul_cancel_right]
  obtain ⟨b, mem, p⟩ := this (Hasse.finite_over F (NeZero.ne ℓ)).toFinset s (by simp +contextual)
  rw [operators, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← Subgroup.coe_toSubmonoid, ← Submonoid.coe_map, Submonoid.closure_eq] at mem
  obtain ⟨d, c, g, rfl⟩ := Submodule.mem_span_set'.1 mem
  choose y i eq using fun j => (g j).2
  refine ⟨_, inferInstance, (c · |>.re), y, fun j => (biSup_mono fun v => mt (@le v) : (⨆ v ∉ f.S, _ : Subgroup (Full D)ˣ) ≤ _) (i j), fun φ l x => ?_⟩
  have val {φ} (l : φ ∈ ofLevel N) : ∑ j, c j * act e φ.1 (x * y j) = act e φ.1 (x * k) := by
    simpa [← eq] using! congr($((p (action t φ) ⟨⟨φ, big.2 (un · · _ l), rfl⟩, mem_ofLevel.2 fun k m => by rw [Definite.Forms.shift_action t (sub m), mem_ofLevel.1 l k m]⟩).symm).1 x)
  have bar := congrArg conj (val (φ := ⟨fun g => conj (φ.1 g), φ.2.1.star, fun _ _ => by rw [φ.2.2], fun _ _ => by rw [φ.2.3]⟩)
    (mem_ofLevel.2 fun k i => Subtype.ext (funext fun g => congr(conj ($(mem_ofLevel.1 l k i).1 g)))))
  have this (x) : conj (act e (fun g => conj (φ.1 g)) x) = act e φ.1 x := by simp [act, ← integral_conj]
  simp only [map_sum, map_mul, this] at bar
  simp only [Complex.re_eq_add_conj, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib, val l, bar, add_self_div_two]

end SteinbergForms.Actual.Sign
