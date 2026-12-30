import Gln.GaussianModel.Varieties.Heart.Toric.RankComparison
import Gln.GaussianModel.Cohomology.GenericBundles.HilbertPolynomial
import Gln.GaussianModel.Cohomology.GenericBundles.OperatorIdentities
import Gln.GaussianModel.Cohomology.GenericBundles.Sheaf.SplicedComplex

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound GaussianCohomology GaussianVarieties.Heart.Graded Submodule GaussianFoundations.Laurent TensorProduct
open GaussianCohomology.Angles (unit small vertex IsWindow)
open RamanujanBound.Axes (space lines)
open FormsAsCovers.Hall.Angles (RankFn dim_rankFn)
open FormsAsCovers.Hall.Angles.Free (O Fr timesFr)
variable {R ι κ μ : Type} [OpField R] [Algebra Qbar R] [Fintype ι] [Fintype κ] [Fintype μ] {r : ℕ} {s : Scale r} {θ : ℝ} {a b : ℤ}

variable (R r) in
def lineIso (a b : ℤ) (e : b + a = 0) : (O (space r) R b).obj (unit R) ≅ ((line R r).twist a).obj := ObjectProperty.isoMk _ (((space r).of R).mapIso (asIso (toLine R r a b e)))

theorem lineIso_mul {a' b'} (p : a' + a = 0) (q : b' + b = 0) (c : R) {m : Fin (r + 1) →₀ ℕ} (d : m.degree = a' - b') (h) :
    (lineIso R r a a' p).hom ≫ arrow (mul (c • mono R m) h) ≫ (lineIso R r b b' q).inv = ObjectProperty.homMk (((space r).of R).map
      ((Fr _ _).map (ModuleCat.ofHom (.toSpanSingleton R R c)) ≫ (timesFr _ (.monomial m 1) _ _).app _)) := by
  rw [← Category.assoc, Iso.comp_inv_eq]
  refine ObjectProperty.hom_ext _ ((((space r).of R).map_comp (toLine R r _ _ p) _).symm.trans (.trans (congrArg _ ?_) (((space r).of R).map_comp _ (toLine R r _ _ q))))
  refine FormsAsCovers.Hall.Angles.Free.free_ext ?_
  conv_rhs => rw [timesFr, FormsAsCovers.Hall.Angles.Free.map_lift, FormsAsCovers.Hall.Angles.Free.lift_comp, FormsAsCovers.Hall.Angles.Free.gen_lift]
  exact ModuleCat.hom_ext <| LinearMap.ext fun (x : R) => Subtype.ext <| (congrArg (· * c • mono R m) (toLine_gen p x)).trans (.trans (by simp [mul_smul]) (toLine_act q (x * c) d).symm)

theorem rank_ofMatrix (F : RankFn ((space r).Mod R)) {m : Matrix ι κ (Toric R r)} (h : (toric R r).Maps a b m) :
    F.r (arrow (ofMatrix m h)) = F.r (biproduct.matrix fun i j => arrow (mul (m i j) (h i j))) := by
  classical
  rw [Graded.rank_pi]; congr! 5 with i j
  exact hom_ext fun v => congrFun (Matrix.single_vecMul m i v) j

theorem rank_twist (F : RankFn ((space r).Mod R)) {M N : Graded R r} [Coherent M] [Coherent N] (f : M ⟶ N) :
    F.r ((Twist R r a).map (arrow f)) = F.r (arrow (twistMap f a)) := by rw [← F.comp_iso _ (N.twistIso a).hom, twist_arrow, F.iso_comp]

theorem rank_twist_matrix (F : RankFn ((space r).Mod R)) {m : Matrix ι κ (Toric R r)} (h : (toric R r).Maps a b m) (c) :
    F.r ((Twist R r c).map (arrow (ofMatrix m h))) = F.r (arrow (ofMatrix (a := c + a) (b := c + b) m h.cast)) := by
  let u (ι a) : (free R r ι a).twist c ⟶ free R r ι (c + a) := homMk .id (by simp [add_assoc]) fun _ _ => rfl
  let v (ι a) : free R r ι (c + a) ⟶ (free R r ι a).twist c := homMk .id (by simp [add_assoc]) fun _ _ => rfl
  rw [rank_twist]
  exact (F.le_of_eq_comp (arrow (u ..)) (arrow (v ..)) (by rw [arrow_comp, arrow_comp]; rfl)).antisymm
    (F.le_of_eq_comp (arrow (v ..)) (arrow (u ..)) (by rw [arrow_comp, arrow_comp]; rfl))

variable [NeZero r] (start : s.b₀ = 0) (mid : |θ| ≤ π / 3)
include start mid

theorem rk_line (l : 0 < a) : (s.lines R).rk θ ((Up R r).obj ((line R r).twist a).obj) =
    cos θ * (((s.point : ℂ) + (a + r - 1 : ℤ) + 1) ^ r).re + sin θ * (((s.point : ℂ) + (a + r - 1 : ℤ) + 1) ^ r).im := by
  obtain ⟨e, _, -⟩ := Angles.Sheaf.exists_compatible_twist_maps (R := R) (r := r) (fun _ : Unit => -a) (fun _ => -fun _ => a + r - 1) fun _ _ => by simp; ring
  exact ((s.lines R).rk_iso (asIso ((e ()).app _) ≪≫ (Up R r).mapIso (lineIso R r a (-a) (by simp)))).symm.trans (Angles.rk_bundle start (by omega) (abs_le.1 mid).1 (abs_le.1 mid).2)

variable (R) [IsHard (GaussianFoundations.Laurent.lin R)]

theorem exists_arrows (L : ℕ) [NeZero L] : ∃ (n : ℕ) (v : ℕ → R) (x : Fin (r + 1) → R), IsWindow L v x ∧ ∀ e (f : Toric R r →ₐ[Qbar] R),
    (∀ c, f (c ⊗ₜ 1) = odd e c) → (∀ j, f (1 ⊗ₜ .X j) = even e (x j)) → ∀ (p q : Fin (L + 1)) {a b : ℤ}, -1 - p.1 + a = 0 → -1 - q.1 + b = 0 →
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ _) (h : (toric R r).Maps a b m),
        ((s.lines R).rankFn θ).r ((Up R r).map (arrow (ofMatrix m h))) = n * mrank (m.map (even e (v p) * f ·)) := by
  obtain ⟨_, b, span⟩ := Angles.exists_spanning (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) (Angles.level r L r)
  have := FormsAsCovers.Hall.Angles.OnLines.point_right s (by simp [start]); have := pi_gt_three; have := abs_le.1 mid
  obtain ⟨c, h⟩ := (Angles.generic_stab R (z := s.point) (θ := θ) (by linarith) (by linarith)).explicit (deg := Angles.level r L r) (a := 0) (a' := 1)
    (fun _ => by simp [Angles.level]) (Angles.level_le _) (by simp only [Angles.level_one, Axes.lines_h]; abel) span
  obtain ⟨k, rank⟩ := Angles.Exact.exists_hom span (c := (⌈c⌉₊ + 1 : ℕ)) (by positivity) (h.mono (by push_cast; linarith [Nat.le_ceil c]))
  refine ⟨(⌈c⌉₊ + 1) * 2, _, _, (Angles.isWindow _).image k, fun e f const coord p q a b' hp hq ι κ _ _ m h => ?_⟩
  let K := (even e).toRingHom.toNonUnitalRingHom.comp k
  have real := Angles.Exact.Agrees.realises (Φ := small r L R) (j := (odd e).toRingHom) (κ := K) (x := K 1) (F := (s.lines R).rankFn θ) (c := (⌈c⌉₊ + 1 : ℕ) * 2) span
    (fun A => (rank A).trans <| congrArg _ <| (mrank_map _ e).symm.trans <| congrArg mrank <| by simp only [← map_mul K]; ext; simp [Angles.Exact.dot, K, odd, even]; rfl)
    (fun _ _ => (commute_odd ..).symm) (by simp [← map_mul K]) (by simp [← map_mul K]) (fun o => (Commute.one_right o).map K) fun _ => commute_odd ..
  obtain ⟨ρ, -, word⟩ := Angles.Sheaf.exists_retracts R r L
  have ex (y) (h : y ∈ (freeRankOneAxial R r).deg (b' - a)) : ∃ w, (small r L R).words.act w =
      (ρ p).r ≫ (Up R r).map ((lineIso R r _ _ hp).hom ≫ arrow (mul y h) ≫ (lineIso R r _ _ hq).inv) ≫ (ρ q).i ∧
      FreeRing.lift (Sum.elim (odd e).toRingHom K) w * K 1 = K (vertex r L r p) * f y := by
    have d (m : ((mono R).repr y).support) := mem_line.1 h m (Finsupp.mem_support_iff.1 m.2)
    choose o rel val using Angles.Sheaf.exists_path (κ := K) (poly := f.comp Algebra.TensorProduct.includeRight) coord p
    have sum : ∑ m : ((mono R).repr y).support, (mono R).repr y m • mono R m.1 = y := (Finset.sum_coe_sort _ fun m => _ • mono R m).trans ((mono R).linearCombination_repr y)
    refine ⟨∑ m : ((mono R).repr y).support, .of (.inl ((mono R).repr y m)) * .of (.inr (o m)), ?_, ?_⟩
    · rw [show mul y h = ∑ m, mul ((mono R).repr y m.1 • mono R m.1) (smul_mem _ _ (mono_mem (d m))) from hom_ext fun v => by
        rw [lin_sum, LinearMap.sum_apply]; exact (congrArg (v * ·) sum.symm).trans (Finset.mul_sum ..)]
      simp only [map_sum, Preadditive.sum_comp, Preadditive.comp_sum, Functor.map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have := d m
      rw [lineIso_mul _ _ _ (by omega)]
      exact word p q _ _ _ (MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (by rw [weight_one]; omega)) ((rel m).trans (Angles.Sheaf.rel_single (by omega) _))
    · conv_rhs => rw [← sum]
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, FreeRing.lift_of, FreeRing.lift_of, Sum.elim_inr, mul_assoc, ← map_mul K, mul_one, val, ← smul_one_mul, map_mul f, Algebra.TensorProduct.one_def,
        smul_tmul', smul_eq_mul, mul_one, const, mono_eq]
      exact (commute_odd ..).left_comm _
  choose w act val using ex
  have n := Angles.Sheaf.rank_eq (fun _ : ι => ρ p) (fun _ : κ => ρ q) (w := .of fun i j => w _ (h i j)) (fun _ _ => act ..) real
  rw [← rank_map_matrix] at n
  refine (rank_ofMatrix (((s.lines R).rankFn θ).comap (Up R r)) h).trans (.trans ?_ (n.trans (by push_cast; congr 2; ext; exact val ..)))
  rw [← RankFn.comp_iso _ _ (biproduct.mapIso fun _ => lineIso R r _ _ hq).inv, ← RankFn.iso_comp _ (biproduct.mapIso fun _ => lineIso R r _ _ hp).hom]
  exact congrArg (((s.lines R).rankFn θ).comap (Up R r)).r (biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ (by simp))

theorem exists_window (c : μ → ℕ) (top : ℕ) : ∃ N : Graded R r, Module.Projective R N.V ∧ (∀ a, Module.Finite R (N.P.deg a)) ∧ (∀ a < 0, N.P.deg a = ⊥) ∧
    ∀ e, ∃ (x : _) (j : N.V →ₛₗ[(even e : R →+* R)] N.V), Lifts (odd e) N x j ∧ ∀ {a b : ℤ}, a ∈ Set.Icc 1 ↑top → b ∈ Set.Icc 1 ↑top →
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ _) (h : (toric R r).Maps a b m),
        (gauge R s θ fun i : μ × Fin 2 => c i.1).r (arrow (ofMatrix m h)) = rdim R ((rows ι (x.deg (a - 1))).map (x.mat m)) := by
  obtain ⟨L, le⟩ := Finite.exists_le c
  obtain ⟨n, v, x, win, rank⟩ := exists_arrows R start mid (L + top + 1)
  let u (a : ℤ) (i : (μ × Fin 2) × Fin n) := if 0 ≤ a then v (c i.1.1 + a.toNat) else 0
  let N : Graded R r := ⟨⟨fun a => .pi .univ fun i => R ∙ u a i, fun j => (LinearMap.mulRight R (x j)).compLeft _, fun j a w m i t => by
    obtain ⟨y, e⟩ := mem_span_singleton.1 (m i t)
    by_cases l : 0 ≤ a
    · exact mem_span_singleton.2 ⟨y * x j, by simp [← e, u, l, show 0 ≤ a + 1 by omega, Int.toNat_add, mul_assoc, win.next (c i.1.1 + a.toNat), ← add_assoc]⟩
    · simp [← e, u, l], fun i j => LinearMap.ext fun _ => funext fun _ => (win.commute j i).right_comm _⟩⟩
  refine ⟨N, inferInstanceAs (Module.Projective R (_ → R)), fun _ => finite_rows _, fun a l => by simp [N, u, l.not_ge], fun e => ?_⟩
  have fin (a) : Module.Finite R (N.P.deg a) := finite_rows _
  obtain ⟨y, h⟩ := exists_lifts (M := N) (fun a b => (commute_odd e b a).symm) ((IsInduced.self (even e : R →+* R)).each _)
  obtain ⟨f, const, coord⟩ := exists_toric (odd e) (even e <| x ·) (fun i j => (win.commute i j).map _) fun _ _ => commute_odd ..
  have act p : y.act (.op p) = (LinearMap.mulRight R (f p)).compLeft _ := by
    induction p using toric_induction with
    | const c => exact h.induced.hom_ext fun w => (h.const c w).trans (funext fun i => const c ▸ commute_odd ..)
    | add _ _ p q => rw [MulOpposite.op_add, map_add, p, q, map_add]; exact LinearMap.ext fun _ => funext fun _ => (mul_add ..).symm
    | mul _ j p =>
      rw [MulOpposite.op_mul, map_mul, p, map_mul, h.induced.hom_ext (f := y.act _) (g := (LinearMap.mulRight R (even e (x j))).compLeft _)
        fun w => (h.axis j w).trans (funext fun _ => map_mul (even e) ..), ← coord]
      exact LinearMap.ext fun _ => funext fun _ => mul_assoc ..
  refine ⟨y, _, h, fun {a b} ⟨_, _⟩ ⟨_, _⟩ ι κ _ _ m k => ?_⟩
  let sw (ι) := flipRows R R ((μ × Fin 2) × Fin n) ι
  have : (rows ι (y.deg (a - 1))).map (y.mat m) = (Submodule.pi .univ fun i => (m.map (even e (u (a - 1) i) * f ·)).vecMulLinear.range).map (sw κ).toLinearMap := by
    have this (i) : rise (even e : R →+* R).toSemilinearMap (R ∙ u (a - 1) i) = R ∙ even e (u (a - 1) i) := Ideal.map_span (even e) _ |>.trans (by simp)
    rw [h.deg, rise_pi]
    simp only [this]
    refine le_antisymm (map_le_iff_le_comap.2 fun w n => ?_) (map_le_iff_le_comap.2 fun w n => ?_)
    · choose z e using fun i p => mem_span_singleton.1 (n p trivial i trivial)
      exact ⟨_, fun i _ => ⟨z i, rfl⟩, funext₂ fun p i => by simp [sw, Probe.mat_apply, act, Matrix.vecMul, dotProduct, ← e, mul_assoc, N, Function.swap]⟩
    · choose z k using fun i => n i trivial
      exact ⟨fun p i => _, fun p _ i _ => mem_span_singleton.2 ⟨z i p, rfl⟩, funext₂ fun p i => by simp [sw, Probe.mat_apply, act, Matrix.vecMul, dotProduct, ← k, mul_assoc, N, Function.swap]⟩
  rw [this, Marked.realDim_map_eq₂ fun _ _ => (sw κ).map_eq_zero_iff.1, Marked.rdim_submodule_pi_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => (rank_twist_matrix (((s.lines R).rankFn θ).comap (Up R r)) k (c i.1)).trans ?_
  have := le i.1
  refine (rank e f const coord ⟨c i.1 + (a - 1).toNat, by omega⟩ ⟨c i.1 + (b - 1).toNat, by omega⟩ (by dsimp; omega) (by dsimp; omega) m _).trans ?_
  change _ = ∑ j, mrank _
  simp [u, *]

end GaussianVarieties.Heart
