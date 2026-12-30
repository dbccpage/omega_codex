import Gln.GaussianModel.Varieties.Fibre.Value.IntersectionNumbers
import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.GenericBasis
import Gln.GaussianModel.Cohomology.Field.HardClosedExistence

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset Contract GaussianCohomology GaussianFoundations.Laurent ClassSpace Jets

variable {P : Factor} {m p j : ℕ} [Fact p.Prime]

section
variable (Y : Variety (ZMod p)) [e : Embedded Y (P.power m)] [Y.IsSmooth]

theorem dim_power : (P.power m).dim = m * P.d := by simp [Blocks.dim]

set_option maxHeartbeats 400000 in
theorem exists_finrank_graph (pure : Y.PureDim (m * P.d)) (pos : j ≠ 0) : ∃ s : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t h,
    (p ^ j) ^ (m * P.d) * finrank (ZMod p) ↥((Y.prod Y).deg (e.unit fun _ => n - s, h) ⊓ (e.graph 1 1 ^ t).restrictScalars (ZMod p)) ≤
      finrank (ZMod p) ↥((Y.prod Y).deg (e.unit fun _ => n * p ^ j, h) ⊓ (e.graph (p ^ j) 1 ^ t).restrictScalars (ZMod p)) := by
  have F := isFrobenius e pos
  have B := F.bundleOfRank pure
  have := B.finite
  obtain ⟨⟨c, o, cover⟩, g, good⟩ := e.exists_cover, e.exists_goodFrom ((e.frob p j).push Y.O)
  obtain ⟨s, l⟩ := Finite.exists_le (g + c)
  obtain ⟨_, π, onto, -⟩ := cover _ (e.unit (fun _ => s) - e.unit c) (good.up (e.sub_mem_cone (w := fun _ => s) l) (by rw [e.unit_plus]; abel))
  obtain ⟨v, ind⟩ := exists_independent (N := (e.frob p j).push Y.O) .of_finite (g := e.unit fun _ => s) (good.at (e.sub_mem_cone (le_self_add.trans l))) (null_of_cover π (by abel) (e.surjOn_of_cone π onto)) (B.rank ·)
  refine ⟨s, eventually_atTop.2 ⟨s + s, fun n big t h => ?_⟩⟩
  let Φ := (e.frob p j).prodMap (.id Y)
  have fst (a) : Φ.ring ((Y.fst Y).ring a) = (Y.fst Y).ring ((e.frob p j).ring a) := pair_fst ..
  have snd (a) : Φ.ring ((Y.snd Y).ring a) = (Y.snd Y).ring a := pair_snd ..
  have map : (e.graph 1 1 ^ t).map Φ.ring = e.graph (p ^ j) 1 ^ t := by
    rw [Ideal.map_pow, Embedded.graph, Ideal.map_span, ← Set.range_comp]
    congr 3; funext _; simp only [comp_apply, Embedded.equation, pow_one, map_sub, map_mul, fst, snd, e.frob_system, map_pow]
  set V := (Y.prod Y).deg (e.unit fun _ => n - s, h) ⊓ (e.graph 1 1 ^ t).restrictScalars (ZMod p)
  let f : (Fin ((p ^ j) ^ (m * P.d)) → V) →ₗ[ZMod p] (Y.prod Y).A :=
    ∑ i, .mulLeft _ ((Y.fst Y).ring ((e.frob p j).fromPush Y.O (v i))) ∘ₗ Φ.alg.toLinearMap ∘ₗ V.subtype ∘ₗ .proj i
  have val (x) : f x = ∑ i, (Y.fst Y).ring ((e.frob p j).fromPush Y.O (v i)) * Φ.ring (x i) := LinearMap.sum_apply ..
  refine le_trans (by simp [finrank_pi_fintype]) <| (f.codRestrict _ fun x => ?_).finrank_le_finrank_of_injective <| (injective_iff_map_eq_zero _).2 fun x z => ?_
  · refine val x ▸ sum_mem fun i _ => ⟨(Y.prod Y).mul_mem ((Y.fst Y).map_mem ((e.frob p j).fromPush_mem (v i).2)) (Φ.map_mem (x i).2.1) (Prod.ext ?_ ?_),
      Ideal.mul_mem_left _ _ (map.le (Ideal.mem_map_of_mem _ (x i).2.2))⟩
    · change (e.frob p j).deg _ + ((e.frob p j).deg (e.unit fun _ => n - s) + 0) = e.unit _
      rw [add_zero, ← map_add, F.deg_eq, ← e.unit_plus, ← e.unit_times]
      exact congrArg _ (funext fun _ => (mul_comm ..).trans (congrArg (· * _) (show s + (n - s) = n by omega)))
    · exact (zero_add _).trans (zero_add h)
  replace z := (val x).symm.trans congr(($z).1)
  have (ψ a) (y : (Y.prod Y).A) : evalSnd ψ ((Y.fst Y).ring a * Φ.ring y) = (e.frob p j).ring (evalSnd (X := Y) ψ y) * a := y.inductionOn (fun b c => by
    rw [show b ⊗ₜ[ZMod p] c = (Y.snd Y).ring c * (Y.fst Y).ring b from Eq.trans (by simp) (Algebra.TensorProduct.tmul_mul_tmul (R := ZMod p) 1 b c 1).symm, map_mul Φ.ring, fst, snd, mul_left_comm, ← map_mul,
      evalSnd_mul, evalSnd_mul, ring_smul, smul_mul_assoc, mul_comm]) fun (b c : (Y.prod Y).A) x y => by simp only [Φ.ring.map_add b c, (evalSnd ψ).map_add b c, mul_add, map_add, x, y, add_mul]
  have (i : _) (ψ : Dual (ZMod p) Y.A) : evalSnd (X := Y) ψ (x i).1 = 0 := ind (fun k => evalSnd (X := Y) ψ (x k).1) ((e.frob p j).fromPush_injective _ F.deg_injective (by
    rw [map_sum, map_zero]
    refine .trans (sum_congr rfl fun i _ => ?_) ((map_sum ..).symm.trans (congr(evalSnd ψ $z).trans (map_zero _)))
    rw [this, LinearMap.map_smulₛₗ]; rfl)) i (e.unit fun _ => n - s)
      (o.at (e.sub_mem_cone fun k => by have := l k; dsimp at *; omega))
      (prod_induction (C := (evalSnd ψ · ∈ _)) (x i).2.1 (fun _ m b _ => Submodule.smul_mem _ (ψ b) m) fun _ _ a b => Set.mem_of_eq_of_mem (map_add ..) (add_mem a b))
  classical
  exact funext fun i => Subtype.ext <| (TensorProduct.equivFinsuppOfBasisRight (Free.chooseBasis (ZMod p) Y.A)).map_eq_zero_iff.1 <| Finsupp.ext fun _ =>
    (TensorProduct.equivFinsuppOfBasisRight_apply ..).trans (this i _)

end

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Algebra A (ZMod p)] [Ring Λ] [BigLength Λ] {G : Local A} {Q : G.Value Λ}
  (X : Variety A) [e : Embedded X (P.power m)] [base : Base X] {L : Layout ((P.power m).prod (P.power m)) G} {N : G.I → ℕ} {δ x : ℝ} {d : ℕ}
  (Y : Variety (ZMod p)) [e' : Embedded Y (P.power m)]

instance instRingHomSurjectiveZModAlgebraMap : RingHomSurjective (algebraMap A (ZMod p)) := ⟨ZMod.ringHom_surjective _⟩

theorem tendsto_choose {I : Type} {l : Filter I} {N t : I → ℕ} (big : Tendsto N l atTop) (h : Tendsto (fun i => (t i / N i : ℝ)) l (𝓝 x)) (d : ℕ) :
    Tendsto (fun i => ((t i).multichoose d / N i ^ d : ℝ)) l (𝓝 (x ^ d / d.factorial)) := by
  convert (tendsto_finsetProd (range d) fun k _ => h.add ((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).comp big)).div_const (d.factorial : ℝ) using 2 with i
  · simp only [comp_apply, ← add_div, prod_div_distrib, prod_const, card_range, ← Nat.cast_add, ← Nat.cast_prod, ← Nat.ascFactorial_eq_prod_range,
      Nat.ascFactorial_eq_factorial_mul_choose', Nat.multichoose_eq]
    push_cast; field_simp
  · simp

variable (hu : L.u = (N · • Sum.elim (fun _ => p ^ j) 1)) (big : Tendsto N G.filter atTop)
include hu big

theorem eventually_good (two : 2 ≤ d) (c) : ∀ᶠ i in G.filter, e'.two.GoodFrom (Y.prod Y).O (d • e'.two.unit (L.u i) - e'.two.unit c) ∧
    ∀ δ ≤ (1 : ℝ), e'.two.GoodFrom ((Y.prod Y).O.sub ((e.graph (p ^ j) 1 ^ ⌈δ * N i⌉₊).map (e.two.change e'.two).ring)) (d • e'.two.unit (L.u i) - e'.two.unit c) := by
  obtain ⟨⟨o, ho⟩, g, hg⟩ := e'.two.exists_goodFrom (Y.prod Y).O, e'.exists_good_graph (p ^ j) 1
  filter_upwards [eventually_all.2 fun k => big.eventually_ge_atTop (o k + g k + c k)] with i l
  have up {E v} (r : e'.two.GoodFrom E (e'.two.unit v)) (le : ∀ k, v k ≤ o k + g k + L.u i k) : e'.two.GoodFrom E (d • e'.two.unit (L.u i) - e'.two.unit c) := by
    refine r.up (e'.two.sub_mem_cone (v := v + c) (w := d • L.u i) fun k => ?_) (by rw [e'.two.unit_plus, e'.two.unit_times]; abel)
    have : N i ≤ L.u i k := Nat.le_of_dvd (L.pos i k) (hu ▸ dvd_mul_right ..)
    dsimp; nlinarith [le k, l k]
  refine ⟨up ho (by omega), fun δ le => ?_⟩
  convert! up (hg ⌈δ * N i⌉₊) fun k => add_le_add le_add_self (hu ▸ Nat.mul_le_mul_right _ (Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) le)))
  rw [Ideal.map_pow, e.map_graph]

variable (H : IsResidue (ZMod p) (p : A))
include H

theorem exists_tight (kill : ∀ h > (0 : ℝ), (action Q L.frame).Kills ((p : A) ^ ⌈h * N ·⌉₊)) : ∃ bad : Set ℝ, bad.Countable ∧ ∀ δ ∈ Set.Ioc 0 1 \ bad,
    ∃ x : ℕ → ℝ, ∀ d ≥ 2, Tight L Q (fun i => e.graph (p ^ j) 1 ^ ⌈δ * N i⌉₊) (Y.prod Y) p d (x d) := by
  let J (δ : ℝ) (i) := e.graph (p ^ j) 1 ^ ⌈δ * N i⌉₊
  choose f lim using fun (d : ℕ) δ => (action Q L.frame).exists_ratio (d := (finrank (ZMod p) <| reduced L (J δ) (Y.prod Y) d ·)) L.card_pos fun i =>
    map_part (L := L) (J := J δ) (Y := Y.prod Y) H d i ▸ (((bounded_forms L (X.prod X) d).choose_spec i).map inf_le_left (reduce _ (Y.prod Y))).2
  have anti (d) : Antitone (f d) := fun a b l => le_of_tendsto_of_tendsto' (lim d b) (lim d a) fun i => div_le_div_of_nonneg_right
    (Nat.cast_le.2 (Submodule.finrank_mono (inf_le_inf_left _ (Submodule.restrictScalars_mono _ (Ideal.map_mono (Ideal.pow_le_pow_right (by gcongr))))))) (Nat.cast_nonneg _)
  refine ⟨_, Set.countable_iUnion (anti · |>.countable_not_continuousAt), fun δ h => ⟨(f · δ), fun d two => ⟨lim d δ, fun y l => ?_⟩⟩⟩
  obtain ⟨a, lt, le, pos⟩ := (((show ContinuousAt (f d) δ from by_contra fun n => h.2 (Set.mem_iUnion.2 ⟨d, n⟩)).tendsto.eventually_le_const l).and (eventually_gt_nhds h.1.1)).exists_lt
  refine ⟨_, J a, kill ((δ - a) / 2) (by linarith), ⟨_, le, lim d a⟩, ?_⟩
  filter_upwards [eventually_good X Y hu big two 0, ((tendsto_natCast_atTop_atTop.comp big).const_mul_atTop (sub_pos.2 lt)).eventually_ge_atTop 4] with i good room f hf n small m
  have ⟨lci, near⟩ := localCompleteIntersection_graph (X := X) (σ := 1) e' (e'.frob_system p j)
  replace m := (H.reduces (X.prod X) e'.two).mem_pow_of_smul lci near (t := ⌈a * N i⌉₊) (j := n) (f := f) (g := 0) <| by
    rw [smul_zero, add_zero]
    refine Ideal.pow_le_pow_right (Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))) m
    dsimp at room; push_cast; linarith [Nat.lt_ceil.1 small, Nat.ceil_lt_add_one (mul_nonneg pos.le (N i).cast_nonneg)]
  replace hf : reduce _ (Y.prod Y) f ∈ (Y.prod Y).deg (d • e'.two.unit (L.u i)) := by
    simpa only [map_nsmul, Embedded.change_unit] using! (e.two.change e'.two).map_mem ((congr_fun (forms_nat L (X.prod X) d) i).le hf)
  have cone (g) : g - (g - e'.two.unit 0) ∈ e'.two.cone := (sub_sub_cancel g _).symm ▸ e'.two.unit_mem_cone 0
  exact ⟨hf, mem_of_locally (good.1.at (cone _)) ((good.2 a (lt.le.trans h.1.2)).at (cone _)) hf (by rwa [Ideal.map_pow])⟩

variable (one : moduleLength Λ Q = 1) (ne : j ≠ 0) {𝒩 : Ultrafilter ℕ} (lim : Tendsto N G.filter 𝒩)
include one ne lim

theorem exists_le_rlen_thickGraph (T : Tight L Q (fun i => e.graph (p ^ j) 1 ^ ⌈δ * N i⌉₊) (Y.prod Y) p d x) {δ' : ℝ} (above : δ ≤ δ') (le : δ' ≤ 1) {a} (wide : Wide X a) (l : a < d) : ∃ s : ℕ, ∀ y,
    Tendsto (fun n : ℕ => finrank A (((X.prod X).O.sub (e.graph 1 1 ^ ⌈δ' * n⌉₊)).deg (e.unit fun _ => d * n - s, e.unit fun _ => d * n)) / (n : ℝ) ^ (2 * (m * P.d))) 𝒩 (𝓝 y) →
      y ≤ x := by
  obtain ⟨_, pure⟩ := e'.smooth_of_jacobian fun i => (base.jacobian i).tower _
  obtain ⟨s, h⟩ := exists_finrank_graph Y (dim_power ▸ pure) ne
  refine ⟨s, fun y t => le_of_tendsto_of_tendsto (t.comp lim) T.ratio ?_⟩
  filter_upwards [(big.const_mul_atTop' (r := d) (by omega)).eventually h, big.eventually_gt_atTop s] with i h large
  let v : Fin m ⊕ Fin m → ℕ := Sum.elim (fun _ => d * N i - s) fun _ => d * N i
  have seq := wide.nice (t := ⌈δ' * N i⌉₊) (v := v) 1 (Nat.zero_lt_of_lt large) (Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) le))
    (Sum.rec (fun _ => Nat.le_sub_of_add_le (by nlinarith)) fun _ => Nat.mul_le_mul_right _ l.le)
  have eq := finrank_sub (Y.prod Y) H (e.graph 1 1 ^ ⌈δ' * N i⌉₊) v fun f m z => Ideal.Quotient.eq_zero_iff_mem.1 <|
    seq.right.flat (zero_mem _) ⟨f, (X.prod X).O.mem_of_eq m (zero_add _).symm, rfl⟩ H.ne (Ideal.Quotient.eq_zero_iff_mem.2 z)
  have deg : d • e'.two.unit (L.u i) = (e'.unit fun _ => d * N i * p ^ j, e'.unit fun _ => d * N i) := by
    rw [← e'.two.unit_times, hu]; exact Prod.ext (congrArg e'.unit (funext fun _ => (mul_assoc ..).symm)) (congrArg e'.unit (funext (by simp)))
  have : (0 : ℝ) < N i := mod_cast Nat.zero_lt_of_lt large
  have := NeZero.pos p
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (Nat.cast_le.2 ((h ⌈δ' * N i⌉₊ (e'.unit fun _ => d * N i)).trans <| Submodule.finrank_mono (t := reduced L _ (Y.prod Y) d i)
    (by rw [reduced, deg, Ideal.map_pow, e.map_graph]; exact inf_le_inf_left _ (Submodule.restrictScalars_mono _ (Ideal.pow_le_pow_right (by gcongr)))))) (Nat.cast_nonneg _))
  rw [Ideal.map_pow, e.map_graph] at eq
  erw [L.card, hu, comp_apply, eq]
  generalize hr : finrank A (((X.prod X).O.sub (e.graph 1 1 ^ ⌈δ' * N i⌉₊)).deg (e.two.unit v)) = r
  erw [hr]
  simp [Blocks.vol, mul_pow]; field_simp; ring

theorem jets_graph [NeZero m] {a b c₀} (T : Tight L Q (fun i => e.graph (p ^ j) 1 ^ ⌈δ * N i⌉₊) (Y.prod Y) p (b + a) x) (hδ : δ ∈ Set.Ioc 0 1) (two : 2 ≤ b) (pos : ∀ i, 0 < N i)
    (R : Roomy (X.prod X) a) (wide : Wide X c₀) (le : c₀ ≤ a) (gen : General A ((P.power m).prod (P.power m))) {w : List ℕ} (letters : ∀ d ∈ w, 2 * a ≤ d)
    (long : 2 * (m * P.d) < w.length) (σ) {c : ℝ} (hc : c ∈ Set.Ioc 0 1) :
    Finsupp.linearCombination ℝ (fun E => E.hilbert 𝒩 (Sum.elim (fun _ => p ^ j) 1) (b + a) - L.meet _ Q (times L Q (fun i => e.graph (p ^ j) 1 ^ ⌈δ * N i⌉₊) (b + a : ℕ)) (b + a) E)
      ((w.map (Ord.jet 𝒩 (Sum.elim (fun _ => p ^ j) 1))).prod (Ord.graph X σ 0 (.single c 1))) =
    c ^ (m * P.d) / (m * P.d).factorial * ((δ / p ^ j) ^ (m * P.d) / (m * P.d).factorial * (twisted (AlgebraicClosure (ZMod p)) P (p ^ j) σ).ncard) := by
  obtain ⟨_, pure⟩ := e'.smooth_of_jacobian fun i => (base.jacobian i).tower _
  rw [dim_power] at pure
  obtain ⟨K, _, _, -⟩ := exists_hard (AlgebraicClosure (ZMod p))
  let := Algebra.compHom K (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
  have : IsScalarTower (ZMod p) (AlgebraicClosure (ZMod p)) K := .of_algebraMap_eq' rfl
  have ps : ∀ k : Fin m ⊕ Fin m, 0 < Sum.elim (fun _ => p ^ j) 1 k := Sum.rec (fun _ => NeZero.pos (p ^ j)) fun _ => one_pos
  have inf (i) : ⨅ k, L.u i k = N i := hu ▸ le_antisymm ((ciInf_le' _ (.inr 0)).trans (mul_one _).le) (le_ciInf fun k => Nat.le_mul_of_pos_right _ (ps k))
  have room (i k) : c₀ * ⨅ k, L.u i k ≤ (a • L.u i) k := Nat.mul_le_mul le (ciInf_le' _ k)
  have jets {c : ℝ} (l : c ≤ 1) := tendsto_jets H K one T (fun c => (eventually_good X Y hu big two c).mono fun _ h => ⟨h.1, h.2 δ hδ.2⟩) hu lim pos ps R
    (fun i => wide.models (b := a) gen σ l 0 ((inf i).symm ▸ pos i) (room i) (by ext (_ | _) <;> simp)) letters ((dim_le_of_pure (pure.prod pure)).trans_lt (by omega))
  have ceil {c : ℝ} (h : 0 < c) := tendsto_choose big ((tendsto_nat_ceil_mul_div_atTop h.le).comp (tendsto_natCast_atTop_atTop.comp big)) (m * P.d)
  have rank := tendsto_finsetProd univ fun k _ => tendsto_choose (l := G.filter) (t := (L.u · k)) (N := (L.u · k)) (x := 1)
    (tendsto_atTop_mono (fun i => (inf i).ge.trans (ciInf_le' _ k)) big) (by simp [(L.pos _ k).ne']) P.d
  have := tendsto_nhds_unique ((jets zero_le_one).sub (jets hc.2)) <| ((((ceil hc.1).mul (rank.pow w.length)).mul ((ceil hδ.1).div_const ((p ^ j) ^ (m * P.d)))).mul_const
      ((twisted (AlgebraicClosure (ZMod p)) P (p ^ j) σ).ncard : ℝ)).congr fun i => by
    have sum (t D : ℕ) (p : 0 < t) : ∑ n ∈ range t, D.multichoose n = t.multichoose D := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one.2 p
      rw [Nat.sum_range_multichoose, Nat.multichoose_eq]; congr 1; omega
    have inv (k a) : (e'.permute σ⁻¹).ring ((e'.system (σ k)).val a) = (e'.system k).val a ^ 1 := by
      rw [e'.permute_system, pow_one]; exact congrArg (fun i => (e'.system i).val a) (σ.symm_apply_apply k)
    have carried {q σ} {Φ : Map Y Y} [Φ.Linear] (h : ∀ i j, Φ.ring ((e'.system (σ i)).val j) = (e'.system i).val j ^ q) (t : ℕ) :
        Carried ((Map.id Y).pair Φ) (ord K ((Y.prod Y).O.quot ((e.graph q σ ^ t).map (e.two.change e'.two).ring))) (∑ n ∈ range t, (m * P.d).multichoose n : ℕ) := by
      convert! carried_pow K (pure.prod pure) pure (e'.graph_le h) (fun x _ => e'.exists_mul_mem_graph h x) t
      rw [Ideal.map_pow, e.map_graph]
    let ℓ (M) := twist (b • e'.two.unit (L.u i)) (ord K ((e.two.change e'.two).pull ((jetsOf _ (L.u i) a w).obj M))) ⬝
      ord K ((Y.prod Y).O.quot ((e.graph (p ^ j) 1 ^ ⌈δ * N i⌉₊).map (e.two.change e'.two).ring))
    have (t t' : ℕ) (z : t = t') (l : t ≤ ⨅ k, L.u i k) : ℓ (((X.prod X).O.sub (e.graph 1 σ ^ t)).twist (e.two.unit (a • L.u i))) = ℓ ((X.prod X).O.twist (e.two.unit (a • L.u i))) -
        (∑ n ∈ range t', (m * P.d).multichoose n : ℕ) * Size.rank ⟨L.u i, _, L.pos i, le_rfl⟩ ^ w.length * (∑ n ∈ range ⌈δ * N i⌉₊, (m * P.d).multichoose n : ℕ) *
          (twisted (AlgebraicClosure (ZMod p)) P (p ^ j) σ).ncard := by
      subst z
      have s := wide.nice σ ((inf i).symm ▸ pos i) l (room i)
      obtain ⟨-, ⟨_, -, -⟩, right, _, _, x⟩ := (R.jets (L.pos i) letters).seq s
      rw [← Carried.dot e' _ ne pure ((R.carried (K := K) H (L.pos i) s.right (by
        rw [ord_congr (Map.pullTwist ..), ← twist_ord, ord_congr (pullQuot _ rfl)]; exact (carried inv t).twist _) letters).twist (b • e'.two.unit (L.u i)))
        (carried (σ := 1) (e'.frob_system p j) _)]
      simp only [ℓ, (H.reduces _ e'.two).ord_add K x.out x.zero (right.clean _ H) .of_finite, map_add, add_apply, add_sub_cancel_right]
    refine .trans ?_ congr($((this _ 0 (by simp) (by simp)).symm) / _ - $((this _ ⌈c * N i⌉₊ (by rw [inf]) (Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) hc.2))).symm) / _)
    have n : (0 : ℝ) < N i := mod_cast pos i
    have := NeZero.pos p
    simp only [sum _ _ (Nat.ceil_pos.2 (mul_pos hc.1 n)), sum _ _ (Nat.ceil_pos.2 (mul_pos hδ.1 n))]
    rw [prod_div_distrib, ← Nat.cast_prod,
      show ∏ k, (L.u i k).multichoose P.d = Size.rank ⟨L.u i, _, L.pos i, le_rfl⟩ from prod_congr rfl fun k _ => by rw [Nat.multichoose_eq, Nat.sub_add_comm (L.pos i k)]; cases k <;> rfl]
    obtain ⟨r, z⟩ : ∃ r, Size.rank ⟨L.u i, _, L.pos i, le_rfl⟩ = r := ⟨_, rfl⟩
    simp only [z]
    simp [hu, Blocks.vol, Ord.ideal, mul_pow, div_pow]; field_simp; ring
  rw [← sub_div, div_eq_iff (by positivity)] at this
  simp only [Ord.graph, Finsupp.linearCombination_single, one_smul, map_sub, this]
  simp [div_pow]; field_simp

end GaussianVarieties.Fibre
