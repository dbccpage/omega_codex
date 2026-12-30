import Gln.GaussianModel.SteinbergForms.Deformation.Kernel.HasseJets
import Gln.GaussianModel.SteinbergForms.Deformation.Chow.VertexRestriction

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam IsUltrametricDist
open SteinbergRankThree (AdicField Bop monomialAt)
open SteinbergForms.Lam.Lists (staircaseJets orders)
open MvPowerSeries (coeff)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {x T : Width} {y z : Hs₂} {Z : Set LeafGroup} {i : σ} {𝕜 : Coef} {f : Hs₂ → Cl}
  {b : ℝ≥0} {t : ℝ} {N : ℕ}

theorem mem_box {d} : d ∈ staircaseJets m {T} i ↔ ∀ j, orders d j < expo (T j) i := by simp only [Lam.Lists.mem_staircaseJets, Finset.mem_singleton, exists_eq_left]

theorem orders_eq (d : Var Hs₂ →₀ ℕ) (j) : orders d j = ∑ v, d ⟨j, v⟩ := Finsupp.degree_eq_sum _

theorem degree_eq_orders (d : Var Hs₂ →₀ ℕ) : d.degree = ∑ j, orders d j := by simp only [orders_eq]; exact d.degree_eq_sum.trans (Fintype.sum_sigma _)

theorem isLowerSet_box (T) (i : σ) : IsLowerSet (staircaseJets m {T} i : Set (Var Hs₂ →₀ ℕ)) := fun d e l h =>
  mem_box.2 fun j => (mem_box.1 h j).trans_le' (by simp only [orders_eq]; exact Finset.sum_le_sum fun _ _ => l _)

theorem eventually_short (T : Width) : ∀ᶠ N in atTop, Short N (staircaseJets (σ := σ) m {T}) := by
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_gt_atTop (T j * 2)] with N p l
  refine (eventually_all.2 fun j => eventually_exponent_lt_mul (t := N / 2) (by positivity) ((lt_div_iff₀ two_pos).2 (l j))).mono fun i h d m => ?_
  have := fun j => (Nat.cast_lt.2 (mem_box.1 m j)).trans (h j)
  rw [degree_eq_orders, Fin.sum_univ_two]; rify; linarith [this 0, this 1]

theorem Tiny.subst {g : Fin 2 → Hs m → Cl} {k : LocalGL₂} {c : Fin 2 → ℝ≥0} (h : Tiny (staircaseJets m {T} i) (k • z) b f) (hz : z ∈ region Hs₂ 3) (a : IsFn 𝕜 f)
    (fn : ∀ j, IsFn ⊥ (g j)) (one : 1 ≤ c) (l : ∀ j, ∀ w ∈ disc (z j) ((ℓ : ℝ≥0)⁻¹ ^ 4), ‖g j w‖₊ ≤ c j ∧ k j • w ∈ disc (k j • z j) (c j * (ℓ : ℝ≥0)⁻¹ ^ 4)) :
    Tiny (staircaseJets m {T} i) z (b * ∏ j, c j ^ (expo (x j) i + expo (T j) i)) fun w => power x g i w * f (k • w) := fun d hd => by
  obtain ⟨𝕜', ge, has⟩ := ((eventually_ge_atTop 𝕜).and (eventually_all.2 fun j => Coef.eventually_has (k j • z j))).exists
  have G (j) := ((fn j).mono (bot_le (a := 𝕜'))).pow (expo (x j) i)
  have Φ (j) := Hs.isFn_smul (𝕜 := 𝕜') isFn_id (k j)
  erw [hasse, Lam.Lists.coeff_subst (a.mono ge) (IsFn.prod (s := .univ) fun j _ => (G j).comp (isFn_apply j)) (Lam.isFn_pair_smul isFn_id k), Finset.sum_mul]
  refine nnnorm_sum_le_of_forall_le fun ⟨e, _⟩ _ => ?_
  erw [Lam.Lists.entry_pi G Φ]
  by_cases! o : ∃ j, orders d j < orders e j
  · obtain ⟨j, o⟩ := o
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (Lam.Lists.entry_eq_zero (G j) (Φ j) o)]; simp
  replace o (j) := (o j).trans_lt (mem_box.1 hd j)
  have cauchy (j) := (((G j).mul ((isFn_monomial (has j) (e.split j)).comp (Φ j))).cauchy (B := ((ℓ : ℝ≥0)⁻¹ ^ 4) ^ orders e j * c j ^ (expo (x j) i + expo (T j) i))
    (inv_pow_mul_height_lt (mem_region_pi.1 hz j) (lt_add_one 3))).1 (fun w m => by
      simp only [nnnorm_mul, nnnorm_pow, monomialAt, nnnorm_prod]
      grw [(l j w m).1, (l j w m).2 _, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, pow_add, ← pow_le_pow_right' (one j) (o j).le]
      exact le_of_eq (by unfold orders; ring)) (d.split j)
  grw [← h e (mem_box.2 o), nnnorm_hasse, mul_assoc, mul_assoc, nnnorm_mul]; gcongr
  simp only [nnnorm_mul, nnnorm_pow, nnnorm_prod, nnnorm_ell, degree_eq_orders, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun j _ => cauchy j

theorem slash_eq (k : GL (Fin n) ℚ_[ℓ]) (e) (f : Hs m → Cl) (z) : Lam.slash e k f z = Lam.slash e k 1 z * f (k • z) := by simp [Lam.slash]

theorem isFn_view (h : IsFn 𝕜 f) (x k) (i : σ) : IsFn 𝕜 (view x k i f) := .mul (.prod fun j _ =>
  (((IsFn.div (by simp only [Pi.one_def]; is_fn) polar.isInv).mono bot_le).comp (g := fun z => Lam.slash _ (k j) 1 z / _) (isFn_apply j)).pow _) (h.comp (Lam.isFn_pair_smul isFn_id k))

theorem isFn_viewInv (h : IsFn 𝕜 f) (x k) (i : σ) : IsFn 𝕜 (viewInv x k i f) :=
  .mul (.prod fun j _ => (((isFn_slash_spike _).mono bot_le).comp (isFn_apply j)).pow _) (h.comp (Lam.isFn_pair_smul isFn_id _))

theorem eventually_nnnorm_view (x : Width) : ∀ᶠ i : σ in σ.𝒰, ∀ g k f z,
    ‖view x k i f z‖₊ = ‖f (k • z)‖₊ / Lam.metric ((Lam.peakDeg m : ℝ) • x) i g (k • z) * ∏ j, pole (z j) ^ expo (x j) i :=
  (eventually_all.2 fun j => eventually_exponent_nat_mul (Lam.peakDeg m) (x j)).mono fun i e g k f z => by
    simp only [view, power, Lam.metric, Pi.smul_apply, smul_eq_mul, e, Fin.prod_univ_two, nnnorm_mul, nnnorm_pow, nnnorm_div, Lam.nnnorm_slash, pole, pow_mul,
      Pi.smul_apply', Pi.one_apply, nnnorm_one, mul_pow, div_pow, one_pow]
    ring

theorem view_mul (x) (h k : LocalGL₂) (i : σ) (f) :
    view x (h * k) i f = fun w => power x (fun j z => Lam.slash (Lam.peakDeg m) (k j) Lam.standardVertexPeak z / Lam.standardVertexPeak z) i w * view x h i f (k • w) := funext fun w => by
  simp only [view, power, mul_smul, ← mul_assoc, ← Finset.prod_mul_distrib, ← mul_pow]; congr! 3 with j
  have := polar.ne_zero (k j • w j)
  rw [Pi.mul_apply, Lam.slash_mul, slash_eq, slash_eq _ _ Lam.standardVertexPeak, Pi.smul_apply']; field_simp

def Stretches (c : ℕ) (k : GL (Fin n) ℚ_[ℓ]) (z : Hs m) : Prop :=
  ∀ w ∈ disc z ((ℓ : ℝ≥0)⁻¹ ^ 4), pole w ≤ ℓ ^ c * pole (k • w) ∧ k • w ∈ disc (k • z) (ℓ ^ c * (ℓ : ℝ≥0)⁻¹ ^ 4)

theorem stretches_one (z : Hs m) : Stretches 0 1 z := fun w h => by simpa using h

theorem smul_mem_of_disc {k : GL (Fin n) ℚ_[ℓ]} {z w : Hs m} {R} (a : z ∈ region _ 3) (b : k • z ∈ region _ R) (d : w ∈ disc z ((ℓ : ℝ≥0)⁻¹ ^ 4)) : k • w ∈ region _ R :=
  (Lam.mem_region_congr ((Lam.spread_smul ..).trans (spread_of_mem_disc (y := fun _ => w) (z := fun _ => z)
    (inv_pow_mul_height_lt (mem_region_pi.2 fun _ => a) (lt_add_one 3)) (fun v => d v.2) 0))).2 b

theorem stretches_vertex {k : GL (Fin n) ℚ_[ℓ]} {z : Hs m} (a : z ∈ region _ 0) (b : k • z ∈ region _ 0) : Stretches 0 k z := fun w d => by
  have l := inv_pow_mul_height_lt a four_pos
  refine ⟨by simpa [polar.one _ (disc_subset_region a l d)] using polar.one_le _, fun v => ?_⟩
  have t : (fun w : Hs m => coord (k • w) v) ∈ Tame _ := Tame.of_le_one (𝕜 := ⊥) a ((isFn_coord v).comp (Hs.isFn_smul isFn_id k)) fun w h =>
    (Tame.le_one (Tame.coord v) ((Lam.smul_mem_region_zero h).2 ((Lam.smul_mem_region_zero a).1 b)) :)
  have u := sub_mem t (Tame.const (Tame.le_one t a))
  refine (u.1.choose_spec.cauchy l).2 (fun e => ?_) w d
  obtain rfl | o := eq_or_ne e 0
  · simp [u.1.choose_spec.constantCoeff_taylor, -Pi.sub_apply]; simp
  · grw [Tame.coeff_le u a, pow_zero, pow_le_of_le_one zero_le (by simpa [height_eq_one a] using l.le) (mt e.degree_eq_zero_iff.1 o)]

theorem exists_inv_spike_le (R) : ∃ B, ∀ z ∈ region (Hs m) R, ‖(Lam.standardVertexPeak z)⁻¹‖₊ ≤ B := (IsFn.exists_bound polar.isInv).elim fun _ h => ⟨_, h R⟩

theorem exists_stretches : ∃ c, ∀ k : GL (Fin n) ℚ_[ℓ], ∀ z ∈ region (Hs m) 3, k • z ∈ region _ 3 → Stretches c k z := by
  obtain ⟨B, h⟩ := exists_inv_spike_le 3
  obtain ⟨c, l⟩ := pow_unbounded_of_one_lt ((((ℓ : ℝ≥0) ^ 3) ^ n) ^ Lam.peakDeg m * B ⊔ ℓ ^ 3 / (ℓ : ℝ≥0)⁻¹ ^ 4) one_lt_ell
  replace l := sup_le_iff.1 l.le
  refine ⟨c, fun k z a b w d => ⟨?_, fun v => ?_⟩⟩
  · have m := disc_subset_region a (inv_pow_mul_height_lt a (lt_add_one 3)) d
    grw [← polar.one_le (k • w), mul_one, ← l.1, pole, Lam.canon_le, mem_region_iff_height.1 m, ← h w m]; simp [div_eq_mul_inv]
  · grw [← l.2, div_mul_cancel₀ _ (by have := one_pos.trans one_lt_ell; positivity), sub_eq_add_neg, nnnorm_add_le_max, nnnorm_neg]
    exact max_le ((smul_mem_of_disc a b d).1 v) (b.1 v)

variable {L : Label K Hs₂ Γ LeafGroup} {s : L.Fun} {h k : LocalGL₂}

theorem Small.frame {c : Fin 2 → ℕ} (sm : Small L.toJets N (staircaseJets m {T}) (k • z) t (L.app (view x h) s)) (sh : Short N (staircaseJets (σ := σ) m {T}))
    (a : z ∈ region Hs₂ 3) (b : k • z ∈ region Hs₂ 3) (p : x.Pos) (q : T.Pos) (l : ∀ j, Stretches (c j) (k j) (z j)) :
    Small L.toJets N (staircaseJets m {T}) z (t + ∑ j, c j * (2 * x j + 2 * T j)) (L.app (view x (h * k)) s) := (sm.among (isOper_view ..) b sh).small (isOper_view ..) a <| by
  have le {x : Width} (p : x.Pos) := eventually_all.2 fun j => pow_exponent_le_size (σ := σ) (mul_pos two_pos (p j)) (lt_two_mul_self (p j))
  filter_upwards [le p, le q] with i p q 𝕜 f fn tiny d m
  rw [view_mul]
  refine (Tiny.subst (c := fun j => ℓ ^ c j) tiny a (isFn_view fn x h i) (fun j => (isFn_slash_spike _).div polar.isInv) (fun _ => one_le_pow₀ one_lt_ell.le)
    (fun j w m => (l j w m).imp_left fun l => ?_) d m).trans ?_
  · refine le_of_eq_of_le ?_ (NNReal.div_le_of_le_mul l)
    rw [nnnorm_div, Lam.nnnorm_slash, pole, pole, div_eq_inv_mul _ (_ / _), inv_div, mul_div_assoc]
  · simp only [size_add, size_sum, ← size_pow]; refine mul_le_mul' le_rfl (Finset.prod_le_prod fun j _ => ?_)
    grw [pow_right_comm, pow_add, p, q]

theorem Small.move (sm : Small L.toJets N (staircaseJets m {T}) z t (L.app (view x h) (L.only Z s))) (sh : Short N (staircaseJets (σ := σ) m {T})) (a : z ∈ region Hs₂ 3)
    (sec : s ∈ L.sections (Lam.canonical ((Lam.peakDeg m : ℝ) • x))) (hZ : MeasurableSet Z) (win : Z ⊆ L.window) (γ : Γ) :
    Small L.toJets N (staircaseJets m {T}) z t (L.app (view x (unitMat γ.1 * h)) (L.only (γ • Z) s)) := by
  set j := Lam.canonical (σ := σ) ((Lam.peakDeg m : ℝ) • x)
  obtain ⟨R, maps⟩ := (Lam.isFn_pair_smul (𝕜 := ⊥) isFn_id h).exists_mapsTo 3
  rw [← Label.act_only_of_mem sec γ hZ win, Label.act, Module.End.mul_apply, ← Module.End.mul_apply, Jets.mul, ← Jets.app_comp (isOper_view ..) (j.isMult γ).isOper]
  refine ((sm.among (isOper_view ..) a sh).push (Λ' := fun i => {f | Tiny (staircaseJets m {T} i) z (size t i) (view x (unitMat γ.1 * h) i (j γ i * f))}) γ R ?_).small
    ((isOper_view ..).comp (j.isMult γ).isOper) a (.of_forall fun _ _ _ _ => id)
  obtain ⟨𝕜₀, lin⟩ := (j.isMult γ).isOper.linear
  filter_upwards [lin, Lam.keeps_metric ((Lam.peakDeg m : ℝ) • x) γ, eventually_nnnorm_view x] with i lin keeps norm 𝕜 f fn tiny g int
  have fj : IsFn (𝕜₀ ⊔ 𝕜) (j γ i) := by simpa [Pi.mul_def] using (lin (𝕜₀ ⊔ 𝕜) le_sup_left).isFn isFn_one
  have H {𝕜} := Lam.isFn_pair_smul (𝕜 := 𝕜) isFn_id h
  have e (w) : view x h i 1 w * viewInv x h i 1 (h • w) = 1 := by simpa [viewInv, mul_comm] using congrFun (viewInv_view x h i 1) (h • w)
  refine Eq.subst (motive := Tiny _ z _) (funext fun w => .trans ?_ (mul_one _)) <| Tiny.mul tiny a (isLowerSet_box ..) (isFn_view (fn.mono le_sup_right) x h i)
    (((isFn_view fj x (unitMat γ.1 * h) i).mul ((isFn_viewInv (f := 1) isFn_one x h i).comp H)).mul ((int.1.mono bot_le).comp H)) fun w m => ?_
  · rw [← e w]; simp only [view, Pi.mul_apply, Pi.one_apply, mul_smul, ← Lam.smul_eq_unitMat, inv_smul_smul]; ring
  rw [nnnorm_mul]; refine mul_le_one' (le_of_eq (.trans ?_ ((congrArg _ (e w)).trans nnnorm_one))) (int.2 _ (maps m))
  rw [nnnorm_mul, nnnorm_mul, norm 1, norm (γ⁻¹ • 1), ← keeps, mul_smul, ← Lam.smul_eq_unitMat, inv_smul_smul,
    div_mul_cancel_left₀ (left_ne_zero_of_mul ((keeps 1 _).trans_ne (Finset.prod_pos fun _ _ => pow_pos (Lam.canon_pos _) _).ne'))]
  simp

theorem Small.slow {η θ : ℝ} (sm : Small L.toJets N (staircaseJets m {(1 + 2 * η) • T}) z (-θ) s) (sh : Short N (staircaseJets (σ := σ) m {(1 + 2 * η) • T})) (b : L.Bdd 4 0 s)
    (hz : z ∈ region Hs₂ 3) (hy : y ∈ region Hs₂ 3) (p : T.Pos) (e : 0 < η) (q : 0 ≤ θ)
    (l : ∀ v : Var Hs₂, ‖coord y v - coord z v‖₊ ≤ ℓ ^ (-(θ / (η * T v.1))) * (ℓ : ℝ≥0)⁻¹ ^ 5) {N'} :
    Small L.toJets N' (staircaseJets m {T}) y (-θ) s := sm.of_bdd b hz hy sh <| by
  have one (j) : (ℓ : ℝ≥0) ^ (-(θ / (η * T j))) ≤ 1 := NNReal.rpow_le_one_of_one_le_of_nonpos one_lt_ell.le (neg_nonpos.2 (by have := p j; positivity))
  filter_upwards [eventually_all.2 fun j => scaledExponent_add (p j).le (mul_pos two_pos (mul_pos e (p j))).le,
    eventually_all.2 fun j => eventually_mul_lt_exponent (lt_two_mul_self (mul_pos e (p j)))] with i add big 𝕜 f h tiny d m
  rw [hasse, ← ((SteinbergRankThree.Hermite.hasSum_coeff (B := 1) h.1 h.2 hz (fun v => (l v).trans (mul_le_of_le_one_left' (one _))) d).mul_right _).tsum_eq]
  refine nnnorm_tsum_le_of_forall_le fun a => ?_
  rw [SteinbergRankThree.Hermite.coeff_monomialAt]
  by_cases! o : ∃ v, a v < d v
  · obtain ⟨v, o⟩ := o
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Nat.choose_eq_zero_of_lt o])]; simp
  obtain ⟨a, rfl⟩ := exists_add_of_le (show d ≤ a from o)
  trans ‖hasse (d + a) f z‖₊ * ∏ v : Var Hs₂, ((ℓ : ℝ≥0) ^ (-(θ / (η * T v.1)))) ^ a v
  · simp only [nnnorm_hasse, nnnorm_mul, nnnorm_prod, nnnorm_pow, nnnorm_ell, Finsupp.add_apply, add_tsub_cancel_left]
    grw [nnnorm_natCast_le_one, l, pow_le_pow_right_of_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) (by simp : 4 ≤ 5)]
    simp only [mul_one, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, map_add]; exact le_of_eq (by ring)
  by_cases o : d + a ∈ staircaseJets SteinbergForms.m {(1 + 2 * η) • T} i
  · exact mul_le_of_le_of_le_one (tiny _ o) (Finset.prod_le_one fun _ _ => pow_le_one' (one _) _)
  obtain ⟨j, o⟩ := not_forall.1 (mt mem_box.2 o)
  have deep : expo (2 * (η * T j)) i ≤ orders a j := by
    have := mem_box.1 m j
    simp only [Pi.smul_apply, smul_eq_mul, one_add_mul, mul_assoc, add, orders_eq] at o this ⊢
    erw [Finset.sum_add_distrib] at o; omega
  refine mul_le_of_le_one_of_le (hasse_le hz h _) ((Fintype.prod_sigma _).trans_le ?_)
  simp only [Finset.prod_pow_eq_pow_sum, ← orders_eq]
  grw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Finset.prod_le_one fun _ _ => pow_le_one' (one _) _, mul_one, ← NNReal.rpow_mul_natCast]
  refine NNReal.rpow_le_rpow_of_exponent_le one_lt_ell.le ?_
  have := p j
  grw [neg_mul, ← deep, ← big]; exact le_of_eq (by field_simp)

theorem exists_bdd_view (p : x.Pos) (s : L.Fun) (R) : ∃ t, ∀ h : LocalGL₂, Set.MapsTo (h • ·) (region Hs₂ 6) (region Hs₂ R) → L.Bdd 6 t (L.app (view x h) s) := by
  obtain ⟨t, b⟩ := s.exists_bdd (R + 1)
  obtain ⟨B, l⟩ := exists_inv_spike_le 6
  obtain ⟨C, -, c⟩ := exists_pow_exponent_le_size_mul (σ := σ) ((((ℓ : ℝ≥0) ^ R) ^ n) ^ Lam.peakDeg m * (((ℓ : ℝ≥0) ^ 6) ^ n) ^ Lam.peakDeg m * B)
  refine ⟨∑ j, C * x j + t, fun h m => ((b.lies_app fun _ : Unit => isOper_view x h).apply ()).mono ((eventually_all.2 fun j => c _ (p j)).mono ?_)⟩
  rintro i c _ ⟨_, ⟨f, k, rfl⟩, rfl⟩
  refine ⟨isFn_view k.1 x h i, fun z hz => ?_⟩
  simp only [view, power, nnnorm_mul, nnnorm_prod, nnnorm_pow, size_add, size_sum]
  grw [k.2 _ (m hz), ← c]; gcongr with j
  grw [← l (z j) (mem_region_pi.1 hz j), ← mem_region_iff_height.1 (mem_region_pi.1 hz j), ← mem_region_iff_height.1 (mem_region_pi.1 (m hz) j), ← Lam.canon_le (z j),
    ← Lam.inv_canon_le]
  simp [Lam.nnnorm_slash, div_eq_mul_inv]

end SteinbergForms.Deform
