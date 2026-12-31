import Gln.GaussianModel.Varieties.Jets.TaylorOperators
import Gln.GaussianModel.Varieties.Jets.BundleResolution
import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Function Filter

variable {k : Type} [CommRing k] {X : Variety k} {S : Blocks} [e : Embedded X S] {s : S.ι → ℕ}

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)

variable (X) in
abbrev diagonal : Map X (X.prod X) := (Map.id X).pair (.id X)

def orders (s : S.ι → ℕ) : Finset (Multi S) := Fintype.piFinset fun i => Nat.antidiagonalTuple _ (s i)

theorem mem_orders {α : Multi S} : α ∈ orders s ↔ α.ord = s := by simp [orders, Nat.mem_antidiagonalTuple, Multi.ord, funext_iff]

theorem card_tuples (d n : ℕ) : #(Nat.antidiagonalTuple d n) = d.multichoose n := by
  rw [← Sym.card_sym_fin_eq_multichoose, ← Fintype.card_coe]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight fun _ => Nat.mem_antidiagonalTuple).trans (Sym.equivNatSumOfFintype ..).symm)

theorem card_orders : #(orders s) = ∏ i, (S.factor i).d.multichoose (s i) := by simp [orders, card_tuples]

abbrev below (t : S.ι → ℕ) : Finset (S.ι → ℕ) := Fintype.piFinset fun i => range (t i)

theorem Size.sum_orders (z : Size S) : ∑ s ∈ below z.t, #(orders s) = z.rank := by
  simp only [card_orders, ← prod_univ_sum]
  exact prod_congr rfl fun i _ => by rw [← Nat.sum_range_multichoose, Nat.sub_add_cancel (z.t_pos i)]

variable (X s) in
def toLayer : e.power s →ₛₗ[(diagonal X).ring] e.layer s := (diagonal X).toPull _

theorem diagonal_diag {r} (h : r ∈ ⨆ i, e.diag i) : (diagonal X).ring r = 0 :=
  (iSup_le fun _ => Ideal.span_le.2 (Set.range_subset_iff.2 fun _ => by
    simp only [SetLike.mem_coe, RingHom.mem_ker, Embedded.minor, map_sub, map_mul, pair_fst, pair_snd]; ring) : _ ≤ RingHom.ker (diagonal X).ring) h

theorem toLayer_eq_zero {q : e.power s} (h : q.1 ∈ (⨆ i, e.diag i) * e.power s) : toLayer X s q = 0 :=
  Submodule.smul_induction_on ((Submodule.mem_smul_top_iff _ _ q).2 h) (fun r m _ _ => by rw [LinearMap.map_smulₛₗ, diagonal_diag m, zero_smul])
    fun _ _ a b => by rw [map_add, a, b, add_zero]

theorem Taylor.exists_covector {χ t w D α} (T : Taylor e χ t w D) (m : α ∈ boundedMultiIndices t) (h : α.ord = s) :
    ∃ φ : e.layer s →ₗ[X.A] X.A, ∀ q, φ (toLayer X s q) = (D α).hom q :=
  ⟨(diagonal X).descLin (M := e.power s) ⟨⟨fun q => (D α).hom q, fun _ _ => map_add ..⟩, fun r q => show (D α).hom (r * q) = (diagonal X).ring r * (D α).hom q from
    box_induction (fun a b => by rw [mul_assoc, FirstVariableOperator.map_mul, T.kills_leading m a q (h ▸ q.2), map_mul, pair_fst, pair_snd, mul_assoc]; rfl)
      (fun _ _ a b => by simp only [add_mul, map_add, a, b]) r⟩, (diagonal X).descLin_toPull _⟩

variable [base : Base X]

theorem exists_layer_ops (χ : Charts S) : ∃ n : ℕ, ∀ s, ∃ (v : orders s → e.layer s) (φ : orders s → e.layer s →ₗ[X.A] X.A) (w : X.A),
    w ∣ (∏ i, den e χ i ^ (s i + 1)) ^ n ∧ (∀ α, v α ∈ (e.layer s).deg (e.unit s + e.unit s)) ∧ (∀ α β, φ α (v β) = if α = β then w else 0) ∧
      (∀ m, ∑ α, φ α m • v α = w • m) ∧ ∀ α, ∃ (c : X.A) (D : FirstVariableOperator X), D.Kills (e.thick (s + 1)) ∧ (∀ a, ∀ q ∈ e.power s, D.hom (𝔵 a * q) = a * D.hom q) ∧
        ∀ q, φ α (toLayer X s q) = c * D.hom q := by
  have := base.noetherian
  obtain ⟨C, T⟩ := exists_taylor e χ
  obtain ⟨n, gen⟩ := exists_generates e χ
  refine ⟨2 * n + C + 3, fun s => ?_⟩
  obtain ⟨D, T⟩ := T (s + 1)
  have ord (α : orders s) := mem_orders.1 α.2
  have mem (α : orders s) : α.1 ∈ boundedMultiIndices (s + 1) := by simp [mem_boundedMultiIndices, ord]
  choose φ hφ using fun α => T.exists_covector (mem α) (ord α)
  let v (α : orders s) := toLayer X s ⟨_, (congrArg e.power (ord α)).le (zeta_mem_power (χ := χ) e α.1)⟩
  let h := ∏ i, (𝔵 ((e.system i).val (χ i).axis) * 𝔶 (den e χ i)) ^ (n * s i)
  let w := mon e χ.axis s * ∏ i, den e χ i ^ (C + 2 * (s i + 1))
  have dual (α β) : φ α (v β) = if α = β then w else 0 := by
    have := T.leading (mem α) ((ord β).trans (ord α).symm) 1
    rw [map_one, one_mul, one_mul, ord, mul_ite_zero] at this
    exact (hφ ..).trans (this.trans (if_congr Subtype.ext_iff.symm rfl rfl))
  have span (m : e.layer s) : (diagonal X).ring h • m ∈ Submodule.span X.A (.range v) := by
    refine Map.Pull.induction _ (fun q => ?_) (fun _ _ a b => by rw [smul_add]; exact add_mem a b) (fun c _ a => by rw [smul_comm]; exact Submodule.smul_mem _ c a) m
    obtain ⟨x, hx, y, hy, sum⟩ := Submodule.mem_sup.1 (gen s q q.2)
    obtain ⟨x, k, rfl⟩ := (Ideal.span_le (I := ((Submodule.span X.A (.range v)).comap (toLayer X s)).map (Submodule.subtype _))).2
      (Set.forall_mem_image.2 fun α o => ⟨⟨_, (congrArg e.power o).le (zeta_mem_power e α)⟩, Submodule.subset_span (Set.mem_range_self (f := v) ⟨α, mem_orders.2 o⟩), rfl⟩) hx
    have := toLayer_eq_zero (q := h • q - x) (Set.mem_of_eq_of_mem (sub_eq_of_eq_add' sum.symm) hy)
    rw [map_sub, sub_eq_zero, LinearMap.map_smulₛₗ] at this
    exact Set.mem_of_eq_of_mem this k
  refine ⟨v, (diagonal X).ring h • φ, (diagonal X).ring h * w, ?_, fun α => (diagonal X).toPull_mem (M := (X.prod X).O.sub (e.power s)) (g := (e.unit s, e.unit s))
    ((X.prod X).O.mem_of_eq (zeta_mem e χ α.1) (by rw [ord])), fun α β => (congrArg (_ * ·) (dual α β)).trans (mul_ite_zero ..), fun m => ?_,
    fun α => ⟨(diagonal X).ring h, D α, T.kills_thick (mem α), by simpa only [ord] using T.kills_leading (mem α), fun q => congrArg (_ * ·) (hφ α q)⟩⟩
  · simp only [h, w, mon, map_prod, map_pow, map_mul, pair_fst, pair_snd, ← prod_pow, ← prod_mul_distrib]
    refine prod_dvd_prod_of_dvd _ _ fun i _ => (mul_dvd_mul (pow_dvd_pow_of_dvd (mul_dvd_mul_right (axis_dvd_den i) (den e χ i)) _)
      (mul_dvd_mul_right (pow_dvd_pow_of_dvd (axis_dvd_den i) _) _)).trans ?_
    simp only [← sq, ← pow_mul, ← pow_add]
    exact pow_dvd_pow _ (by nlinarith)
  · have := LinearMap.eqOn_span (f := ∑ α, (φ α).smulRight (v α)) (g := w • .id) (Set.forall_mem_range.2 fun β => by simp [dual]) (span m)
    simpa [smul_sum, mul_smul] using this

theorem exists_layer_frame (χ : Charts S) : ∃ n : ℕ, ∀ s, ∃ (v : orders s → e.layer s) (φ : orders s → e.layer s →ₗ[X.A] X.A) (w : X.A),
    w ∣ (∏ i, den e χ i ^ (s i + 1)) ^ n ∧ (∀ α, v α ∈ (e.layer s).deg (e.unit s + e.unit s)) ∧ (∀ α β, φ α (v β) = if α = β then w else 0) ∧
      ∀ m, ∑ α, φ α m • v α = w • m :=
  (exists_layer_ops (X := X) χ).imp fun _ h s => have ⟨v, φ, w, a, b, c, d, _⟩ := h s; ⟨v, φ, w, a, b, c, d⟩

variable (X)

theorem exists_layer : ∃ c C, ∀ u s : S.ι → ℕ, (∀ i, s i < u i) → IsBundle (e.axes u) c (C * ∏ i, ((S.factor i).d.multichoose (s i) : ℝ)) (e.layer s) := by
  classical
  choose n frame using exists_layer_frame (X := X)
  have := base.noetherian
  have cover (i j) : ∃ (F : Finset (Chart (S.factor i))) (r : ℕ), ∀ m > 0, (e.system i).val j ^ (r * m) ∈ ∑ χ ∈ F, Ideal.span {χ.f.aeval (e.system i).val ^ m} := by
    obtain ⟨r, h⟩ : (e.system i).val j ∈ (Ideal.span (.range fun χ : Chart (S.factor i) => χ.f.aeval (e.system i).val)).radical :=
      (Ideal.radical_eq_sInf _).ge <| Ideal.mem_sInf.2 fun Q ⟨l, _⟩ => by_contra fun n => (exists_den n).elim fun χ h => h (l (Ideal.subset_span ⟨χ, rfl⟩))
    suffices ∃ (F : Finset (Chart (S.factor i))) (c : ℕ), ∀ m > 0, ((e.system i).val j ^ r) ^ (c * m) ∈ ∑ χ ∈ F, Ideal.span {χ.f.aeval (e.system i).val ^ m} from
      this.imp fun _ ⟨c, h⟩ => ⟨r * c, by simpa only [pow_mul] using h⟩
    refine Submodule.span_induction (Set.forall_mem_range.2 fun χ => ⟨{χ}, 1, by simp⟩) ⟨∅, 1, fun m p => by simp [p.ne']⟩
      (fun _ _ _ _ ⟨F, c, a⟩ ⟨G, d, b⟩ => ⟨F ∪ G, c + d, fun m p => ?_⟩) (fun _ _ _ ⟨F, c, a⟩ => ⟨F, c, fun m p => ?_⟩) h
    · exact Ideal.add_pow_mem_of_pow_mem_of_le _ (SetLike.le_def.1 (sum_le_sum_of_subset subset_union_left) (a m p))
        (SetLike.le_def.1 (sum_le_sum_of_subset subset_union_right) (b m p)) (by simp [add_mul])
    · rw [smul_eq_mul, mul_pow]; exact Ideal.mul_mem_left _ _ (a m p)
  choose F r cover using cover
  let G (j) := Fintype.piFinset fun i => F i (S.axis j i)
  obtain ⟨N, pos, big⟩ := ((eventually_gt_atTop 0).and <| eventually_all.2 fun j => (eventually_ge_atTop #(G j)).and <|
    (eventually_all.2 fun i => eventually_ge_atTop (r i (S.axis j i))).and ((G j).eventually_all.2 fun χ _ => eventually_ge_atTop (n χ))).exists
  refine ⟨N * N + 2, N, fun u s l => isBundle_of fun j => ?_⟩
  choose v φ w dvd mem _ sum using fun χ => frame χ s
  obtain ⟨c, q⟩ : ∃ c : G j → X.A, ∑ χ, c χ * w χ = mon e (S.axis j) ((N * N) • u) := Ideal.mem_span_range_iff_exists_fun.1 <| by
    have := Ideal.prod_mem_prod (s := univ) fun i _ => Ideal.pow_mem_of_pow_mem _ (cover i (S.axis j i) (N * u i) (Nat.mul_pos pos (l i).pos))
      (n := N * N * u i) (by rw [mul_assoc]; gcongr; exact (big j).2.1 i)
    rw [prod_univ_sum, Ideal.sum_eq_sup] at this
    refine SetLike.le_def.1 (Finset.sup_le fun χ m => ?_) this
    rw [Ideal.prod_span_singleton, Ideal.span_singleton_le_iff_mem]
    refine Ideal.mem_of_dvd _ ((dvd χ).trans ?_) (Ideal.subset_span ⟨⟨χ, m⟩, rfl⟩)
    simp only [← prod_pow, ← pow_mul']
    exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (Nat.mul_le_mul ((big j).2.2 χ m) (l i))
  obtain ⟨d, hd⟩ := exists_add_of_le (show s + s ≤ (N * N + 2) • u from fun i => by have := l i; simp; nlinarith)
  refine ⟨.of (G j × orders s), fun i => mon e (S.axis j) d • v i.1 i.2, fun i => (mon e (S.axis j) (s + s + 2 • u) * c i.1) • φ i.1 i.2, ?_,
    fun i => (e.layer s).smul_mem' (mon_mem e _ d) (mem i.1 i.2) (.trans (by rw [hd, e.unit_plus, e.unit_plus, add_comm]) (e.unit_times _ u)), fun m => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_coe, card_orders]; push_cast; gcongr; exact (big j).1
  rw [axes_val, ← mon_smul, show (2 * (N * N + 2)) • u = d + (s + s + 2 • u) + (N * N) • u by rw [two_mul, add_smul]; nth_rw 1 [hd]; module,
    mon_add _ _ _ ((N * N) • u), ← q, mul_sum, sum_smul, Fintype.sum_prod_type]
  refine sum_congr rfl fun χ _ => ?_
  rw [← mul_assoc, mul_smul, ← sum, smul_sum, mon_add _ _ d]
  exact sum_congr rfl fun _ _ => by simp only [LinearMap.smul_apply, smul_eq_mul]; module

theorem bundleOfRank_layer (s) : X.BundleOfRank (e.layer s) #(orders s) := by
  have := base.noetherian
  have key (x : X.Point) : Nonempty (x.Stalk (orders s → X.A) ≃ₗ[x.Ring] x.Stalk (e.layer s)) := by
    have := mt e.irr_le_iff.2 x.relevant
    push Not at this
    choose χ h using fun i => exists_den (this i).choose_spec
    obtain ⟨v, φ, w, d, -, dual, sum⟩ := (exists_layer_frame (X := X) χ).choose_spec s
    have n : w ∉ x.ideal := fun m => x.ideal.primeCompl.pow_mem (prod_pow_notMem h _) _ (x.ideal.mem_of_dvd d m)
    exact ⟨.ofBijective (x.stalkMap (Fintype.linearCombination X.A v)) ⟨Point.injective_iff.2 fun c z => ⟨w, n, funext fun α => by
      simpa [Fintype.linearCombination_apply, dual, mul_comm] using congrArg (φ α) z⟩, Point.surjective_iff.2 fun m => ⟨w, n, (φ · m), sum m⟩⟩⟩
  have b (x : X.Point) := ((Pi.basisFun X.A (orders s)).ofIsLocalizedModule x.Ring x.ideal.primeCompl (LocalizedModule.mkLinearMap x.ideal.primeCompl _)).map (key x).some
  exact ⟨⟨inferInstanceAs (Module.Finite X.A ((diagonal X).Pull (e.power s))), fun x _ => have := Module.Free.of_basis (b x); inferInstance⟩,
    fun x => (Module.finrank_eq_card_basis (b x)).trans (by simp)⟩

omit e base in
theorem cross_id : (cross (Map.id X)).ring = .id _ :=
  RingHom.ext fun r => box_induction (fun a b => by rw [map_mul, pair_fst, pair_snd]; rfl) (fun _ _ a b => by simp only [map_add, a, b]) r

theorem shortExact_layer (s) (I : Ideal (X.prod X).A) [(X.prod X).Homog I] (le : (⨆ i, e.diag i) * e.power s ≤ I) (ge : I ≤ e.thick (s + 1)) :
    (X.prod X).ShortExact (Mod.subMap (CategoryTheory.CategoryStruct.id (X.prod X).O) (e.power s ⊓ I) (e.power s) fun _ h => h.1).hom
      ((diagonal X).unit ((X.prod X).O.sub (e.power s))).hom := by
  let M := (X.prod X).O.sub (e.power s)
  let π := (diagonal X).unit M
  have val (q) : (diagonal X).fromPush _ (π q) = toLayer X s q := (diagonal X).fromPush_pushLift ..
  have along (D : FirstVariableOperator X) (r) : D.along (.id X) r = D.hom r := by
    have := D.along_cross (.id X) 1 r
    rwa [cross_id, map_one, one_mul, one_mul] at this
  have loc {g} {q : M} (m : q ∈ M.deg g) := exists_mul_mem_layer (.id X) (s := s) (q := q.1) m
  simp only [cross_id, Ideal.map_id, along] at loc
  have zero {q : M} (h : q.1 ∈ (⨆ i, e.diag i) * e.power s) : π q = 0 := M.mem_of_proj_mem (S := π.hom.ker) fun g =>
    (diagonal X).push_eq (π.map_mem (M.proj_mem g q)) (zero_mem _) <| ((val _).trans (toLayer_eq_zero <|
      Set.mem_of_eq_of_mem (Mod.proj_hom ((X.prod X).O.incl (e.power s)) g q).symm ((X.prod X).O.proj_mem_of_mem h g))).trans (map_zero _).symm
  refine .of_on (.of_injective (Submodule.inclusion_injective inf_le_left)) (fun x _ => Point.exact_iff.2 ⟨fun q => ?_, fun q z => ?_⟩) (Mod.surjOn_of_deg π fun x _ d ξ m => ?_)
  · refine Mod.induction (P := fun q => π ⟨q.1, q.2.1⟩ ∈ x.killed _) ((X.prod X).O.sub (e.power s ⊓ I)) (fun g q m => ?_)
      (fun _ _ a b => Set.mem_of_eq_of_mem (π.hom.map_add ⟨_, _⟩ ⟨_, _⟩) (add_mem a b)) q
    exact (loc (q := ⟨q, q.2.1⟩) m q.2.1 (fun _ _ _ T _ m _ => T.kills_thick m _ (ge q.2.2)) x).imp fun h => .imp_right fun k => (π.hom.map_smul ..).symm.trans (zero k)
  · obtain ⟨h, n, r, k⟩ := (exactOn_iff fun q => zero q.2).1 (Mod.exactOn_of_deg (S := .univ) (Mod.subMap (CategoryTheory.CategoryStruct.id (X.prod X).O) ((⨆ i, e.diag i) * e.power s)
      (e.power s) fun _ h => (Ideal.mul_le_inf h).2) π (fun q => zero q.2) fun x _ g q m z => (loc m q.2 (fun _ _ _ T _ m o => by
        obtain ⟨φ, h⟩ := T.exists_covector m o
        rw [← h, ← val, z, map_zero, map_zero]) x).imp fun _ => .imp_right fun k => ⟨⟨_, k⟩, rfl⟩) x trivial q z
    exact ⟨h, n, ⟨r, (Ideal.mul_le_inf r.2).2, le r.2⟩, k⟩
  by_cases l : ⨆ i, e.diag i ≤ x.ideal
  swap
  · obtain ⟨f, h, n⟩ := exists_form l
    exact ⟨_, n, 0, (diagonal X).push_eq (π.map_mem (zero_mem _)) (Mod.smul_mem _ f.mem m) (by rw [LinearMap.map_smulₛₗ, diagonal_diag h, zero_smul, map_zero, map_zero])⟩
  obtain ⟨χ, hy, hx⟩ := exists_charts x.relevant l
  have μ (v w) : (diagonal X).ring (𝔶 (mon e χ.axis w) * 𝔵 (mon e χ.axis v)) = mon e χ.axis w * mon e χ.axis v := by rw [map_mul, pair_fst, pair_snd]; rfl
  suffices ∀ᶠ v in atTop, (mon e χ.axis v * mon e χ.axis v) • (diagonal X).fromPush _ ξ ∈ (M.deg ((e.unit v, e.unit v) + d)).toAddSubgroup.map (toLayer X s).toAddMonoidHom by
    obtain ⟨v, q, h, k⟩ := this.exists
    exact ⟨_, x.isPrime.mul_notMem (mon_notMem hy v) (hx v), q, (diagonal X).push_eq (π.map_mem h) (Mod.smul_mem _ (box_mem (mon_mem e _ v) (mon_mem e _ v)) m)
      (by rw [LinearMap.map_smulₛₗ, μ, val]; exact k)⟩
  refine (diagonal X).pull_induction ((diagonal X).fromPush_mem m) (fun g h b hb q hq (deg : g + (h.1 + h.2) = d.1 + d.2) => ?_)
    fun _ _ a b => by filter_upwards [a, b] with v a b using smul_add (M := X.A) (A := e.layer s) .. ▸ add_mem a b
  obtain ⟨v, w, k⟩ := e.exists_add_unit (d.2 - h.2)
  filter_upwards [eventually_ge_atTop (v + w)] with r l
  obtain ⟨r, rfl⟩ := exists_add_of_le l
  refine ⟨_, M.smul_mem' (box_mem (X.mul_mem (mon_mem e χ.axis (v + v + r)) hb rfl) (mon_mem e χ.axis (w + w + r))) hq (Prod.ext ?_ ?_), ((toLayer X s).map_smulₛₗ ..).trans ?_⟩
  · change _ + g + h.1 = e.unit _ + d.1
    simp only [e.unit_plus]; linear_combination (norm := abel) deg + k
  · change e.unit _ + h.2 = e.unit _ + d.2
    simp only [e.unit_plus]; linear_combination (norm := abel) -k
  · rw [smul_smul, map_mul, pair_fst, pair_snd]
    exact congrArg (· • toLayer X s q) (by simp only [mon_add, Map.id_ring, RingHom.id_apply]; ring)

end GaussianVarieties.Jets
