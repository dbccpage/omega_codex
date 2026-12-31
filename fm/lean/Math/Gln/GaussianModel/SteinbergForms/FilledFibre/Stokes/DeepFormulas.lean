import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.MatrixPairs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ShiftedImages

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField Finset Matrix Filter
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {A : Annulus Y}
  {H G : Matrix (Fin 2) (Fin 2) ℝ} {w κ C θ ε η v ρ d : ℝ} {X : AnnulusSectionReading A.toRing H w} {s : Set A.Matrix} {E : ℝ → ℝ} {a : A.Pair} {L J : ℕ} {p : Fin 2}

omit [SteinbergRankThree.Datum] in
theorem len_layer_le {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {M U M' U' Z : K.Mod ι} (a : M ≤ U) (b : M' ≤ U') (u : U ≤ ball 0) (u' : U' ≤ ball 0)
    (z : Z ≤ ball 0) (t) (p : 0 ≤ θ) : len ((twist (-t) U ⊔ U' ⊔ ball θ) ⊓ Z) (ball θ) ≤ len U (M ⊔ ball (t + θ)) - len U (M ⊔ ball t) + len U' (M' ⊔ ball θ) +
      (len (M ⊔ twist t M') (ball (t + θ)) - len (M ⊔ twist t M') (ball t)) := by
  have onto (M : K.Mod ι) : ∃ N, twist t N = M := ⟨twist (-t) M, by simp⟩
  obtain ⟨M, rfl⟩ := onto M; obtain ⟨U, rfl⟩ := onto U
  rw [twist_le_twist_iff] at a
  replace u : U ≲ ball 0 := ⟨t, u⟩
  have := a.trans_within u; have m := b.trans u'
  rw [← twist_ball, show (ball t : K.Mod ι) = twist t (ball 0) by simp, twist_twist, neg_add_cancel, twist_zero]
  simp only [← (twist t).map_sup]
  rw [len_twist t U (M ⊔ ball θ), len_twist t U (M ⊔ ball 0), len_twist t (M ⊔ M') (ball θ), len_twist t (M ⊔ M') (ball 0)]
  have x := len_inf_ball (X := U ⊔ U' ⊔ ball θ) (t := 0) (by within) p
  rw [zero_add, len_sup_of_le le_rfl, len_sup_of_le (ball_le_ball p), len_sup_of_le u'] at x
  have y := len_eq_of_le_left (sup_le_sup a b) (ball θ)
  linarith [len_mono_left (inf_le_inf_left (U ⊔ U' ⊔ ball θ) z) (ball θ), len_eq_of_le_left a (ball 0), len_sup_eq U U' (M ⊔ M' ⊔ ball θ),
    len_mono_right U (show M ⊔ ball θ ≤ U' ⊔ (M ⊔ M' ⊔ ball θ) by order), len_mono_right U' (show M' ⊔ ball θ ≤ M ⊔ M' ⊔ ball θ by order),
    show len (M ⊔ M') (ball 0) = len M (ball 0) from len_sup_of_le m]

variable (X a) in
theorem AnnulusSectionReading.image_join (p : 0 ≤ θ) (M) : (a.join θ).image X.value M = a.deep.image X.value M ⊔ twist θ (a.thin.image X.value M) := by
  rw [← a.thin.image_twist]; simp only [← act_scalarMap]
  have c (b : SteinbergRankThree.Bop X.K) (x) : sub.onMap (scalarMap θ) (sub.onMap (SteinbergRankThree.Bop.val b) x) = sub.onMap (SteinbergRankThree.Bop.val b) fun _ => sub.onMap (scalarMap θ) x () :=
    let ⟨_, _, o⟩ := b.exists_on; by simpa using! congr(sub.onMap (SteinbergRankThree.Bop.val $(((SteinbergRankThree.Bop.on_power ∅ θ).commute o (Set.empty_disjoint _)).eq)) x)
  ext x
  simp only [Ring.Matrix.image, Lin.Sub.mem_sup, mem_act, mem_directSum_mod]
  have e {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix ι κ (SteinbergRankThree.Bop X.K)) (x) :
      sub.onMap (SteinbergRankThree.Bop.toMap b) x = fun i => ∑ j, sub.onMap (SteinbergRankThree.Bop.val (b i j)) (fun _ => x j) () := funext fun _ => by rw [SteinbergRankThree.Bop.onMap_toMap_apply]
  constructor
  · rintro ⟨y, h, rfl⟩
    exact ⟨_, ⟨y ∘ .inl, fun j => h (.inl j), rfl⟩, _, ⟨fun j => sub.onMap (scalarMap θ) (fun _ => y (.inr j)) (), fun j => ⟨_, h (.inr j), rfl⟩, rfl⟩,
      by ext; simp [e, Matrix.map, abs_of_nonneg p, X.value_power, c]⟩
  · rintro ⟨_, ⟨y, h, rfl⟩, _, ⟨z, k, rfl⟩, rfl⟩
    choose u k eq using k
    exact ⟨Sum.elim y (u · ()), Sum.rec h k, by ext; simp [e, Matrix.map, abs_of_nonneg p, X.value_power, c, ← eq]⟩

namespace AnnulusSectionReading.Uniform
variable (g : X.Uniform s κ C E) (thin : a.thin ∈ s) (deep : a.deep ∈ s) (v0 : 0 < v) (v₁ : a.thin.size ≤ v) (v₂ : a.deep.size ≤ v) (pos : 0 < θ) (ε0 : 0 < ε)
  {Z : (K p).Sub (Σ k, Fin ((Y p).dim (a.thin.target k)))} (n₁ : A.Near a.thin p Z θ η) (n₂ : A.Near a.deep p Z (L * θ) η)
include g thin deep v0 v₁ v₂ pos ε0 n₁ n₂

theorem sum_excess (join : ∀ k ∈ range L, a.join (k * θ) ∈ s) (d0 : 0 < d) (e : w = (J + 1) * d) (small : ε * w + (E ε + C) * (L * θ) ≤ ρ) (α : ℕ → BaseWeightSlopes w)
    {β : ℕ → ℕ → BaseWeightSlopes w} (far : ∀ k ∈ range L, ∀ j < J, (j + 1) * d < (β j k).lo p ∧ (β j k).hi p < (j + 2) * d) : ∃ N : ℕ → X.K.Mod a.thin.ι,
    (∀ j ∈ range J, ∀ k ∈ range L, twist (-(k * θ)) (a.deep.image X.value (X.read p (α j))) ⊔ a.thin.image X.value (X.read p (β j k)) ≤ N k) ∧
      ∑ j ∈ range J, ∑ k ∈ range L, excess θ X.value (X.read p) a.thin (N k) (β j k) ≤
        κ * (L * θ) * (2 * w * η + v * (3 * ρ + C * (L * θ) + (11 * J + 2) * C * θ)) := by
  classical
  have side := g.side p; have κ0 := g.pos; have C0 := g.nonneg.1; have E0 : 0 ≤ E ε := g.nonneg.2 ε
  have w0 : 0 < w := by rw [e]; positivity
  let γ : BaseWeightSlopes w := .const le_rfl w0 le_rfl
  let t := insert γ ((range J).image α ∪ (range J ×ˢ range L).image fun x => β x.1 x.2)
  let M (b : A.Matrix) := b.image X.value (X.read p γ)
  let U (b : A.Matrix) := b.image X.value (t.sup (X.read p))
  have le (b : A.Matrix) {β} (m : β ∈ t) : b.image X.value (X.read p β) ≤ U b := b.image_mono _ fun _ _ => le_sup (f := X.read p) m _
  have bM (b) : M b ≤ ball 0 := side.image_le_ball b γ
  have bU (b) : U b ≤ ball 0 := by
    refine (b.image_mono X.value (N := fun _ => ball 0) fun D _ => ?_).trans ((b.image_le_goal _ side.integral).trans (directSum_ball _).le)
    rw [Finset.sup_apply]; exact Finset.sup_le fun β _ => side.le_ball β D
  have inside {b} (m : b ∈ s) {θ} (o : 0 ≤ θ) (l : b.size ≤ v) : len (U b) (M b ⊔ ball θ) ≤ κ * C * θ ^ 2 * v := by
    have k : b.divisors ⊆ ⋃ a ∈ s, a.divisors := Set.subset_biUnion_of_mem m
    exact (side.image_inside (γ := γ) (t := t) k o fun β _ => ⟨(β.mem p).1, (β.mem p).2.2⟩).trans (mul_le_mul_of_nonneg_left l (by positivity))
  refine ⟨fun k => twist (-(k * θ)) (U a.deep) ⊔ U a.thin ⊔ ball θ, fun j i k m => le_sup_of_le_left (sup_le_sup ((twist _).mono (le a.deep (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem α i)))))
    (le _ (mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨(j, k), mem_product.2 ⟨i, m⟩, rfl⟩))))), ?_⟩
  let f (k : ℕ) := len (U a.deep) (M a.deep ⊔ ball (k * θ))
  rw [sum_comm]
  refine (sum_le_sum (g := fun k : ℕ => f (k + 1) - f k + κ * w * (A.len (a.join (k * θ)) p (k * θ + θ) - A.len (a.join (k * θ)) p (k * θ)) +
    (κ * θ * v * (3 * ρ + (11 * J + 2) * C * θ) - κ * w * A.len a.thin p θ)) fun k m => ?_).trans ?_
  swap
  · rw [sum_add_distrib, sum_add_distrib, sum_range_sub, ← mul_sum, sum_const, card_range, nsmul_eq_mul]; grw [n₁.sum_le n₂ pos]
    linarith [inside deep (θ := L * θ) (by positivity) v₂, show 0 ≤ f 0 from len_nonneg ..]
  have t0 : 0 ≤ k * θ := by positivity
  have lt : k * θ + θ ≤ L * θ := by rw [← add_one_mul]; gcongr; exact_mod_cast mem_range.1 m
  have fibre {b} (m : b ∈ s) {t u} (o : 0 ≤ t) (l : t + θ ≤ L * θ) (z : b.size ≤ u) :
      |len (M b) (ball (t + θ)) - len (M b) (ball t) - κ * w * (A.len b p (t + θ) - A.len b p t)| ≤ κ * θ * u * ρ :=
    have := b.size_nonneg.trans z
    (g.fibre (β := γ) rfl o pos ε0 b m).trans (show _ * (ε * w + _) ≤ _ by grw [z, l, ← small, ← C0, add_zero])
  have x := (abs_le.1 (fibre (join k m) t0 lt ((a.size_join _).trans (add_le_add v₁ v₂)))).2
  have y := (abs_le.1 (fibre thin le_rfl (by linarith) v₁)).1
  rw [zero_add, len_of_le (bM _), A.len_zero] at y
  rw [show M (a.join (k * θ)) = M a.deep ⊔ twist (k * θ) (M a.thin) from X.image_join a t0 _] at x
  refine (side.sum_excess (γ := γ) (a := a.thin) (Set.subset_biUnion_of_mem (u := Ring.Matrix.divisors) thin) pos.le d0 (fun β => ⟨(β.mem p).1, (β.mem p).2.1.le, (β.mem p).2.2.trans e.le⟩)
    (fun _ _ x y z => ⟨.const x y (z.trans e.ge), rfl, rfl⟩) rfl e
    (far k m) (sup_le_sup_right (le_sup_of_le_right (le _ (mem_insert_self ..))) _)).trans ?_
  have z := len_layer_le (le a.deep (mem_insert_self ..)) (le a.thin (mem_insert_self ..)) (bU _) (bU _) (side.goal_le a.thin γ) (k * θ) pos.le
  grw [v₁]; simp only [excess, f, Nat.cast_succ, add_one_mul (k : ℝ)]
  linarith [inside thin pos.le v₁]

theorem le_total (inv : H * G = 1) (S : Shift G w (L * θ)) (J0 : 0 < J) (le : J ≤ L) (η0 : 0 ≤ η) (small : ε * w + (E ε + C + |G p p + 1|) * (L * θ / J) ≤ ρ) (c) :
    ∑ k ∈ range L, len (a.thin.image X.value (X.read p (S.win p (k * θ) c))) (ball θ) ≤ S.total X p a.deep c + κ * (L * θ) * (5 * v * ρ + 2 * J * w * η) := by
  have κ0 := g.pos; have C0 := g.nonneg.1; have E0 : 0 ≤ E ε := g.nonneg.2 ε
  have w0 : 0 ≤ w := by linarith [S.top.mem 0]
  have e : J * (L * θ / J) = L * θ := by field_simp
  have l : θ ≤ L * θ / J := by grw [← le]; field_simp; rfl
  have top : L * θ / J ≤ L * θ := div_le_self (by positivity) (by exact_mod_cast J0)
  generalize L * θ / J = τ at *
  have τ0 := pos.trans_le l
  have s : ε * w + (E ε + C) * τ ≤ ρ := by grw [← small, ← abs_nonneg, add_zero]
  have x := (abs_le.1 (S.sum_near g p thin v0 v₁ pos (L := L) rfl ε0 (ρ := ρ) (by grw [l, s]) c)).2
  have y := (abs_le.1 (S.sum_near g p deep v0 v₂ τ0 e ε0 s c)).1
  have m : ∑ k ∈ range J, S.mass p (k * τ) c ∈ Set.Icc 0 (J * w) := ⟨sum_nonneg fun _ _ => sub_nonneg.2 (BaseWeightSlopes.mem ..).2.1.le,
    (sum_le_card_nsmul _ _ w fun _ _ => (sub_le_self _ (BaseWeightSlopes.mem ..).1).trans (BaseWeightSlopes.mem ..).2.2).trans (by simp)⟩
  have n := n₁.le_len n₂ pos ⟨τ0.le, top⟩
  obtain ⟨r, eq⟩ : ∃ r, A.len a.thin p θ = θ * r := ⟨_, (mul_div_cancel₀ _ pos.ne').symm⟩
  have r0 : 0 ≤ r := nonneg_of_mul_nonneg_right (eq ▸ le_len A _ p θ) pos
  have rv : r ≤ v := (le_of_mul_le_mul_left (eq ▸ A.len_le_size _ p pos.le) pos).trans v₁
  rw [eq] at x; rw [eq, mul_div_cancel_left₀ _ pos.ne'] at n
  have b : (G p p + 1) * (τ - θ) / 2 * r ≤ ρ * v := by
    have := sub_nonneg.2 l
    grw [le_abs_self (G p p + 1), rv]; gcongr; nlinarith [abs_nonneg (G p p + 1), mul_nonneg ε0.le w0, mul_nonneg (add_nonneg E0 C0) τ0.le]
  linear_combination x + y + S.sum_le_total g inv p deep τ0 e c + κ * mul_le_mul_of_nonneg_left n m.1 + κ * 2 * η * (L * θ) * m.2 + κ * (L * θ) * b +
    κ * r * (S.sum_mass p pos (L := L) rfl c - S.sum_mass p τ0 e c)

end AnnulusSectionReading.Uniform

set_option maxHeartbeats 600000 in
theorem deepStokes_of_readings (inv : H * G = 1) (sym : G 1 0 = G 0 1) (ne : G 0 1 ≠ 0)
    (h : ∀ w > 0, ∀ s : Set A.Matrix, s.Finite → ∃ (X : AnnulusSectionReading A.toRing H w) (κ : ℝ), X.Uniform s κ C E) : A.DeepStokes := fun I _ ε ε0 => by
  cases nonempty_fintype I
  obtain ⟨d, d0, shifts⟩ := exists_shifts G
  obtain ⟨C0, E0⟩ := (h 1 one_pos ∅ (by simp)).choose_spec.choose_spec.nonneg
  obtain ⟨e, e0, rfl⟩ : ∃ e > 0, ε = e * (20 * Fintype.card I + 28) / |G 0 1| := ⟨ε * |G 0 1| / (20 * Fintype.card I + 28), by positivity, by field_simp⟩
  have big {x : ℝ} (p : 0 < x) (y : ℝ) : ∀ᶠ J : ℕ in atTop, y ≤ x * J := (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop y
  obtain ⟨J, J0, hJ⟩ := ((eventually_gt_atTop 0).and (big e0 (E (e / (2 * d)) + C))).exists
  obtain ⟨M, M0, hM⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun p => big e0 (E (e / ((J + 1) * d)) + C + |G p p + 1|))).exists
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast J0
  refine ⟨e / ((J + 1) * d * M), by positivity, fun θ pos s fin δ δ0 => ?_⟩
  obtain ⟨u, u0, size⟩ := ((eventually_gt_atTop 0).and (fin.eventually_all.2 fun a _ => eventually_ge_atTop a.size)).exists
  obtain ⟨f, f0, rfl⟩ : ∃ f > 0, δ = 8 * θ * u * f / |G 0 1| := ⟨δ * |G 0 1| / (8 * θ * u), by positivity, by field_simp⟩
  filter_upwards [eventually_ge_atTop M, big (x := e * J) (by positivity) ((11 * J + 2) * C), big f0 (E (f / ((J + 1) * d)) + C)] with L ML hL hL' a v v0 hyp
  have L0 := M0.trans_le ML
  choose thin v₁ v₂ Z n₁ n₂ using hyp
  let r := s ∪ ⋃ i, insert (a i).deep ((fun k : ℕ => (a i).join (k * θ)) '' range L)
  obtain ⟨X, κ, g⟩ := h ((J + 1) * (d * (L * θ))) (by positivity) r (fin.union (Set.finite_iUnion fun _ => Set.toFinite _))
  have κ0 := g.pos
  replace thin (i) : (a i).thin ∈ r := .inl (thin i)
  have deep (i) : (a i).deep ∈ r := .inr (Set.mem_iUnion.2 ⟨i, .inl rfl⟩)
  obtain ⟨o, β, k⟩ := shifts (L * θ) (by positivity) J J0 (fun x : Fin 2 × Set.Icc 0 (L * θ) × Bool => depths (L * θ) x.1 x.2.1 x.2.2) fun x => depths_mem x.2.1.2 _ _
  let S (j) : Shift G ((J + 1) * (d * (L * θ))) (L * θ) := ⟨o j, fun p τ c => β j (p, Set.projIcc _ _ (by positivity) τ, c),
    fun _ _ m => by rw [(k ..).1, Set.projIcc_of_mem _ m], fun _ _ m => by rw [(k ..).2.1, Set.projIcc_of_mem _ m]⟩
  choose N le sum using fun i p => g.sum_excess (thin i) (deep i) v0 (v₁ i) (v₂ i) pos (ε := e / (2 * d)) (ρ := 2 * e * J * (L * θ)) (by positivity) (n₁ i p) (n₂ i p)
    (fun k m => .inr (Set.mem_iUnion.2 ⟨i, .inr ⟨k, m, rfl⟩⟩)) (by positivity) rfl (by grw [hJ]; field_simp; linarith) o
    (β := fun j k => (S j).win p (k * θ) false) fun _ _ _ => (k ..).2.2 p
  let x j (i : I × Fin 2) := ∑ k ∈ range L, excess θ X.value (X.read i.2) (a i.1).thin (N i.1 i.2 k) ((S j).win i.2 (k * θ) false)
  obtain ⟨j, lt, good⟩ := exists_le_of_sum_le (nonempty_range_iff.2 J0.ne') (f := (∑ i, x · i)) (g := fun _ => 20 * Fintype.card I * (e * κ * v * (L * θ) ^ 2)) (by
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => 10 * J * (e * κ * v * (L * θ) ^ 2)) fun i _ => (sum i.1 i.2).trans ?_).trans (by simp; linarith)
    grw [hL, (le_add_of_nonneg_left (E0 _)).trans hJ, ← (show (1 : ℝ) ≤ M by exact_mod_cast M0)]; field_simp; linarith)
  have step {b : A.Matrix} (m : b ∈ r) {v e} (v0 : 0 < v) (z : b.size ≤ v) (e0 : 0 < e) (l : E (e / ((J + 1) * d)) + C ≤ e * L) (p k) (i : k ∈ range L) :=
    (S j).near_step g inv p m v0 z pos rfl (ε := e / ((J + 1) * d)) (ρ := 2 * e * (L * θ)) (by positivity) (by grw [l]; field_simp; norm_num) sym i
  refine ⟨X.module (o j) (g.side 0).integral L pos.le, κ * (|G 0 1| * (L * θ)), rfl, ⟨by positivity, L0, fun p k D => ?_,
    fun p k l b m => (step (.inl m) u0 (size b m) f0 hL' p k (mem_range.2 l)).1.trans (by field_simp; norm_num)⟩, fun p i => ?_⟩
  · exact ((twist θ).map_sup ..).trans_le (sup_le_sup (X.twist_cut_le _ pos.le (fun i => by by_cases e : i = p <;> simp [e, add_mul, pos.le]) _) (twist_le _ pos.le))
  replace good := (single_le_sum (f := x j) (fun i _ => sum_nonneg fun k m => sub_nonneg.2 <| len_mono_left (le_inf (le_sup_right.trans (le i.1 i.2 j lt k m))
    ((g.side _).image_le ..)) _ (within_ball (inf_le_right.trans ((g.side _).goal_le ..)) _)) (mem_univ (i, p))).trans good
  obtain ⟨one, two⟩ := (S j).compare g inv p (thin i) pos rfl (le i p j lt) (y := 12 * (e * κ * v * (L * θ) ^ 2)) fun c =>
    (g.le_total (thin i) (deep i) v0 (v₁ i) (v₂ i) pos (ε := e / ((J + 1) * d)) (ρ := 2 * e * (L * θ)) (by positivity) (n₁ i p) (n₂ i p) inv _ M0 ML (by positivity)
      (by grw [hM]; field_simp; norm_num) c).trans_eq (by congr 1; field_simp; ring)
  have three := sum_le_sum fun k m => (step (thin i) v0 (v₁ i) e0 (by grw [← ML, ← hM 0, ← abs_nonneg, add_zero]) p k m).2
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at three
  rw [show e * (20 * Fintype.card I + 28) / |G 0 1| * v * θ * (L * (κ * (|G 0 1| * (L * θ)))) = (20 * Fintype.card I + 28) * (e * κ * v * (L * θ) ^ 2) by field_simp]
  exact ⟨one.trans (by linarith!), two.trans (by linarith! [show 0 ≤ e * κ * v * (L * θ) ^ 2 by positivity])⟩

end SteinbergForms.Filling.Stokes
