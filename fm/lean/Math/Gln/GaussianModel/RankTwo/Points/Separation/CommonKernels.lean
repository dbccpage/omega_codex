import Gln.GaussianModel.RankTwo.Points.Separation.MeanKernelRank
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices

noncomputable section
namespace RankTwoForms.Points.Separate
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology Finset ValuedField Stable MeasureTheory
open scoped Classical

section
variable {K : Lin} [Tensor K] {P : Type} {n : ℕ} (X X' : Samp K P) (V V' : Set P) (z : Fin n → P) (y : P)

def adds : ℝ := exc (X.source ⊓ meet X.kernel (fun _ => V) z) (X.kernel y) / X.rank y

theorem adds_samp_eq_div_excess (N) (A : P → K.Sub Unit) [HasLim A] : adds (sampledSystem₂ N A) V z y = exc (N ⊓ meet A (fun _ => V) z) (A y) / exc N (A y) := by
  obtain ⟨g, p, q⟩ := Samp.exists_perm N A
  have : perm g N ⊓ meet (fun z => perm g (N ⊓ A z)) (fun _ => V) z = perm g (N ⊓ meet A (fun _ => V) z) := by
    rw [(perm g).map_inf, show perm g (meet A (fun _ => V) z) = meet (perm g <| A ·) (fun _ => V) z by simp [meet, Hom.map_finsetInf, apply_ite]]
    exact eq_of_forall_le_iff (by simp +contextual)
  rw [adds, p, q, this, Emb.excess_hom_eq]; congr 1
  · simp only [excess_eq_rank_sub_rank_inf₂]; congr 2; order
  · simp

theorem adds_mem : adds X V z y ∈ Set.Icc 0 1 := unitInterval.div_mem (exc_nonneg ..) (exc_nonneg ..) (excess_mono₃ inf_le_left le_rfl)

@[fun_prop] theorem bdd_adds {α : Type} (z : α → Fin n → P) (y : α → P) : Bdd fun a => adds X V (z a) (y a) := .of_mem fun _ => adds_mem ..

variable {V V'} in
theorem adds_anti (l : V ⊆ V') : adds X V' z y ≤ adds X V z y :=
  div_le_div_of_nonneg_right (excess_mono₃ (inf_le_inf_left _ <| le_meet.2 fun j m => (le_meet (V := fun _ => V')).1 le_rfl j (l m)) le_rfl) (exc_nonneg ..)

theorem adds_mul : adds X V z y * adds X' V' z y ≤ adds (X * X') (V ∪ V') z y := by
  obtain ⟨N, A, T, t, -, o, a, -, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨N', A', T', t', d, o', a', -, rfl⟩ := X'.exists_off t
  have := HasLim.of_on t a; have := HasLim.of_on t' a'
  have b (z) := On.compl (a' z) d
  have on {T A V} (a : ∀ z : P, On T (A z : K.Sub Unit)) : On T (meet A V z) := Class.finsetInf _ fun _ _ => by split; exacts [a _, Class.top _]
  rw [sampledSystem_mul o a (On.compl o' d) b, adds_samp_eq_div_excess, adds_samp_eq_div_excess, adds_samp_eq_div_excess, div_mul_div_comm, ← excess_inf_sup_of_on_compl₂ o (a y) (On.compl o' d) (b y),
    ← excess_inf_sup_of_on_compl₂ (Class.inf _ o (on a)) (a y) (Class.inf _ (On.compl o' d) (on b)) (b y), inf_inf_inf_comm]
  refine div_le_div_of_nonneg_right (excess_mono₃ (inf_le_inf_left _ (le_meet.2 ?_)) le_rfl) (exc_nonneg ..)
  rintro j (m | m)
  exacts [le_sup_of_le_left (le_meet.1 inf_le_left j m), le_sup_of_le_right (le_meet.1 inf_le_right j m)]

theorem le_adds_pow {A : P → K.Sub Unit} [HasLim A] {C} {ε : ℝ} (r : ∀ t, rk (A t) = 1 / 2) (e : 0 ≤ ε) (h : ∀ j, z j ∈ V → exc C (A (z j)) + ε ≤ exc C (A y)) (k : ℕ) :
    1 - adds (sampledSystem₂ ⊤ A ^ k) V z y ≤ (n + 1) * Real.exp (-2 * ε ^ 2 * k) := by
  let σ := (Fintype.equivFin {j // z j ∈ V}).symm
  have := le_gain_pow y (z <| σ ·) r e (fun i => h _ (σ i).2) k
  have t : (sampledSystem₂ ⊤ A ^ k).rank y = (1 / 2) ^ k := by norm_num [exc, r]
  rw [sub_le_comm, adds, t, le_div_iff₀ (by positivity)]
  refine le_trans (by grw [Fintype.card_subtype_le, Fintype.card_fin]) (this.trans (excess_mono₃ (inf_le_inf_left _ (le_meet.2 fun j m => ?_)) le_rfl))
  exact (inf_le (mem_univ (σ.symm ⟨j, m⟩))).trans (by simp)

end

theorem indicator_mem {P : Type} (U : Set P) (z) : U.indicator 1 z ∈ Set.Icc (0 : ℝ) 1 := by by_cases m : z ∈ U <;> simp [m]

@[fun_prop] theorem bdd_indicator {P α : Type} (U : Set P) (z : α → P) : Bdd fun a => U.indicator 1 (z a) := .of_mem fun _ => indicator_mem ..

variable {τ : Scale} {L Ω K : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  (Y : Coordinate W) (F : Far W) [Sited K] {k : ℕ} (s : Multiset Member) (n : ℕ) (U V : Set Lattices.Lat)

def fibre : Samp F.K.Res F.Pt := (s.map fun m => (sampledSystem₂ ⊤ fun z => F.value Y.toRules z m).map red).prod

def loss : ℝ := (F.w.pow n).prod F.w fun a => U.indicator 1 (F.plane a.2) * (1 - adds (fibre Y F s) (F.plane ⁻¹' V) a.1 a.2)

def Apart : Prop := ∃ s, ∀ d : ℕ, Tendsto (fun k : ℕ => loss Y F (k • s) (k ^ d) U V) atTop (𝓝 0)

structure HasShare (m : Member) (C : F.K.Res.Sub Unit) (φ : Lattices.Lat → ℝ) : Prop where
  continuous : Continuous φ
  near : ∀ ε > 0, ∀ᶠ z in F.w.ae, |exc C (red (F.value Y.toRules z m)) - φ (F.plane z)| ≤ ε

variable {Y F s n U V} {U' V' : Set Lattices.Lat}

instance (m) : HasLim (F.value Y.toRules · m) := .of_on Y.countable fun _ => F.on_member ..

theorem loss_nonneg : 0 ≤ loss Y F s n U V := Weight.nonneg _ fun _ => mul_nonneg (indicator_mem ..).1 (sub_nonneg.2 (adds_mem ..).2)

theorem adds_empty (z : Fin n → F.Pt) (y) : adds (fibre Y F s) ∅ z y = 1 := by
  have : 0 < (fibre Y F s).rank y := by
    induction s using Multiset.induction with
    | empty => simp [fibre]
    | cons m s h => rw [fibre, Multiset.map_cons, Multiset.prod_cons, Samp.rank_mul]; exact mul_pos (by simp [Samp.map_sampled]; norm_num [exc, Far.value]) h
  simpa [adds, meet, Samp.rank] using this.ne'

theorem adds_add {s' : Multiset Member} {T V V'} (z : Fin n → F.Pt) (y) (l : T ⊆ V ∪ V') :
    1 - adds (fibre Y F (s + s')) T z y ≤ 1 - adds (fibre Y F s) V z y + (1 - adds (fibre Y F s') V' z y) := by
  have := (adds_mul (fibre Y F s) (fibre Y F s') V V' z y).trans (adds_anti _ _ _ l)
  rw [show fibre Y F (s + s') = fibre Y F s * fibre Y F s' by simp [fibre]]
  nlinarith [(adds_mem (fibre Y F s) V z y).2, (adds_mem (fibre Y F s') V' z y).2]

theorem adds_le_add (s') {V} (z : Fin n → F.Pt) (y) : adds (fibre Y F s) V z y ≤ adds (fibre Y F (s + s')) V z y := by
  linarith [adds_add (Y := Y) (s := s) (s' := s') z y (Set.union_empty V).ge, adds_empty (Y := Y) (s := s') z y]

theorem loss_add_le (s') : loss Y F (s + s') n U V ≤ loss Y F s n U V :=
  Weight.mono _ fun _ => mul_le_mul_of_nonneg_left (sub_le_sub_left (adds_le_add ..) _) (indicator_mem ..).1

namespace Apart

theorem empty_left : Apart Y F ∅ V := ⟨0, by simp [loss]⟩

theorem empty_right : Apart Y F U ∅ := ⟨0, by simp [loss, adds_empty]⟩

theorem mono (h : Apart Y F U V) (a : U' ⊆ U) (b : V' ⊆ V) : Apart Y F U' V' := h.imp fun _ h d => squeeze_zero (fun _ => loss_nonneg) (fun _ => Weight.mono _ fun _ =>
  mul_le_mul (Set.indicator_le_indicator_of_subset a zero_le_one _) (sub_le_sub_left (adds_anti _ _ _ (Set.preimage_mono b)) _)
    (sub_nonneg.2 (adds_mem ..).2) (indicator_mem ..).1) (h d)

theorem of_le {A B} (l : ∀ s s' n, loss Y F (s + s') n A B ≤ loss Y F s n U V + loss Y F s' n U' V') : Apart Y F U V → Apart Y F U' V' → Apart Y F A B
  | ⟨s, h⟩, ⟨s', h'⟩ => ⟨s + s', fun d => squeeze_zero (fun _ => loss_nonneg) (fun k => smul_add k s s' ▸ l ..) (add_zero (0 : ℝ) ▸ (h d).add (h' d))⟩

theorem union_left : Apart Y F U V → Apart Y F U' V → Apart Y F (U ∪ U') V := of_le fun s s' n => by
  grw [← loss_add_le (s := s) s', ← loss_add_le (s := s') s, add_comm s', loss, loss, loss, ← Weight.map_add]
  refine Weight.mono _ fun a => (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (adds_mem ..).2)).trans_eq (add_mul ..)
  simp only [Set.indicator, Pi.one_apply]; grind

theorem union_right : Apart Y F U V → Apart Y F U V' → Apart Y F U (V ∪ V') := of_le fun s s' n => by
  rw [loss, loss, loss, ← Weight.map_add]
  exact Weight.mono _ fun a => (mul_le_mul_of_nonneg_left (adds_add _ _ Set.preimage_union.le) (indicator_mem ..).1).trans_eq (mul_add ..)

theorem of_compact (h : ∀ Λ Λ', Λ ≠ Λ' → ∃ U ∈ 𝓝 Λ, ∃ V ∈ 𝓝 Λ', Apart Y F U V) (u : IsCompact U) (v : IsCompact V) (d : Disjoint U V) : Apart Y F U V := by
  refine u.induction_on (p := (Apart Y F · V)) empty_left (fun _ _ l h => h.mono l le_rfl) (fun _ _ => union_left) fun Λ m => ?_
  refine v.induction_on (p := fun V => ∃ t ∈ 𝓝[U] Λ, Apart Y F t V) ⟨_, univ_mem, empty_right⟩ (fun _ _ l ⟨t, m, h⟩ => ⟨t, m, h.mono le_rfl l⟩)
    (fun _ _ ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, inter_mem a b, (h.mono inf_le_left le_rfl).union_right (k.mono inf_le_right le_rfl)⟩) fun Λ' m' => ?_
  obtain ⟨_, a, _, b, h⟩ := h Λ Λ' (d.ne_of_mem m m')
  exact ⟨_, nhdsWithin_le_nhds b, _, nhdsWithin_le_nhds a, h⟩

end Apart

theorem HasShare.apart {m C φ Λ Λ'} (h : HasShare Y F m C φ) (l : φ Λ' < φ Λ) : ∃ U V, IsOpen U ∧ IsOpen V ∧ Λ ∈ U ∧ Λ' ∈ V ∧ Apart Y F U V := by
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 l) 5
  refine ⟨{x | φ Λ - ε < φ x}, {x | φ x < φ Λ' + ε}, isOpen_lt continuous_const h.1, isOpen_lt h.1 continuous_const, by simpa, by simpa, {m}, fun d => ?_⟩
  have t (d) := (Real.summable_pow_mul_exp_neg_nat_mul d (r := 2 * ε ^ 2) (by positivity)).tendsto_atTop_zero
  refine squeeze_zero (g := fun k : ℕ => ((k ^ d : ℕ) + 1) * Real.exp (-2 * ε ^ 2 * k)) (fun _ => loss_nonneg) (fun k => ?_) (by simpa [add_mul] using (t d).add (t 0))
  generalize k ^ d = n
  refine (Weight.mono_ae _ (g := fun _ => (n + 1) * Real.exp (-2 * ε ^ 2 * k)) (Fixed.ae_prod ?_)).trans (by simp)
  filter_upwards [F.w.ae_pow (h.near ε e)] with z a; filter_upwards [h.near ε e] with y b
  rw [Set.indicator]; split_ifs with i
  swap; exact (zero_mul _).trans_le (by positivity)
  rw [Pi.one_apply, one_mul, show fibre Y F (k • {m}) = (sampledSystem₂ ⊤ fun z => red (F.value Y.toRules z m)) ^ k by simp [fibre, Multiset.nsmul_singleton, Samp.map_sampled]]
  refine le_adds_pow (A := fun z => red (F.value Y.toRules z m)) (C := C) _ z y (fun _ => (red.rk_eq _).trans (F.rk_member ..)) e.le (fun j v => ?_) k
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at v i
  linarith [le_of_abs_le (a j), neg_le_of_abs_le b]

variable (R : S.Realises Y) (u : Fin k → Member)

theorem mean_indicator (m : MeasurableSet U) : (F.w fun z => U.indicator 1 (F.plane z)) = volume.real U :=
  (F.plane_law (measurable_one.indicator m) (bdd_indicator U id)).trans (integral_indicator_one m)

theorem room_sub (x : Point F.K K) (w : Weight F.Pt) [w.IsMean] (V : Fin n → Set Lattices.Lat) :
    (w.pow n fun z => w fun y => U.indicator 1 (F.plane y) * exc (meet (kernel S Y F u x) (F.plane ⁻¹' V ·) z) (kernel S Y F u x y)) =
      room S Y F u V x w - room S Y F u (Fin.snoc V U) x w := by
  rw [room, room, Weight.pow_succ_apply', ← Weight.map_sub]
  generalize kernel S Y F u x = A
  refine Weight.congr _ fun z => .symm <| (congrArg (_ - ·) (w.congr (g := fun y => rk (meet A (F.plane ⁻¹' V ·) z) -
    U.indicator 1 (F.plane y) * exc (meet A (F.plane ⁻¹' V ·) z) (A y)) fun y => ?_)).trans (by simp)
  by_cases m : F.plane y ∈ U <;> simp [m, excess_eq_rank_sub_rank_inf₂] <;> exact congrArg rk (eq_of_forall_le_iff (by simp [Fin.forall_fin_succ', m]))

include R

theorem fibre_eq (f) : fibre Y F s = ((F.sample R f).plain s).map red := by
  induction s using Multiset.induction <;> simp_all [fibre, Sample.member]

theorem hasLim_prodKer : HasLim fun z => prodKer S u (F.value Y.toRules z) := by have := R; unfold prodKer; infer_instance

theorem fibre_univ : have := hasLim_prodKer (F := F) R u; fibre Y F (univ.val.map u) = sampledSystem₂ ⊤ (kernel S Y F u red) := by
  intro _
  have := sample_values_lemma2 S u (x := fun z m => red (F.value Y.toRules z m)) fun _ _ => red.on (R.sites_eq ▸ F.on_member ..)
  simp only [fibre, Multiset.map_map, Function.comp_def, Samp.map_sampled, prod_map_val]
  simpa [prodKer, funext (kernel_red R F u), -Fin.univ_val_map] using this.symm

theorem adds_eq (z : Fin n → F.Pt) (y T) : adds (fibre Y F (univ.val.map u)) T z y = 2 ^ k * exc (meet (kernel S Y F u red) (fun _ => T) z) (kernel S Y F u red y) := by
  have := hasLim_prodKer (F := F) R u
  rw [fibre_univ R, adds_samp_eq_div_excess, excess_of_ge₂ le_top, rk_kernel R]; simp [mul_comm]

theorem loss_eq (m : MeasurableSet U) : loss Y F (univ.val.map u) n U V =
    volume.real U - 2 ^ k * (room S Y F u (fun _ : Fin n => V) red - room S Y F u (Fin.snoc (fun _ : Fin n => V) U) red) := by
  simp only [← room_sub, loss, adds_eq R, mul_one_sub, Weight.prod_apply, Weight.map_sub, mul_left_comm _ (2 ^ k : ℝ), Weight.const_mul, mean_indicator m]; simp

omit R in
theorem exists_tuple (s : Multiset Member) : ∃ (k : _) (u : Fin k → Member), univ.val.map u = s :=
  ⟨_, s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

omit R in
theorem exists_hull (S : GenericSurface Ω) (s : Multiset Member) : ∃ d : ℕ, ∀ᶠ k : ℕ in atTop, (S.prod (k • s)).hull S.const (k ^ d) ≤ k ^ d * (2 / k) := by
  obtain ⟨C, h⟩ := S.entropy
  have all {α : Type} {l : Filter α} {p : Member → α → Prop} (h : ∀ m, ∀ᶠ a in l, p m a) : ∀ᶠ a in l, ∀ m ∈ s, p m a := s.finite_toSet.eventually_all.2 fun m _ => h m
  obtain ⟨t, pos, lo⟩ := ((eventually_gt_atTop (0 : ℝ)).and (all fun m => eventually_all.2 fun i => (tendsto_id.const_mul_atTop (m.pos i)).eventually_ge_atTop 1)).exists
  obtain ⟨D, d, hi⟩ := ((eventually_ge_atTop (1 : ℝ)).and (all fun m => eventually_all.2 fun i => eventually_ge_atTop (m.scale i * t))).exists
  have ge (x : ℝ) : ∀ᶠ k : ℕ in atTop, x ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  refine ⟨2 * C + 2, ?_⟩
  filter_upwards [ge 2, ge (Real.log D), ge (D * D), ge s.card, all fun m => ge (size m.g)] with k two log sq card sz
  have l : (k : ℝ) ≤ k * k := by nlinarith
  have := h ((k • s).map (· * ⟨1, fun _ => .real t⟩)) (fun _ => D) (k * k) (two.trans l) (by simp; gcongr) (fun _ => ⟨d, log.trans l⟩)
    (Multiset.forall_mem_map_iff.2 fun m i => have i := Multiset.mem_of_mem_nsmul i; ⟨by simpa using (sz m i).trans l, fun j => by
      rw [Member.mul_scale, show Member.scale ⟨1, fun _ => .real t⟩ j = t from Leg.coe_real pos]; exact ⟨lo m i j, hi m i j⟩⟩)
    (k ^ (2 * C + 2)) (by positivity)
  rw [← S.act_prod, S.hull_act] at this
  grw [this, sq, div_le_div_of_nonneg_left (by positivity) (by positivity) l]; apply le_of_eq; field_simp; ring

theorem mul_room_sub_le {f} (g : (F.sample R f).IsGeneric F.w) :
    n * (2 ^ k * (room S Y F u (fun _ : Fin n => V) red - room S Y F u (Fin.snoc (fun _ : Fin n => V) V) red)) ≤ (S.prod (univ.val.map u)).hull S.const n := by
  have := hasLim_prodKer (F := F) R u
  let A (z) := if z ∈ F.plane ⁻¹' V then kernel S Y F u red z else ⊤
  have a := mul_share_common_le (w := F.w) (A := A) (n := n)
  have b := ((F.sample R f).isLattice_plain F.w (univ.val.map u)).hull_fibre_sysOver_le (Λ := n) g (S.over_prod _)
  have c : F.w.hull n ⊤ A ≤ F.w.hull n ⊤ (kernel S Y F u red) := F.w.le_hull fun J => by
    refine le_trans (b := exc ⊤ J + n * F.w.share A J) (by apply Weight.hull_le) ?_
    have this (z) : kernel S Y F u red z ≤ A z := by unfold A; split <;> simp
    exact add_le_add_right (mul_le_mul_of_nonneg_left (F.w.mono fun z => excess_mono₃ le_rfl (this z)) n.cast_nonneg) _
  rw [← fibre_eq, fibre_univ R, Samp.hull_sampled (A := kernel S Y F u red), S.rank_prod, Multiset.card_map, card_val, card_fin, one_div_pow, one_div, le_inv_mul_iff₀ (by positivity)] at b
  rw [mean_share_common] at a
  rw [show (Fin.snoc (fun _ => V) V : Fin (n + 1) → _) = fun _ => V from funext (Fin.lastCases (by simp) (by simp)), mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (by unfold room meet; convert a.trans c <;> simp [common, A]) (by positivity)).trans b

variable (S Y F) in
def error (x : Point F.K K) (U : Set Lattices.Lat) (C : K.Sub Unit) : ℝ := F.w fun y => |2 ^ k * exc C (kernel S Y F u x y) - U.indicator 1 (F.plane y)|

variable (S Y F) in
def score (x : Point F.K K) (U : Set Lattices.Lat) (V : Fin n → Set Lattices.Lat) (w : Weight F.Pt := F.w) : ℝ :=
  volume.real U + 2 ^ k * (room S Y F u (Fin.snoc V U) x w - room S Y F u (Fin.snoc V Uᶜ) x w)

theorem error_eq (x : Point F.K K) (m : MeasurableSet U) (C) : error S Y F u x U C = volume.real U +
    2 ^ k * ((F.w fun y => Uᶜ.indicator 1 (F.plane y) * exc C (kernel S Y F u x y)) - F.w fun y => U.indicator 1 (F.plane y) * exc C (kernel S Y F u x y)) := by
  rw [← mean_indicator (F := F) m, ← Weight.map_sub, ← Weight.const_mul, ← Weight.map_add]
  refine F.w.congr fun y => ?_
  have : 2 ^ k * exc C (kernel S Y F u x y) ≤ 1 := by grw [le_top (a := C), excess_of_ge₂ le_top, rk_kernel R]; simp
  by_cases i : F.plane y ∈ U <;> simp [i, abs_of_nonpos (sub_nonpos.2 this), ← sub_eq_add_neg]

theorem mean_error (x : Point F.K K) (m : MeasurableSet U) (V : Fin n → Set Lattices.Lat) :
    (F.w.pow n fun z => error S Y F u x U (meet (kernel S Y F u x) (F.plane ⁻¹' V ·) z)) = score S Y F u x U V := by
  simp only [error_eq R u x m, Weight.map_add, Weight.const_mul, Weight.map_sub, room_sub]; simp [score]

theorem exists_score_lt {f} (g : (F.sample R f).IsGeneric F.w) (h : ∀ Λ Λ', Λ ≠ Λ' → ∃ U ∈ 𝓝 Λ, ∃ V ∈ 𝓝 Λ', Apart Y F U V) (m : MeasurableSet U) {ε} (e : 0 < ε) :
    ∃ k > 0, ∃ n > 0, ∃ (u : Fin k → Member) (V : Fin n → _), (∀ j, MeasurableSet (V j)) ∧ score S Y F u red U V < ε := by
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt e 4
  obtain ⟨A, a, ca, va⟩ := m.exists_isCompact_sdiff_lt (measure_ne_top volume _) (ε := .ofReal δ) (by simpa)
  obtain ⟨B, b, cb, vb⟩ := m.compl.exists_isCompact_sdiff_lt (measure_ne_top volume _) (ε := .ofReal δ) (by simpa)
  obtain ⟨s, h⟩ := Apart.of_compact h ca cb (disjoint_compl_right.mono a b)
  obtain ⟨d, hull⟩ := exists_hull S (s + {1})
  obtain ⟨j, j0, h, hull, l⟩ := ((eventually_gt_atTop 0).and <| ((h d).eventually_le_const p).and <| hull.and <|
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_le_const p).exists
  obtain ⟨k, u, eq⟩ := exists_tuple (j • (s + {1}))
  refine ⟨k, by have := congrArg Multiset.card eq; simp at this; subst this; positivity, j ^ d, pow_pos j0 d, u, fun _ => B, fun _ => cb.measurableSet, ?_⟩
  grw [← loss_add_le (j • {1}), ← smul_add, ← eq, loss] at h
  grw [l, ← eq, ← Nat.cast_pow, ← mul_room_sub_le (V := B) R u g, mul_le_mul_iff_right₀ (by positivity), ← room_sub] at hull
  let ω := (F.w.pow (j ^ d)).prod F.w
  let G (a : (Fin (j ^ d) → F.Pt) × F.Pt) := adds (fibre Y F (univ.val.map u)) (F.plane ⁻¹' B) a.1 a.2
  have : Bdd G := bdd_adds ..
  replace hull : (ω fun a => B.indicator 1 (F.plane a.2) * G a) ≤ δ := by
    simpa only [ω, G, adds_eq R, Weight.prod_apply, mul_left_comm _ (2 ^ k : ℝ), Weight.const_mul] using hull
  have rare {D} (m : MeasurableSet D) (l : volume D < .ofReal δ) : (ω fun a => D.indicator 1 (F.plane a.2)) ≤ δ := by
    simpa [ω, mean_indicator m] using! (ENNReal.toReal_lt_of_lt_ofReal l).le
  have key := ω.mono (f := fun a => |G a - U.indicator 1 (F.plane a.2)|) (g := fun a => A.indicator 1 (F.plane a.2) * (1 - G a) +
    B.indicator 1 (F.plane a.2) * G a + (U \ A).indicator 1 (F.plane a.2) + (Uᶜ \ B).indicator 1 (F.plane a.2)) fun z => by
      have : G z ∈ Set.Icc 0 1 := adds_mem ..
      have a := @a (F.plane z.2); have b := @b (F.plane z.2)
      simp only [Set.indicator, Pi.one_apply]; generalize G z = x, F.plane z.2 = Λ at this a b ⊢; clear * - this a b; split_ifs <;> grind
  simp only [ω.map_add] at key
  rw [← mean_error R u red m]; simp only [error, ← adds_eq R]
  exact key.trans_lt (by linarith [rare (m.diff ca.measurableSet) va, rare (m.compl.diff cb.measurableSet) vb])

end RankTwoForms.Points.Separate
