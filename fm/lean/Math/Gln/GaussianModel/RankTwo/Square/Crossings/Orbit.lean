import Gln.GaussianModel.RankTwo.Square.Crossings.Defs
import Gln.GaussianModel.RankTwo.Square.Crossings.Main
import Gln.GaussianModel.RankTwo.Square.Crossings.ValuesPerPrime
import Gln.GaussianModel.RankTwo.Square.NormalClosure.StripEnergy

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Graphs Lin.Sub Sheaf Filter Topology MeasureTheory Set
open Real (exp log)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {ι : Type} [Finite ι]
  {p : RayPrime} {v v' : L.Place} {s : Posn} {u u' α β θ : ℝ} {S : Set Site} {X Y A B : L.Sub Unit}

private def deeper (X Y A B : L.Sub Unit) (v : L.Place) : ℝ := rk X + rk Y -
  rk ((val v ((X.prod Y).prod (A.prod B) ⊓ .ker (Mat.comp (.fst + .snd) .snd - Mat.comp (.fst + .snd) .fst))).map .fst)

section
variable (x : (Bdl ⊓ On Sᶜ) X) (y : (Bdl ⊓ On Sᶜ) Y) (a : (Bdl ⊓ On S) A) (b : (Bdl ⊓ On S) B)
include x y a b

private theorem ae_deeper : ∀ᵐ v, ∀ d, (excessAtDepth A B v d = 0 → (1 - rk B) * (rk Y + excessAtDepth X Y v d) ≤ deeper X Y A B v) ∧
    (excessAtDepth A B v d = 1 - rk B → deeper X Y A B v ≤ (1 - rk B) * (rk Y + excessAtDepth X Y v d)) := by
  have e {ι : Type} [Finite ι] {W V : L.Sub ι} (f : Mat ι Unit) (w : (Bdl ⊓ On Sᶜ) W) (u : (Bdl ⊓ On S) V) :
      ∀ᵐ v, rk ((val v (W.prod V ⊓ .ker (f.comp .snd - f.comp .fst))).map .fst) = rk W - less f W V v := by
    filter_upwards [tail_inf_comap f w.1 (Lies.apart_compl (Class.map (f := f) _ (lies_sheaf u.2)) (lies_sheaf w.2)),
      ae_tail_zero (sheaf W ⊓ ((sheaf V).map f).comap f)] with v h k
    have := share_map v .fst (Bdl.inf (Bdl.prod w.1 u.1) (Bdl.comap (f := f.comp .snd - f.comp .fst) Bdl.bot))
    rw [sheaf_inf (Bdl.prod w.1 u.1) (Bdl.comap Bdl.bot), sheaf_prod w.1 u.1, sheaf_ker, show Lin.Sub.map _ _ = sheaf W ⊓ ((sheaf V).map f).comap f by
      ext; simp [(Equiv.sumArrowEquivProdArrow ..).exists_congr_left, sub_eq_zero]; grind] at this
    rw [less]; linarith
  filter_upwards [e (.fst + .snd) (Class.prod _ x y) (Class.prod _ a b)] with v e d
  have t {X Y : L.Sub Unit} (x : Bdl X) (y : Bdl Y) a : tail (sheaf X ⊔ sheaf Y) v a = 1 - rk Y - excessAtDepth X Y v a := by simp [excAt_eq x y]
  have := less_bounds (law (sheaf X ⊔ sheaf Y) v) (law (sheaf A ⊔ sheaf B) v) (.ofReal d)
  rw [← ENNReal.ofReal_zero, ← tail, ← tail, ← tail, t x.1 y.1, t a.1 b.1, t a.1 b.1] at this
  rw [deeper, e, less, map_prod_sheaf x.1 y.1, map_prod_sheaf a.1 b.1, rk_prod]
  constructor <;> intro z <;> rw [z] at this <;>
    linarith [this.1, this.2, mul_nonneg (add_nonneg (rk_nonneg Y) (excAt_nonneg X Y v d)) (excAt_nonneg A B v 0)]

private theorem deeper_mem (o : Q.OnOrbit p v u) (h : ∀ v u, Q.OnOrbit p v u → excessAtDepth A B v (α * u) = 0 ∧ excessAtDepth A B v (β * u) = 1 - rk B) {c d : ℝ}
    (n : 0 ≤ c) (l : c < α * u) (n' : 0 ≤ β) (l' : β * u < d) :
    deeper X Y A B v ∈ Icc ((1 - rk B) * (rk Y + excessAtDepth X Y v c)) ((1 - rk B) * (rk Y + excessAtDepth X Y v d)) := by
  obtain ⟨c', c₁, c₂⟩ := exists_between l
  obtain ⟨d', d₁, d₂⟩ := exists_between l'
  let D a b v := (excessUpToDepth X Y v b - excessUpToDepth X Y v a) / (b - a)
  have mem {a b} (n : 0 ≤ a) (l : a < b) v : excessAtDepth X Y v a ≤ D a b v ∧ D a b v ≤ excessAtDepth X Y v b :=
    (excTo_sub_mem X Y v n l.le).imp (le_div_iff₀' (sub_pos.2 l)).2 (div_le_iff₀' (sub_pos.2 l)).2
  replace n' := (mul_nonneg n' o.unit_pos.le).trans d₁.le
  have : 0 ≤ 1 - rk B := by simpa using rk_le_card B
  have := continuous_excTo_place X Y
  have : Continuous (deeper X Y A B) := by unfold deeper; fun_prop
  suffices v ∈ {v | (1 - rk B) * (rk Y + D c c' v) ≤ deeper X Y A B v ∧ deeper X Y A B v ≤ (1 - rk B) * (rk Y + D d' d v)} from
    ⟨by grw [(mem n c₁ v).1, this.1], by grw [this.2, (mem n' d₂ v).2]⟩
  refine IsClosed.mem_of_tendsto (b := 𝓝 v ⊓ ae volume) (.and (isClosed_le (by fun_prop) this) (isClosed_le this (by fun_prop))) (tendsto_id.mono_left inf_le_left) ?_
  filter_upwards [((ae_deeper x y a b).and (Q.ae_onOrbit p)).filter_mono inf_le_right, o.tendsto_ord.eventually (lt_mem_nhds o.unit_pos),
    (o.tendsto_ord.const_mul α).eventually (lt_mem_nhds c₂), (o.tendsto_ord.const_mul β).eventually (gt_mem_nhds d₁)] with v ⟨k, o⟩ pos l l'
  replace h := h v _ (o (pos_of_mul_pos_right pos (log_prime_pos p).le))
  exact ⟨by grw [id, (mem n c₁ v).2, monotone_excAt X Y v l.le, (k _).1 h.1], by grw [id, (k _).2 h.2, monotone_excAt X Y v l'.le, (mem n' d₂ v).1]⟩

end

variable (Q) in
private theorem fin_band_posFlow {h a b : ℝ} (n : 0 ≤ h) : Q.curve.square.Fin (intervalSlab posFlow h a b) := by
  refine Eq.subst (motive := Q.curve.square.Fin) (funext fun z => ?_) (Q.tame_slabStrip (ξ := (a, 0)) (a := b - a) (b := 2) n)
  simp [slabStrip_apply, intervalSlab_apply, (Posn.norm_turn_le _).trans_lt two_inv_lt_one]; congr

variable (Q) in
private theorem exists_gauge (p) (n : 0 ≤ α) (l : α < β) (X Y : L.Sub Unit) : ∃ (S : Set Site) (A B : L.Sub Unit), On Sᶜ X ∧ On Sᶜ Y ∧ Θ.field A ∧ Θ.field B ∧
    (Bdl ⊓ On S) A ∧ (Bdl ⊓ On S) B ∧ 0 < 1 - rk B ∧ ∀ (t : Posn) v u, Q.OnOrbit p v u →
      excessAtDepth (Θ.tr t A) (Θ.tr t B) v (exp t.1 * α * u) = 0 ∧ excessAtDepth (Θ.tr t A) (Θ.tr t B) v (exp t.1 * β * u) = 1 - rk (Θ.tr t B) := by
  obtain ⟨y, l₁, l₂⟩ := exists_between l
  have y₀ := n.trans l₁.le
  obtain ⟨δ, pos, small, lt⟩ := ((eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by simp)).and (ContinuousAt.eventually_lt
    (f := fun δ => exp δ * (δ + (δ + y * exp δ))) (g := fun _ => β) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  have h : 0 ≤ δ + y * exp δ := by positivity
  have m h t : Rules.mass (disc posFlow h δ t) = 2 * δ * h := by rw [mass_intervalSlab] <;> linarith
  obtain ⟨F, ox, oy, w⟩ := ((Cross.wide_off X).and ((Cross.wide_off Y).and (Cross.wide_gt (C := Q.curve.square) (2 * δ * δ + 2 * δ * (δ + y * exp δ))))).exists
  have r t : F.width * (1 - rk (F.K (disc posFlow δ δ t))) = 2 * δ * δ := by
    rw [mul_sub, rk_K_eq F (isProfile_band pos.le) ((m ..).trans_le (le_of_add_le_of_nonneg_left w.le (by positivity))), m]; ring
  refine ⟨_, F.K (disc posFlow (δ + y * exp δ) δ (log p)), F.K (disc posFlow δ δ 0), ox, oy, Q.mem_of_alg (F.alg_K _), Q.mem_of_alg (F.alg_K _),
    ⟨F.bundle_kernel_of_finite (Q.fin_band_posFlow h), F.on_K _⟩, ⟨F.bundle_kernel_of_finite (Q.fin_band_posFlow pos.le), F.on_K _⟩, pos_of_mul_pos_right (by rw [r]; positivity) F.width_pos.le, fun t v u o => ?_⟩
  rw [Q.tr_eq_curve_tr t (F.alg_K _), Q.tr_eq_curve_tr t (F.alg_K _), tr_disc F h, tr_disc F pos.le, posFlow.pos_eq, posFlow.out_of, add_zero t.1]
  generalize t.1 = t
  have a : IsProfile (disc posFlow _ δ (t + log p)) := isProfile_band h; have b : IsProfile (disc posFlow δ δ t) := isProfile_band pos.le
  have k : Rules.mass (disc posFlow δ δ t ⊔ disc posFlow (δ + y * exp δ) δ (t + log p)) ≤ F.width := by
    linarith [Rules.mass_sup_add_inf b a, Rules.mass_nonneg (b.inf a), m δ t, m (δ + y * exp δ) (t + log p)]
  have := o.unit_pos
  refine ⟨excTo_eq_zero.1 ((vanishes_iff F b a k).1 (o.vanishes_disc pos.le y₀)) _ ⟨by positivity, ?_⟩, mul_left_cancel₀ F.width_pos.ne' ?_⟩
  · rw [mul_comm u, mul_comm y]; gcongr
  rw [excAt_kernel F b a k, r, m, mul_comm _ u, mul_comm _ β, o.crossTail_disc pos.le h small lt, sub_zero]

private theorem exists_bdl_tendsto {X : L.Sub ι} (x : Θ.field X) : ∃ B : ℕ → L.Sub ι, (∀ n, Θ.field (B n) ∧ Bdl (B n)) ∧ Tendsto B atTop (𝓝 X) := by
  let K : SubField L := ⟨(Θ.field.toClass ⊓ Bdl).closure, Class.closed_closure _, fun g _ h => by
    obtain ⟨B, b, t⟩ := Class.closure_iff_seq.1 h
    exact Class.closure_iff_seq.2 ⟨_, fun n => ⟨Θ.field.perm_mem g (b n).1, by simpa using (b n).2⟩, ((perm g).continuous.tendsto _).comp t⟩⟩
  exact Class.closure_iff_seq.1 ((fieldOf_le (F := K)).2 ⟨fun _ _ _ n => subset_closure ⟨Θ.neutral_mem n, Neutral.bdl n⟩,
    fun t => subset_closure ⟨Θ.mem t, (Θ.ht_le.choose_spec t).1⟩⟩ x)

namespace SameValues
variable (h : SameValues Θ v v' s)
include h

theorem symm : SameValues Θ v' v (-s) := fun X Y x y => by rw [h _ _ (Θ.tr_mem _ x) (Θ.tr_mem _ y), Θ.tr_tr_neg s x, Θ.tr_tr_neg s y]

theorem dist_eq (Q : Square Θ) [Nonempty ι] {X Y : L.Sub ι} (x : Θ.field X) (y : Θ.field Y) :
    dist (val v' X) (val v' Y) = dist (val v (Θ.tr s X)) (val v (Θ.tr s Y)) := by
  obtain ⟨Φ, p, n, k⟩ := Q.exists_pack_tr x y
  obtain ⟨x, i, a⟩ := k X (by simp); obtain ⟨y, j, b⟩ := k Y (by simp)
  simpa [(a s).2, (b s).2, dist_val_pack p n i j, dist_val_pack p n (a s).1 (b s).1, Nat.card_pos.ne'] using h _ _ x y

theorem rk_map_eq (Q : Square Θ) [Nonempty ι] {κ : Type} [Finite κ] (f : Mat ι κ) {X : L.Sub ι} (x : Θ.field X) :
    rk ((val v' X).map f) = rk ((val v (Θ.tr s X)).map f) := by
  have n : Neutral (ker f : L.Sub ι) := Class.comap _ (Class.bot _)
  have e (v : L.Place) (X : L.Sub ι) : 2 * rk ((val v X).map f) = dist (val v X) (val v (ker f)) + rk X - rk (ker f : L.Sub ι) := by
    rw [← (val v).rk_eq X, ← (val v).rk_eq (ker f), show val v (ker f) = ker f from (val_comap v f (Class.bot _)).trans (by rw [Lax.map_bot]), dist_eq_rk]
    linarith [rk_sup_add_inf (val v X) (ker f), rk_exact f (val v X)]
  have := h.dist_eq Q x (Θ.neutral_mem n)
  rw [Θ.tr_neutral s n] at this
  linarith [e v' X, e v (Θ.tr s X), (Θ.tr s).rk_eq x]

variable [HasCopies L] (o : Q.OnOrbit p v u) (o' : Q.OnOrbit p v' u')
include o o'

private theorem excessAt_le_tr_of_bdl (n : 0 ≤ θ) (x : Θ.field X) (y : Θ.field Y) (bx : Bdl X) (bY : Bdl Y) :
    excessAtDepth X Y v' (θ * u') ≤ excessAtDepth (Θ.tr s X) (Θ.tr s Y) v (exp s.1 * θ * u) := by
  have := o.unit_pos; have := o'.unit_pos
  refine ge_of_tendsto ((continuousWithinAt_excessAtDepth ..).mono Ioi_subset_Ici_self) (eventually_mem_nhdsWithin.mono fun d l => ?_)
  obtain ⟨β, l, l₃⟩ := (ContinuousAt.eventually_lt (f := (exp s.1 * · * u)) (g := fun _ => d) (x₀ := θ) (by fun_prop) (by fun_prop) l).exists_gt
  obtain ⟨α, l₁, l₂⟩ := exists_between l
  obtain ⟨S, A, B, ox, oy, a, b, oa, ob, pos, k⟩ := Q.exists_gauge p (n.trans l₁.le) l₂ X Y
  have tr {S} {X : L.Sub Unit} (x : Θ.field X) (o : (Bdl ⊓ On S) X) : (Bdl ⊓ On S) (Θ.tr s X) := ⟨Θ.bundle_transport s x o.1, Θ.on_tr s x o.2⟩
  have := n.trans_lt l; have := n.trans_lt l₁
  have lo := (deeper_mem (α := α) (β := β) (c := θ * u') ⟨bx, ox⟩ ⟨bY, oy⟩ oa ob o' (by simpa [Θ.tr_zero a, Θ.tr_zero b] using k 0)
    (by positivity) (by gcongr) (by positivity) (lt_add_one _)).1
  have hi := (deeper_mem (tr x ⟨bx, ox⟩) (tr y ⟨bY, oy⟩) (tr a oa) (tr b ob) o (k s) le_rfl (by positivity) (by positivity) l₃).2
  have xy := Θ.field.prod x y; have ab := Θ.field.prod a b
  have e : deeper X Y A B v' = deeper (Θ.tr s X) (Θ.tr s Y) (Θ.tr s A) (Θ.tr s B) v := by
    rw [deeper, deeper, h.rk_map_eq Q _ (Class.inf _ (Class.prod _ xy ab) (Class.comap _ (Class.bot _))), (Θ.tr s).rk_eq x, (Θ.tr s).rk_eq y,
      (Θ.tr s).map_inf (Class.prod _ xy ab) (Class.comap _ (Class.bot _)), (Θ.tr s).map_prod xy ab, (Θ.tr s).map_prod x y, (Θ.tr s).map_prod a b,
      Θ.tr_neutral s (Class.comap _ (Class.bot _))]
  rw [← e, (Θ.tr s).rk_eq y, (Θ.tr s).rk_eq b] at hi
  simpa using le_of_mul_le_mul_left (lo.trans hi) pos

private theorem excAt_le_excAt_translate (n : 0 ≤ θ) {X Y : L.Sub ι} (x : Θ.field X) (y : Θ.field Y) :
    excessAtDepth X Y v' (θ * u') ≤ excessAtDepth (Θ.tr s X) (Θ.tr s Y) v (exp s.1 * θ * u) := by
  cases isEmpty_or_nonempty ι
  · exact ((excessAt_le_excess ..).trans_eq (excess_eq_zero₂.2 fun x _ => by simp [Subsingleton.elim x 0])).trans (excAt_nonneg ..)
  obtain ⟨A, a, t⟩ := exists_bdl_tendsto x; obtain ⟨B, b, t'⟩ := exists_bdl_tendsto y
  refine le_of_tendsto_of_tendsto' (tendsto_excAt t t' _ _) (tendsto_excAt (((Θ.tr s).tendsto_iff (.of_forall fun n => (a n).1) x).2 t)
    (((Θ.tr s).tendsto_iff (.of_forall fun n => (b n).1) y).2 t') _ _) fun m => ?_
  obtain ⟨a, ba⟩ := a m; obtain ⟨b, bb⟩ := b m
  obtain ⟨Φ, p, c, k⟩ := Q.exists_pack_tr a b
  obtain ⟨x, i, e⟩ := k (A m) (by simp); obtain ⟨y, j, f⟩ := k (B m) (by simp)
  have := h.excessAt_le_tr_of_bdl o o' n x y (Class.pack _ (Neutral.bdl c) ba) (Class.pack _ (Neutral.bdl c) bb)
  rwa [(e s).2, (f s).2, excAt_pack p c ba bb i j, excAt_pack p c (Θ.bundle_transport s a ba) (Θ.bundle_transport s b bb) (e s).1 (f s).1,
    div_le_div_iff_of_pos_right (mod_cast Nat.card_pos)] at this

theorem excTo_eq (θ) {X Y : L.Sub ι} (x : Θ.field X) (y : Θ.field Y) :
    excessUpToDepth X Y v' (θ * u') / (θ * u') = excessUpToDepth (Θ.tr s X) (Θ.tr s Y) v (exp s.1 * θ * u) / (exp s.1 * θ * u) := by
  have pos := mul_pos (Real.exp_pos s.1) o.unit_pos
  rw [mul_comm θ, mul_right_comm, excessUpToDepth_mul _ _ _ o'.unit_pos, excessUpToDepth_mul _ _ _ pos, mul_div_mul_left _ _ pos.ne', mul_div_mul_left _ _ o'.unit_pos.ne']
  refine congrArg (· / θ) (setIntegral_congr_fun measurableSet_Ioc fun θ ⟨n, _⟩ => ?_)
  rw [mul_comm u', mul_right_comm]
  exact (h.excAt_le_excAt_translate o o' n.le x y).antisymm (by
    simpa [Θ.tr_neg_tr, x, y, Real.exp_neg] using h.symm.excAt_le_excAt_translate (θ := exp s.1 * θ) o' o (by positivity) (Θ.tr_mem s x) (Θ.tr_mem s y))

end SameValues

instance [HasCopies L] : Q.OneOrbit where
  same h h' := ((Q.onOrbit h).exists_same (Q.onOrbit h')).imp fun _ k _ _ _ _ θ => k.excTo_eq (Q.onOrbit h) (Q.onOrbit h') θ
  periodic θ h x y s := by
    have o := Q.onOrbit h
    have := o.same_period.excTo_eq o o (exp s.1 * θ) (Θ.tr_mem s x) (Θ.tr_mem s y)
    rwa [Θ.tr_tr _ _ x, Θ.tr_tr _ _ y, mul_left_comm, ← mul_assoc, ← Real.exp_add, eq_comm, ← Prod.fst_add] at this
  period h := (Q.onOrbit h).period
  moved := .of_forall fun p v h => ⟨log p / 2, fun z m e => by
    obtain ⟨n, k⟩ := (Q.onOrbit h).length.dvd z (Q.curve.mem_stab.2 fun _ _ B b => Q.tr_eq_curve_tr (posFlow.out z) b ▸ m _ B (Q.mem_of_alg b))
    have : (2 * n : ℝ) = 1 := mul_right_cancel₀ (log_prime_pos p).ne' (by linarith)
    norm_cast at this; omega⟩

end RankTwoForms.Square
