import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.FormTranslatesVote
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.BoundedTranslations
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.AlgebraicReading

noncomputable section
namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Filter Topology Finset Filling Filling.FilledFibreForms Cover.Flags Canonical.Map
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (std deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n m : ℕ} [n.AtLeastTwo]
set_option linter.unusedSectionVars false

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] (T : Y.Toric Γ) {D E F : Filling.Divisor n} {v w : Fin 2 → ℝ} {a f μ : Y.Pt → Bop K}
  {t θ N ε : ℝ} {U : Set Site} {x : Γ × SL(n, ℚ_[ℓ])}

theorem vanishes_move (h : Y.gauss.Vanishes D t a) (g : Γ) : Y.gauss.Vanishes D t (a ∘ T.move (g, 1)) :=
  (Y.gauss.vanishes_iff_length ((T.keeps g).mem h.mem)).2 fun s => ((T.keeps g).length _ _ h.mem).trans ((Y.gauss.vanishes_iff_length h.mem).1 h s)

theorem near_range {z b} (h : Y.Acts D F a) (k : Y.Acts E F f) (m : z ∈ Y.forms (E - D)) (deep : Y.gauss.Vanishes (F - D) θ b) (e : b =ᶠ[Y.large] f * z - a) :
    (Y.act D F a).act (Y.gauss.lattice D) ≤ sub (Y.act E F f).range ⊔ twist θ (Y.gauss.lattice F) := by
  obtain ⟨g, fix, off⟩ := Y.exists_perm_off Y.countable (a := (cond · a f)) (b := fun _ : Unit => z) (Bool.rec ⟨_, k.mem⟩ ⟨_, h.mem⟩) (Bool.rec k.off h.off) fun _ => ⟨_, m⟩
  have acts : Y.Acts D E (g • z) := ⟨Y.perm_mem g m, off ()⟩
  replace deep := (deep.congr (sub_mem (Y.mul_mem' k.mem m) h.mem) e).perm g
  rw [smul_sub, smul_mul', show g • a = a from fix true, show g • f = f from fix false] at deep
  rw [← sub_sub_cancel (f * g • z) a, (k.mul acts).act_sub ((k.mul acts).sub h), k.act_mul acts]
  exact (act_sub_le ..).trans (sup_le_sup (by rw [act_comp, ← act_sub]; exact act_mono _ (by simp)) (Y.gauss.act_le deep ((k.mul acts).sub h).off))

theorem Form.len_saturated (h : Form Y w f) (p : 0 ≤ θ) : len (whole Y v ⊓ sub (Y.act (std n (v - w)) (std n v) f).range) (mult Y w v f ⊔ twist θ (whole Y v)) ≤
    rk (Y.frame (std n (v - w))) * (θ - Y.gauss.length 0 θ f) := by
  have acts := h.acts (sub_add_cancel v w)
  have a := len_eq_of_le_left (le_inf (h.mult_le (v := v)) ((act_mono _ (show _ ≤ sub ⊤ by simp)).trans (act_sub ..).le)) _ (inf_le_left.trans_within ⟨θ, le_rfl⟩)
  have b := Y.gauss.le_len_act (D := std n (v - w)) (E := std n v) (by simpa using h.int) h.off θ
  have c := len_le_mul_rk p ((twist θ).mono (inf_le_left (a := whole Y v) (b := sub (Y.act (std n (v - w)) (std n v) f).range)))
  grw [rk_mono (span_le_iff.2 inf_le_right), (congrArg rk acts.image_frame.symm).trans_le (Lin.Map.rk_image_le ..)] at c
  simp only [Frames.List.depth, map_sub (Y.gauss.height), flat, neg_zero, sub_zero] at b
  rw [← mult] at b; linarith

theorem Form.len_perm (h : Form Y w f) {J S} {σ : Equiv.Perm Site} (lies : Lies S J) (c : S.Countable) (u : U.Countable) (o : ∀ y, (f y).On U) (d : Disjoint (Y.sites ∪ S) U)
    (d' : Disjoint (Y.sites ∪ S) (σ '' U)) : len (whole Y v) (mult Y w v (σ • f) ⊔ J) = len (whole Y v) (mult Y w v f ⊔ J) := by
  obtain ⟨g, fix, e⟩ := Site.exists_glue₂ (Y.countable.union c) u 1 σ d (by simpa using d')
  have a : σ • f = g • f := funext fun y => by
    rw [Pi.smul_apply, Pi.smul_apply, ← inv_smul_eq_iff, ← mul_smul]; exact (o y).fixed fun s m => by simp [← e s m]
  have b (v) : move g (whole Y v) = whole Y v := let ⟨_, l, _, h⟩ := Y.gauss.lies_lattice (std n v); h g fun s m => fix s (.inl (l m))
  obtain ⟨_, l, _, k⟩ := lies
  rw [← len_move g _ (mult Y w v f ⊔ J), Hom.map_sup, k g fun s m => fix s (.inr (l m)), a, mult, mult, move_act, b, b,
    Y.act_perm (h.acts (sub_add_cancel ..)).mem h.off fun s m => fix s (.inl m)]

def translates (H : Set Γ) (m : ℕ) (U : Set Site) (w : Fin 2 → ℝ) (a : Y.Pt → Bop K) : Set (Y.Pt → Bop K) :=
  {f | Form Y w f ∧ ∃ (x : Γ × SL(n, ℚ_[ℓ])) (c : ℝ) (μ : _), x.1 ∈ H ∧ Bound m x.2 ∧ |c| ≤ m ∧ Level Y (std n w - (std n w).mapDomain (x.2 • ·)) μ ∧
    (∀ y, (μ y).On U) ∧ pw c * a ∘ T.move x * μ = f}

end

variable {I : Type*} {l : Filter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {Γ : I → Type} [∀ i, Group (Γ i)] {T : ∀ i, (Y i).Toric (Γ i)}
  {w : I → Fin 2 → ℝ} {θ : I → ℝ} {U : I → Set Site} {H : ∀ i, Set (Γ i)} {t : I → ℕ} {F : ∀ i, (Y i).Pt → Bop (K i)} {size : Fin 2 → ℝ} {k : Fin 2} {W b γ : ℝ}

set_option maxHeartbeats 600000 in
theorem eventually_kleiman (ps : ∀ k, 0 < size k) (pW : 0 < W) (pb : 0 ≤ b) (pγ : 0 < γ) (toric : ∀ i, (T i).size = size ∧ (T i).Ergodic)
    (mixes : ∀ γ > 0, ∀ᶠ i in l, ∃ (m : ℕ) (g : Fin (m + 1) → _), (Y i).Mixes γ (fun j => (T i).move (g j, 1)) ∧ ∀ j, g j ∈ H i) (far : Tendsto t l atTop) (deep : Tendsto θ l atTop)
    (small : Tendsto (w · (k + 1)) l (𝓝[>] 0)) (sites : ∀ i, (U i).Countable ∧ (U i).Infinite ∧ Disjoint (Y i).sites (U i))
    (unit : ∀ ε > 0, ∀ᶠ i in l, w i k = W ∧ (Y i).gauss.Integral (std n (w i)) (F i) ∧ (∀ y, (F i y).On (U i)) ∧ (1 - ε) * θ i ≤ (Y i).gauss.length 0 (θ i) (F i)) :
    ∀ᶠ J in atTop, ∀ e > 0, ∀ᶠ i in l, Kleiman (Y i) (θ i) (w i) (step k b (w i) J) γ (θ i * (Y i).unit * e) (U i) (translates (T i) (H i) (t i) (U i) (w i) (F i)) := by
  obtain ⟨ρ, pρ, rare⟩ := exists_pos_mul_lt (lt_min pγ one_pos) 37
  rw [lt_min_iff] at rare
  obtain ⟨N, pN, sharp⟩ := exists_keep n (ρ := ρ / 3) (by positivity)
  obtain ⟨r, m₀, g, uni, walls⟩ := exists_walls n k pρ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((r + n) * (N + 1))] with J high e pe
  have pn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have other (l) : l = k ∨ l = k + 1 := by omega
  have ne : k + 1 ≠ k := by omega
  have tends : Tendsto w l (𝓝 (Pi.single k W)) := tendsto_pi_nhds.2 fun j => by
    rcases other j with rfl | rfl
    exacts [tendsto_const_nhds.congr' ((unit 1 one_pos).mono fun _ h => by simp [h.1]), by simpa [ne] using small.mono_right nhdsWithin_le_nhds]
  have near (f : _ → ℝ) {x} (h : f (Pi.single k W) < x) (c : Continuous f) := ((c.tendsto _).comp tends).eventually_le_const h
  obtain ⟨V, big⟩ := exists_gt (bulk n (step k b (Pi.single k W) J))
  have pV : 0 ≤ V := big.le.trans' (by unfold bulk; positivity)
  obtain ⟨ε, pε, tiny⟩ := exists_pos_mul_lt pe (11 * V + 2)
  let gap (w η) := |bulk n (step k b w J - ((N + 1) * W - n * η) • Pi.single k 1) - bulk n (step k b w J - (N + 1) • w)|
  obtain ⟨η, ⟨pη, thin⟩, close⟩ := (Eventually.and (Ioc_mem_nhdsGT (show 0 < min (min 1 ε) ((N + 1) * W / n) by positivity))
    (((Continuous.tendsto (f := gap (Pi.single k W)) (by unfold gap; fun_prop) 0).eventually_lt_const (u := ε) (by simpa [gap, ← Pi.single_smul])).filter_mono nhdsWithin_le_nhds)).exists
  simp only [le_min_iff, le_div_iff₀' pn] at thin
  obtain ⟨δ, pδ, Θ, pΘ, large, corner⟩ := exists_corner n ps k pρ (by linarith) ⟨pη, thin.1.1⟩ thin.2 ((r * (2 * cost size m₀ (step k b (Pi.single k W) J)) + 1) / ε)
  obtain ⟨m, corner⟩ := corner.exists
  obtain ⟨C, pC⟩ := exists_gt (cost size m (Pi.single k W))
  obtain ⟨N', pN', sharp'⟩ := exists_keep n pε
  obtain ⟨p, many⟩ := exists_nat_ge (1 / (ε * (6 * ρ)))
  filter_upwards [unit ε pε, unit (ρ / 3) (by positivity), mixes (6 * ρ * ε) (by positivity), small (Ioc_mem_nhdsGT (show 0 < δ / (N + 1) by positivity)),
    near (fun w => bulk n (step k b w J)) big (by unfold step; fun_prop), near (gap · η) close (by unfold gap step; fun_prop),
    near (fun w => r * (2 * cost size m₀ (step k b w J))) ((lt_add_one _).trans_le ((div_le_iff₀ pε).1 large)) (by unfold cost step; fun_prop),
    near (cost size m) pC (by unfold cost; fun_prop), deep.eventually_ge_atTop Θ, deep.eventually_ge_atTop ((2 * N' + 14) * C / ε), far.eventually_ge_atTop m,
    far.eventually_ge_atTop ⌈2 * C⌉₊] with i ⟨eW, int, on, long⟩ ⟨_, _, _, rank⟩ ⟨q, s, mix, mem⟩ ⟨pw', small⟩ big close large pC deep deeper far farther
  obtain ⟨rfl, erg⟩ := toric i
  obtain ⟨count, infinite, off⟩ := sites i
  simp only [Function.comp, gap] at big close large pC pw' small
  have pos (j) : 0 < w i j := by rcases other j with rfl | rfl; exacts [eW ▸ pW, pw']
  have nef : 0 ≤ w i := (pos · |>.le)
  have pθ := pΘ.trans_le deep
  have ample : (std n (w i)).Ample := by simpa [Filling.Divisor.Ample] using pos
  obtain ⟨c, mc, oc, sat, share⟩ : ∃ c ∈ (Y i).forms (N • std n (w i)), Off (Y i).sites c ∧ (Y i).gauss.Integral (std n ((N + 1) • w i)) (F i * c) ∧ 1 - ρ ≤ share (Y i).gauss 1 (F i * c) := by
    obtain ⟨c, mc, sat, share⟩ := Fibre.exists_saturated int.mem (ample.smul pN) (ε := ρ / 3) (by positivity)
    obtain ⟨g, fix, oc⟩ := (Y i).exists_perm_off (Y i).countable (a := fun _ : Unit => F i) (b := fun _ : Unit => c) (fun _ => ⟨_, int.mem⟩) (fun _ => off_of_on on off) fun _ => ⟨_, mc⟩
    have e : F i * g • c = g • (F i * c) := by rw [smul_mul', fix ()]
    refine ⟨_, (Y i).perm_mem g mc, oc (), by simpa [e, add_smul, add_comm] using sat.perm g, le_trans ?_ ((Cover.Flags.length_le (Y i).gauss (F i * g • c) zero_le_one).trans_eq (by simp))⟩
    replace share := share 1 zero_le_one
    have : 1 - ρ / 3 ≤ (Y i).gauss.rank (F i) := le_of_mul_le_mul_right (by linarith [(Y i).gauss.length_le pθ.le (F i)]) pθ
    have pv := ample.volume_pos
    grw [← this, show std n (w i) + N • std n (w i) = (N + 1) • std n (w i) by module, Filling.Divisor.volume_smul pN.le, Filling.Divisor.volume_smul (by positivity),
      ← div_le_iff₀' (by positivity), one_mul, mul_div_right_comm, mul_div_mul_right _ _ pv.ne', ← div_pow, ← keep] at share
    · simp only [Frames.List.depth, map_smul, flat, smul_zero, neg_zero, sub_zero] at share
      rw [e, Frames.List.length_perm]; nlinarith only [share, sharp, rare.2, pρ]
    · exact Filling.Divisor.volume_nonneg _
  choose h bound x y u main error narrow using fun j => corner (T := T i) rfl erg (by simp [eW]) ⟨by simp; positivity, (le_div_iff₀' (by positivity)).1 small⟩ sat ((off_of_on on off).mul oc) share _ (uni j)
  choose μ level oμ using fun j => exists_level (Y i) (D := std n (w i) - (std n (w i)).mapDomain (h j • ·)) (by simp) infinite
  have pc := cost_wallBound_nonneg (T i) (m := m) nef
  let f (j : Fin (r + n) × Fin (p + 1) × Fin (q + 1)) := pw (2 * cost (T i).size m (w i)) * F i ∘ (T i).move (s j.2.2, h j.1) * μ j.1
  have of (j y) : (f j y).On (U i) := ((Bop.on_power ..).mul (on _)).mul (oμ ..)
  have form (j) : Form (Y i) (w i) (f j) := ⟨(level j.1).integral ((Y i).mul_mem' ((Y i).const_mem _) ((T i).move_mem _ int.mem) (zero_add _))
    ((Bound.deep (T i) (x := (s j.2.2, h j.1)) (bound _) (std_mem _) (Filling.Divisor.std_nonneg nef) int).mono fun _ l => by simpa [twist_le_iff] using l), off_of_on (of j) off⟩
  refine ⟨_, inferInstance, ⟨(.natAdd r 0, 0)⟩, f, fun j => ⟨⟨form j, (s j.2.2, h j.1), 2 * cost (T i).size m (w i), _, mem _, fun _ _ _ => (bound ..).trans (pow_le_pow_right₀ Bop.one_lt.le far),
    (abs_of_nonneg (by positivity)).trans_le (by linarith only [Nat.ceil_le.1 farther, pC]), level _, oμ _, rfl⟩, form j, of j⟩, fun M ⟨R, sR, cR, fR⟩ within => ?_⟩
  obtain ⟨S, cS, oS⟩ := (Y i).exists_sites (⟨_, main · |>.mem⟩)
  obtain ⟨σ, apart, fresh⟩ := exists_apart (Fin (p + 1) × Fin (q + 1)) (cS.union count) ((Y i).countable.union cR)
  have away {a : (Y i).Pt → Bop (K i)} (o) (j) : Off (Y i).sites (σ j • a) := (off_of_on (on_perm o _) (fresh j)).left
  have ou (j y) := (oS j y).mono (Set.subset_union_left (t := U i))
  have form' (j) : Form (Y i) (w i) (σ j.2 • f j) := ⟨(form j).int.perm _, away (fun y => (of j y).mono Set.subset_union_right) _⟩
  have wide : (r + n) * ((N + 1) * W - n * η) ≤ deg (std n (step k b (w i) J)) k ∧ 0 ≤ deg (std n (step k b (w i) J)) := by
    rw [Filling.Divisor.deg_std]
    refine ⟨?_, add_nonneg (Pi.single_nonneg.2 pb) (smul_nonneg J.cast_nonneg nef)⟩
    grw [sub_le_self _ (by positivity), ← mul_assoc, high]; simp [step, eW]
  generalize step k b (w i) J = v at *
  have eff (j) : (0 : Filling.Divisor n) ≤ .single (g j • .coord k 0) ((N + 1) * W - n * η) := Finsupp.single_nonneg.2 (sub_nonneg.2 thin.2)
  have rkF {D} (l : deg D ≤ deg (std n v)) : rk ((Y i).frame D) ≤ (Y i).unit * V := ((Y i).rk_frame _).trans_le (mul_le_mul_of_nonneg_left ((Filling.Divisor.volume_le l).trans (by simpa [volume_eq])) (Y i).unit_pos.le)
  have pu := (Y i).unit_pos
  let D (j) : Filling.Divisor n := std n v - (std n ((N + 1) • w i)).mapDomain (h j • ·)
  have main' (j a) : (Y i).gauss.Integral (std n v - .single (g j • .coord k 0) ((N + 1) * W - n * η) - D j) (σ a • u j ∘ (T i).move (s a.2, 1)) ∧ Off (Y i).sites (σ a • u j ∘ (T i).move (s a.2, 1)) :=
    ⟨by rw [sub_sub_sub_cancel_left]; exact (integral_move (T i) _ (main j)).perm _, away (fun _ => ou ..) _⟩
  have inner (j) := (spread_narrow (F := std n v - .single (g j • .coord k 0) ((N + 1) * W - n * η)) (D := D j) mix (by rw [sub_sub_sub_cancel_left]; exact (main j).mem) (main' j) (ou j) apart
    (by positivity) (mul_pos pη pΘ) (mul_le_of_le_one_left pΘ.le thin.1.1) (by rw [← mul_assoc, ← div_le_iff₀' (by positivity)]; exact many.trans (by simp))
    (by rw [sub_sub_sub_cancel_left]; exact narrow j)).mono (e' := (Y i).unit * V * (ε * Θ + 2 * ε * Θ) + Θ * ((Y i).unit * ε)) (fun _ => le_sup_left) le_rfl <| by
      refine add_le_add (mul_le_mul (rkF (Filling.Divisor.deg_le (sub_le_self _ (eff j)))) (by grw [thin.1.2]) (by positivity) (by positivity)) ?_
      rw [(Y i).rk_frame, (Y i).rk_frame, ← mul_sub, abs_mul, abs_of_pos pu]
      gcongr; refine le_of_eq_of_le ?_ close
      simp only [volume_eq, D, map_sub, deg_moved, Filling.Divisor.deg_std, Filling.Divisor.deg_single, ← Pi.single_smul, smul_eq_mul, mul_one]; rfl
  have outer (j) := (lattice_inf_wall (T i) (D := std n v) (k := k) (uni j) (sub_nonneg.2 thin.2) 0).ge.trans inf_le_left
  have all := (((walls (T i) Θ (sub_nonneg.2 thin.2) wide.1 wide.2).comp inner outer (by positivity)).mono (γ' := γ) (e' := (Y i).unit * (ε * (4 * V + 1)) * Θ)
    (S' := fun j => whole (Y i) v ⊓ sub ((Y i).act (std n (v - w i)) (std n v) (σ j.2 • f j)).range) (fun (j, a) => ?_) (by linarith only [rare.1])
    (by grw [Filling.Divisor.deg_std, large, rkF le_rfl]; exacts [by linarith only, rk_nonneg _])).deep pΘ (by positivity) deep
  · have := Spread.pull (f := 1) (Λ := whole (Y i) v) (by rw [act_one]; exact all) (disjoint_iff_inf_le.2 fun x m => by simpa using m.2) (form' · |>.mult_le) pθ.le (e' := (Y i).unit * V * (3 * ε * θ i))
      (fun j => ?_) M within
    · simp only [fun j => (form j).len_perm (σ := σ j.2) (J := M) ⟨R, le_rfl, cR, fR⟩ cR count (of j) (off.union_left (Set.subset_compl_iff_disjoint_right.1 sR))
        ((fresh _).mono_right (Set.image_mono Set.subset_union_right))] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by linear_combination θ i * (Y i).unit * tiny) (by positivity))
    rw [act_one, act_one]
    refine ⟨inf_le_left, ((form' j).len_saturated pθ.le).trans (mul_le_mul (rkF (by simpa)) ?_ (sub_nonneg.2 (length_le_self pθ.le _)) (by positivity))⟩
    have x := (Y i).gauss.length_le_add 0 (θ i) (0 - 2 * cost (T i).size m (w i)) (θ i - 2 * cost (T i).size m (w i)) (F i ∘ (T i).move (s j.2.2, h j.1))
    rw [sub_sub_cancel, sub_sub_cancel, abs_of_nonneg (by positivity)] at x
    rw [Frames.List.length_perm, (level _).length_mul, Frames.List.length_power_mul]
    have y := (abs_le.1 (Bound.abs_length (T i) (x := (s j.2.2, h j.1)) (bound _) (std_mem _) (Filling.Divisor.std_nonneg nef) ample int pθ.le pN')).1
    rw [Filling.Divisor.deg_std] at y
    linarith only [x, y, long, pC, (div_le_iff₀ pε).1 deeper, mul_le_mul_of_nonneg_left pC pN'.le,
      mul_le_mul_of_nonneg_right sharp' pθ.le]
  obtain ⟨ν, mν, inv, -⟩ := (level j).inv
  have one := Frames.Acts.one (Y := (Y i).toFrames) (sub_le_self (std n v) (eff j))
  have acts : (Y i).Acts _ _ _ := ⟨(main' j a).1.mem, (main' j a).2⟩
  rw [inf_sup_assoc_of_le _ (twist_le _ pΘ.le)]
  refine le_inf ((act_mono _ ((Y i).gauss.act_le_lattice (main' j a).1 acts.off)).trans (outer j)) ?_
  rw [← act_comp, ← one.act_mul acts, one_mul]
  have mz := (Y i).perm_mem (σ a) ((Y i).mul_mem mν ((Y i).mul_mem ((Y i).const_mem (Bop.power _ (2 * cost (T i).size m (w i)))⁻¹.1)
    ((Y i).mul_mem ((Y i).mul_mem ((T i).move_mem (s a.2, h j) mc) ((Y i).const_mem (Bop.power _ (y j)).1)) ((Y i).const_mem (Bop.power _ (x j)).1))))
  refine near_range (by simpa using one.mul acts) ((form' (j, a)).acts (sub_add_cancel ..)) (by convert mz using 2; simp [D, Finsupp.mapDomain_smul]; module)
    (by rw [sub_sub_cancel]; exact (vanishes_move (T i) (error j) (s a.2)).perm (σ a)) (inv.mono fun z e => ?_)
  rw [← smul_mul', ← smul_sub, power_comm₂ (x j), power_comm₂ (y j)]
  simp only [Pi.mul_apply, Pi.one_apply] at e
  simp only [f, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Function.comp, ← (T i).move_mul, Prod.mk_mul_mk, one_mul, mul_one]
  rw [mul_assoc _ (μ j z), ← mul_assoc (μ j z), e, one_mul, power_mul_inv_cancel]; simp only [mul_assoc]

end SteinbergForms.Canonical.Folding.Based
