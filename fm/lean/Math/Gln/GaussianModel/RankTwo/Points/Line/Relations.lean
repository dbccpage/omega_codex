import Gln.GaussianModel.RankTwo.Points.Line.Jets
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.Basic

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Rules (hp le_hp hp_eq subbundle_smoothing on_smoothing)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] (F : Frame W Q) {α κ : Type} [Finite κ] {e γ v b w : ℝ}
  {S : Finset α} {c : α → Qbar} {ε : α → ℝ} {A : Qbar → L.Sub Unit} {I Z : L.Sub κ} {X N : L.Sub Unit} {z : Qbar}

theorem le_hp_pow (i : Bdl I) (X : L.Sub Unit) (b w : ℝ) : -ht I - |b| * exc I (X.pow κ) + w * rk I ≤ Nat.card κ * hp b X w := by
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, (∀ x ∈ I, ∀ k ∉ s, x k = 0) → -ht I - |b| * exc I (X.pow κ) + w * rk I ≤ #s * hp b X w by simpa using this univ
  intro s
  induction s using Finset.cons_induction generalizing I with
  | empty => intro h; simp [show I = ⊥ from le_bot_iff.1 fun x m => funext fun k => h x m k (by simp), rk_bot, excess_eq_rank_sub_rank_inf₂]
  | cons k s n ih =>
    intro h
    set f : Mat κ Unit := .pull fun _ => k
    have ih := ih (I := I ⊓ .ker f) (by in_class) fun x m j _ => by
      obtain rfl | _ := eq_or_ne j k
      exacts [by simpa [f, funext_iff] using m.2, h x m.1 j (by simp [*])]
    have : exc (I ⊓ .ker f) (X.pow κ) + exc (I.map f) X ≤ exc I (X.pow κ) := by
      have : (I ⊓ X.pow κ).map f ≤ I.map f ⊓ X := le_inf (Lin.Sub.map_mono _ inf_le_left) (Lin.Sub.map_le_iff.2 fun x m => by simpa [f] using Lin.Sub.mem_pow.1 m.2 k)
      simp only [excess_eq_rank_sub_rank_inf₂]; rw [inf_right_comm]; linarith [rk_exact f I, rk_exact f (I ⊓ X.pow κ), rk_mono this]
    grw [← this, ← rk_exact f I, ← ht_exact f i, card_cons]; push_cast; linarith [le_hp (Bdl.map (f := f) i) b X w]

theorem le_hp_polys (x : On F.sitesᶜ X) (i : Bdl I) (l : I ≤ F.polys κ e) (b w : ℝ) : -ht I - |b| * exc I (X.pow κ) + w * rk I ≤ rk (F.polys κ e) * hp b X w := by
  have eq := hp_eq b X w
  have y := subbundle_smoothing b X w
  have o := on_smoothing x b w
  generalize GaussianFoundations.Rules.smoothing b X w = Y at *
  set J := (F.cut κ e).ker
  have n : Neutral J := Class.relPreimage _ F.neutral_cut (Class.bot _)
  have j : On F.sites J := Class.relPreimage _ F.on_jet (Class.bot _)
  have ind := On.indep_compl j o
  have k := Bdl.inf n.1 (Bdl.pow (κ := κ) y)
  have h := le_hp_pow (Bdl.sup i k) X b w
  have r := rk_sup_add_inf I (J ⊓ Y.pow κ)
  rw [show I ⊓ (J ⊓ Y.pow κ) = ⊥ from le_bot_iff.1 fun f m => F.mem_polys.1 (l m.1) ▸ Lin.Map.mem_preimage.1 m.2.1, rk_bot, add_zero, rk_inf_pow ind] at r
  grw [r, ht_sup_le i k, excess_sup_le₂, excess_mono₃ le_rfl (inf_le_right (a := J)) (a := J ⊓ Y.pow κ), exc_inf_pow_eq_rk_mul ind (On.indep_compl j x), ht_inf_pow n.1 y ind, n.2,
    ← (F.cut κ e).rk_ker_add_range] at h
  rw [eq] at h ⊢; unfold Acts.polys; linarith

theorem exists_jets (σ : 0 < Q.scale) (p : 0 < e) (n : ℕ)
    (div : ∀ k < n, rk (F.polys κ (k * e + e) ⊓ Z ⊓ condition F.toActs κ z e ⊥) ≤ rk (F.polys κ (k * e) ⊓ Z)) (g : 0 < γ) :
    ∀ᶠ ζ : ℕ in atTop, ∃ I, Bdl I ∧ I ≤ F.polys κ e ∧ exc I ((F.jet κ ζ e).image (F.polys κ (n * e) ⊓ Z)) ≤ γ ∧
      ht I ≤ ((n * e + e) * rk I - e * rk (F.polys κ (n * e) ⊓ Z) + γ) * (Q.scale * log ζ) := by
  induction n generalizing γ with
  | zero => exact .of_forall fun ζ => ⟨⊥, Bdl.bot, bot_le, by simp [excess_eq_rank_sub_rank_inf₂, g.le], by simp [rk_bot]; positivity⟩
  | succ n ih =>
    obtain ⟨η, q, small⟩ := exists_pos_mul_lt g (2 + 2 * e)
    rw [Nat.cast_succ, add_one_mul]
    have last := div n n.lt_succ_self
    set u := n * e + e
    have u0 : 0 ≤ u := by positivity
    set K := F.polys κ u ⊓ Z
    obtain ⟨K', k, near⟩ := Degrees.dense.exists_dist_lt K q
    filter_upwards [ih (fun k l => div k (by omega)) q, eventually_exc_condition_le F σ K z (Class.bot _) p.le one_pos q, posDiv_meet W z one_pos,
      eventually_le_log (ht K' + u * Q.scale * log 2 * Nat.card κ) (mul_pos q σ)] with ζ ⟨I, i, l, a, h⟩ gen pos big
    set f := (F.jet κ ζ e).comp (F.cut κ u)
    have mor : f.Mor 0 _ := (F.mor_jet (κ := κ) ζ e u0).mono (fun _ => le_rfl) (E' := fun _ => (u * Q.scale) • (log ζ + log 2) • W.infty)
      fun _ => smul_le_smul_of_nonneg_left (by simpa using taylorSize_int (W := W) ζ) (by positivity)
    have near : dist ((F.jet κ ζ e).image K) (f.image K') ≤ η := by
      grw [← near, ← f.dist_image_le]; apply le_of_eq; congr 1; ext y
      simp only [Lin.Map.mem_image]; exact exists_congr fun x => and_congr_right fun m => by rw [Lin.Map.comp_apply, F.mem_polys.1 m.1]
    refine ⟨f.image K' ⊔ I, Bdl.sup (mor.bundle_image k) i, sup_le (Lin.Map.image_le_iff.2 fun _ _ => ?_) l, ?_, ?_⟩
    · rw [Lin.Map.mem_preimage, Lin.Map.comp_apply]; exact F.jet_mem_polys (.adm _) _ _
    · grw [F.polys_mono (show n * e ≤ u by linarith)] at a
      grw [excess_sup_le₂, a, excess_le_dist₂, dist_comm, near]; nlinarith
    have gen := gen ⊥ (Class.bot _)
    grw [distAt_self pos, excess_eq_rank_sub_rank_inf₂ K (condition _ _ z _ _), last, condition, ← excess_image_eq₂, excess_le_rk₂, rk_le_rk_add_excess (Lin.Map.image ..) (f.image K'), excess_le_dist₂, near,
      rk_mono (le_sup_left (a := f.image K') (b := I))] at gen
    have fib := mor.fibre k i
    simp only [deg_zero, deg_const, map_smul, W.degree_infty, smul_eq_mul] at fib
    grw [← show rk (f.image K' ⊔ I) - rk I ≤ Nat.card κ from (sub_le_self _ (rk_nonneg _)).trans (rk_le_card _)] at big
    grw [← small]
    linarith [ht_nonneg (Bdl.inf k (mor.bundle_preimage₂ i)), mul_le_mul_of_nonneg_left gen (show 0 ≤ e * (Q.scale * log ζ) by positivity)]

theorem rk_inf_condition_bot (oN : On F.sitesᶜ N) (oA : ∀ z, On F.sitesᶜ (A z)) (o : ∀ j ∈ S, 0 ≤ ε j) (new : ∀ j ∈ S, c j ≠ z) (hv : 0 ≤ v) (p : 0 ≤ e)
    (fit : v + e ≤ Nat.card κ) : letI Z := N.pow κ ⊓ conditions F.toActs κ A S c ε
    rk (F.polys κ (v + e) ⊓ Z ⊓ condition F.toActs κ z e ⊥) ≤ rk (F.polys κ v ⊓ Z) := by
  refine (rk_mono fun x ⟨⟨a, n, k⟩, h⟩ => ?_).trans ((F.mul κ (Q.root z e)).rk_image_le _)
  have r := IsMonic.root (Q := Q) (Powers.adm z) p
  have eq := F.rem_add_quo r x
  rw [Acts.mem_bot_pow.1 ((F.jet_mem_iff (.adm z) p (Class.bot _)).1 ((mem_condition _).1 h)), zero_add] at eq
  have a := F.quo_mem_polys r hv a
  exact Lin.Map.mem_image.2 ⟨_, ⟨a, F.oper_mem r.quo (F.stable oN) n, (mem_conditions _).2 fun j m => (F.jet_mul_mem_iff (.adm _) (o j m) r.poly r.degLe
    (.root (.adm _) (.adm _) (distinct_adm.2 (new j m))) a hv fit (F.stable (oA _))).1 (by rw [eq]; exact (mem_conditions _).1 k j m)⟩, eq⟩

theorem rk_relations_le (σ : 0 < Q.scale) (oN : On F.sitesᶜ N) (oA : ∀ z, On F.sitesᶜ (A z)) (o : ∀ j ∈ S, 0 ≤ ε j) (p : 0 < e) {n : ℕ} (eq : n * e = v)
    (fit : v ≤ Nat.card κ) (fit' : e ≤ Nat.card κ) (hb : 0 ≤ b) : letI K := F.polys κ v ⊓ N.pow κ ⊓ conditions F.toActs κ A S c ε
    ∀ᶠ ζ : ℕ in atTop, ∀ X a, On F.sitesᶜ X → hp (b * (Q.scale * log ζ)) X (v * (Q.scale * log ζ)) ≤ a * (Q.scale * log ζ) →
      e * rk K ≤ e * (a + 2 * e) + b * exc K (condition F.toActs κ ζ e X) := by
  classical
  obtain ⟨z, new⟩ := (S.image c).exists_notMem
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (mul_pos p p) (b + 1)
  filter_upwards [exists_jets F σ p n (fun k l => rk_inf_condition_bot F (c := c) (z := z) oN oA o (by simpa using new) (by positivity) p.le (by
    grw [← fit, ← eq, ← add_one_mul]; gcongr; exact mod_cast l)) q, (tendsto_log.const_mul_atTop σ).eventually_gt_atTop 0] with ζ ⟨I, i, l, near, h⟩ pos X a x k
  rw [eq, ← inf_assoc] at near h
  have s := le_hp_polys F x i l (b * (Q.scale * log ζ)) (v * (Q.scale * log ζ))
  grw [F.rk_polys p.le fit', k, excess_triangle₄ I ((F.jet κ ζ e).image (F.polys κ v ⊓ N.pow κ ⊓ conditions F.toActs κ A S c ε)), near, excess_image_eq₂,
    abs_of_nonneg (by positivity)] at s
  refine le_of_mul_le_mul_right ?_ pos
  unfold condition
  linarith [mul_le_mul_of_nonneg_right small.le pos.le, mul_le_mul_of_nonneg_right ((rk_mono l).trans (rk_polys_le _ p.le)) (mul_pos p pos).le]

end RankTwoForms.Points.Line
