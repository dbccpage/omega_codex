import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Projectors
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.KoszulHomology
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations Maass RankTwoForms Filter Topology Asymptotics Finset Filling
open SteinbergRankThree (Bop)
open Divisor (std deg hodge)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {D D' E E' : Divisor n}

abbrev wall (k : Fin 2) (i : Fin n) : Divisor n := .single (.coord k i) 1

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} {S : Set Site} (G : Gauge Y Z S) (b : Y.Arrow S)

variable (Y D) in
def nullity (B : K.Sub (Fin (Y.dim E))) (k : Fin 2) (t : Fin n) : ℝ := exc ((B ⊔ (Iio t).sup fun i => secs (D - wall k i) E Y) ⊓ secs (D - wall k t) E Y)
  (B ⊔ (Iio t).sup fun i => secs (D - wall k t - wall k i) E Y)

variable (E) in
theorem exists_shift (k i) : ∃ f : K.Map (Fin (Y.dim E)) (Fin (Y.dim E)), (∀ X ≤ Y.gauss.jets E, rk (f.image X) = rk X) ∧
    (∀ F, f.image ((Y.gauss.onJets E b.form).image (secs F E Y)) = (Y.gauss.onJets E b.form).image (secs (F + hodge n (Pi.single k 1) - wall k i) E Y)) ∧
    ∀ a c X, c = a + Pi.single k 1 → (Y.gauss.jet _ E).image (((G.rep b.target).act a c (G.A.x k i)).image X) = f.image ((Y.gauss.jet _ E).image X) := by
  obtain ⟨u, eq, ⟨f, ⟨m, -⟩, o, e⟩, g, ⟨m', -⟩, o', e'⟩ := G.unit k i
  have inv : g * f =ᶠ[Y.large] 1 := Germ.coe_eq.1 (by simp [e, e'])
  have inv' : f * g =ᶠ[Y.large] 1 := Germ.coe_eq.1 (by simp [e, e'])
  rw [Poles.gap_axis] at m m'
  have p (F) : Y.Acts F (F + hodge n (Pi.single k 1) - wall k i) f := .of_mem m (o.mono G.le)
  have q (F) : Y.Acts (F + hodge n (Pi.single k 1) - wall k i) F g := .of_mem m' (o'.mono G.le)
  refine ⟨Y.gauss.onJets E f, fun X le => (Lin.Map.rk_image_le ..).antisymm ?_, fun F => ?_, fun a c X h => ?_⟩
  · rw [← inf_eq_right.2 le, ← Lin.Map.image_preimage]
    refine le_of_eq_of_le ?_ ((Y.gauss.onJets E g).rk_image_le _)
    simp only [← Lin.Map.image_comp]
    rw [← Y.gauss.jet_act E (p E).mem (p E).off, ← Lin.Map.comp_assoc, ← Y.gauss.jet_act E (q E).mem (q E).off, Lin.Map.comp_assoc, ← (q E).act_mul (p E),
      Y.gauss.act_congr ((q E).mul (p E)) (.one le_rfl) inv, Y.gauss.jet_one le_rfl]
  · have c : (Y.gauss.onJets E f).comp (Y.gauss.onJets E b.form) = (Y.gauss.onJets E b.form).comp (Y.gauss.onJets E f) := by
      refine (Commute.map (Commute.map ?_ _) _).eq
      rw [commute_iff_eq, ← Y.gauss.value_mul m b.mem (p 0).off b.off, ← Y.gauss.value_mul b.mem m b.off (p 0).off, (o.commute b.on).eq]
    rw [← Lin.Map.image_comp, c, Lin.Map.image_comp]
    refine congrArg _ ((image_sections₂ (p F)).antisymm ?_)
    rw [← jet_range (p F), ← jet_part Y le_rfl, ← Y.gauss.act_congr ((p F).mul (q F)) (.one le_rfl) inv', (p F).act_mul (q F), Lin.Map.range, Lin.Map.image_comp]
    exact Lin.Map.image_mono _ (Lin.Map.image_mono _ le_top)
  · have r : Y.Acts (b.target + hodge n a) (b.target + hodge n c) f := ⟨Y.forms_mono (by simp [h, Divisor.hodge_plus]) m, (p 0).off⟩
    rw [show (G.rep b.target).act a c (G.A.x k i) = Y.act _ _ f by rw [← Y.actGerm_coe r, e, eq], ← Lin.Map.image_comp, Y.gauss.jet_act E r.mem r.off, Lin.Map.image_comp]

theorem homology_le {a : Fin 2 → ℕ} {k : Fin 2} {e : ℝ} (nn : 0 ≤ e) (pos : 0 ≤ deg b.source) (wide : ∀ j ≤ n, deg (b.target + hodge n (a + Pi.single k j)) ≤ deg E)
    (h : ∀ (t : Fin n) (j : ℕ), t < j → j ≤ n → nullity (b.source + hodge n (a + Pi.single k j)) Y (Y.gauss.jets E ⊓ (Y.gauss.onJets E b.form).ker) k t ≤ e) :
    (G.image b).stable.mod.homology (fun j => a + Pi.single k j) (G.A.x k) ≤ 2 ^ n * e := by
  choose f inj shift comm using exists_shift E G b k
  have next (j : ℕ) : a + Pi.single k (j + 1) = a + Pi.single k j + Pi.single k 1 := by rw [Pi.single_add, add_assoc]
  have mem (j i) : G.A.x k i ∈ G.A.hom (a + Pi.single k j) (a + Pi.single k (j + 1)) := Lifting.Forms.mem_hom (G.A.x_mem k i) (next j).symm
  let F (j : ℕ) := b.source + hodge n (a + Pi.single k j)
  have succ (j) : F j + hodge n (Pi.single k 1) = F (j + 1) := by simp only [F, Pi.single_add, Divisor.hodge_plus, add_assoc]
  have sub (s : Finset (Fin n)) (F : _ → Divisor n) : (s.sup fun i => secs (F i) E Y) ≤ Y.gauss.jets E := Finset.sup_le fun _ _ => Y.gauss.range_le ..
  have stable {X} (l : X ≤ secs E E Y) : (Y.gauss.onJets E b.form).image X ≤ Y.gauss.jets E :=
    (Lin.Map.image_mono _ l).trans ((image_sections₂ (D' := b.target - b.source + E) (.of_mem b.mem b.off)).trans (Y.gauss.range_le ..))
  have inside (F) : secs F E Y ≤ Y.gauss.jets E := Y.gauss.range_le ..
  have v (j) : (Y.gauss.jet _ E).image ((G.image b).V (a + Pi.single k j)) = (Y.gauss.onJets E b.form).image (secs (F j) E Y) :=
    (congrArg _ (b.acts _).image_frame).trans (jet_range (b.acts _))
  generalize Y.gauss.onJets E b.form = β at h shift stable v
  have rv {j} (l : j ≤ n) : rk ((G.image b).V (a + Pi.single k j)) = rk (β.image (secs (F j) E Y)) := v j ▸ (rk_jet Y (wide j l) ((b.acts _).image_le _)).symm
  have rm {t j} (p : t ≤ j) (l : j ≤ n) : rk ((G.image b).R.multiples (G.image b).V (fun j => a + Pi.single k j) (G.A.x k) t j) =
      rk (β.image (({i | i.1 < t} : Finset (Fin n)).sup fun i => secs (F j - wall k i) E Y)) := by
    obtain _ | j := j
    · simp [Nat.le_zero.1 p, Lifting.Rep.multiples]
    refine (rk_jet Y (wide _ l) (Finset.sup_le fun i _ => ((G.image b).stable.image_le (mem j i)).trans ((b.acts _).image_le _))).symm.trans (congrArg rk ?_)
    rw [image_finsetSup, image_finsetSup]
    exact sup_congr rfl fun i _ => (comm i _ _ _ (next j)).trans ((congrArg _ (v j)).trans (by rw [shift, succ]))
  refine (G.image b).stable.homology_le mem ?_ fun t j p l => ?_
  · rw [rv le_rfl, rm le_rfl le_rfl, filter_true_of_mem fun i _ => i.2]
    exact le_add_of_le_of_nonneg (rk_mono (Lin.Map.image_mono _ (frameSections_le_sup_coord Y k (e := 1) zero_le_one (by
      simpa [F, hodge, ← add_assoc] using add_nonneg (pos k) (a k).cast_nonneg)))) nn
  rw [rv l.le, rm p l.le, rm (t := t + 1) (j := j + 1) (Nat.succ_le_succ p) l, rm (j := j + 1) (p.trans j.le_succ) l, show ({i | i.1 < t.1} : Finset (Fin n)) = Iio t by ext; simp,
    show ({i | i.1 < t.1 + 1} : Finset (Fin n)) = insert t (Iio t) by ext; simp, ← inj t _ (stable (inside (F j))), ← inj t _ (stable (sub (Iio t) (F j - wall k ·))),
    image_finsetSup β (Iio t), image_finsetSup (f t)]
  simp only [shift, sub_add_eq_add_sub, succ, sub_right_comm _ _ (wall k t), ← image_finsetSup, sup_insert, Lin.Map.image_sup]
  have h := (β.excess_image_le₄ ..).trans (h t (j + 1) (by omega) l)
  rw [Lin.Map.image_sup, show β.image (Y.gauss.jets E ⊓ β.ker) = ⊥ from bot_unique (Lin.Map.image_le_iff.2 inf_le_right), bot_sup_eq] at h
  have meet {X Z} (x : X ≤ Y.gauss.jets E) (z : Z ≤ Y.gauss.jets E) : β.image ((Y.gauss.jets E ⊓ β.ker ⊔ X) ⊓ Z) = β.image Z ⊓ β.image X := by
    rw [inf_sup_assoc_of_le _ x, inf_right_comm, inf_eq_right.2 z, sup_comm, ← Lin.Map.preimage_image, Lin.Map.image_inf_preimage]
  rw [meet (sub _ _) (inside _)] at h
  have key {Z X T : K.Sub (Fin (Y.dim E))} (h : exc (Z ⊓ X) T ≤ e) : rk Z ≤ rk T + (rk (Z ⊔ X) - rk X) + e := by
    linarith [rk_le_rk_add_excess (Z ⊓ X) T, show rk (Z ⊔ X) - rk X = _ from excess_eq_rank_sub_rank_inf₂ Z X]
  exact key h
end

variable {ι Λ : Type} [Fintype ι] {l : Filter Λ} [GaussianFoundations.Unbounded l] {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {Y : ∀ j, Fibre n (K j)}
  {A : ∀ j, ι → (Y j).Pt → (K j).Sub Unit} {m : Fin 2 → ℝ} {B M : ∀ j, (K j).Sub (Fin ((Y j).dim E))} {b : ∀ j, (Y j).Pt → Bop (K j)}

omit [NeZero n] in
@[simp] theorem deg_corner (i : Fin 2 → Fin n) : deg (.corner m i) = m := by ext k; fin_cases k <;> simp [Divisor.corner]

omit [NeZero n] [GaussianFoundations.Unbounded l] in
theorem projects {π : _ → ∀ j, (K j).Map _ _} (p : 0 ≤ m) (wide : deg D + n • m ≤ deg E) (fixes : ∀ i, Below l (fun j => (Y j).unit) (img (1 - π i) B) ⊥)
    (h : ∀ i F, F ≤ D → Below l (fun j => (Y j).unit) (img (π i) fun j => secs F E (Y j)) (B ⊓ fun j => secs (F + .corner m i) E (Y j))) :
    Projects l (fun j => (Y j).unit) B (fun e j => secs (D - walls e) E (Y j)) chart (m ·.1) π where
  nonneg _ := p _
  anti _ _ le _ := sections_mono₃ _ (sub_le_sub_left (walls_mono le) _)
  distrib a b j := by simpa only [Pi.inf_apply, Finset.sup_apply] using frameSections_sup_inf_le (Y j) (fun k => by simpa [deg_walls] using wide k) a b
  poles i e nn := (h i _ (by simpa using walls_mono nn)).mono le_rfl (inf_le_right.trans (by rw [map_sub, walls_chart, sub_add]))
  fixes := fixes
  into i := (h i _ (sub_le_self _ (map_zero (walls (n := n)) ▸ walls_mono (Set.indicator_nonneg fun _ _ => p _)))).mono le_rfl inf_le_left

theorem generates (h : Split l Y A m) (f : Follows l (total A) M) (all : ∀ o, Absorbs l D (A · o) B) (big : n ^ 3 • m ≤ deg D) (wide : deg D + n • m ≤ deg E) :
    Below l (fun j => (Y j).unit) (M ⊓ fun j => secs D E (Y j)) B := by
  choose e fixes k using exists_projector h f
  have fix (i) {X} (le : X ≤ M) := ((Below.of_le le).image _).trans (fixes i)
  have le {F} (le : F ≤ D) : deg F ≤ deg E := (Divisor.deg_le le).trans ((le_add_of_nonneg_right (nsmul_nonneg h.nonneg _)).trans wide)
  have P := projects h.nonneg wide fixes fun i F p => .image_sum fun o =>
    ((k i o F (le p)).2.1 _ _ (.of_le fun j y => le_sup (f := (A j · y)) (mem_univ o)) f).le_inf (k i o F (le p)).1
  refine (Projects.generates (B := M ⊓ B) { P with
    fixes := fun i => fix i inf_le_left
    into := fun i => (P.into i).le_inf (.image_sum fun o => (k i o _ (le (sub_le_self _ (map_zero (walls (n := n)) ▸ walls_mono
      (Set.indicator_nonneg fun _ _ => h.nonneg _))))).2.2 _ (by simpa only [walls_chart, sub_add_cancel] using all o)) }
    (fun i => fix i inf_le_left) (inf_le_right.trans fun j => ?_)).mono le_rfl inf_le_right
  rw [Finset.sup_apply]
  exact frameSections_le_sup_charts _ (nsmul_nonneg (fun _ => h.nonneg _) _) fun k => le_of_eq_of_le (by simp [deg_walls]; ring) (big k)

theorem exists_projects (h : Split l Y A m) (p : Presents l Y (total A) D' E' b) (wide : deg D + n • m + 1 ≤ deg E) :
    ∃ π, Projects l (fun j => (Y j).unit) (pre b ⊥) (fun e j => secs (D - walls e) E (Y j)) chart (m ·.1) π := by
  obtain ⟨ε, u, t, c⟩ := p.cuts
  have den : Denominators l ε u := ⟨t, fun j => (c j).1.le, fun j => (c j).2.narrow, fun j => (c j).2.off⟩
  have f := den.follows (E := E) (c · |>.2) fun j => ⟨⟨_, (p.acts j).mem⟩, (p.acts j).off⟩
  choose e fixes k using exists_projector h f
  obtain ⟨g, inv⟩ := den.exists_inverts E
  refine ⟨fun i => g * ((∑ o, e i o) * ops E u), projects h.nonneg ((le_add_of_nonneg_right zero_le_one).trans wide) (fun i => ?_) fun i F le => ?_⟩
  · rw [show 1 - g * ((∑ o, e i o) * ops E u) = 1 - g * ops E u + g * ((1 - ∑ o, e i o) * ops E u) by generalize ∑ o, e i o = x; noncomm_ring]
    refine .image_add (((Below.of_le fun _ => inf_le_left).image _).trans inv.out) ?_
    rw [img_mul, img_mul]
    exact ((fixes i).image g).mono le_rfl fun j => (Lin.Map.image_bot _).le
  have ⟨a, b, c⟩ : deg F ≤ deg E ∧ deg F + 1 ≤ deg E ∧ deg (F + Divisor.corner m i) ≤ deg E := by
    simp only [Pi.le_def, ← forall_and, map_add, deg_corner]
    intro s
    have := Divisor.deg_le le s; have := h.nonneg s; have := wide s; have := le_self_nsmul (h.nonneg s) (NeZero.ne n)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, Pi.zero_apply] at *
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have x := (den.image_sections₂ b).image (∑ o, e i o)
  rw [img_mul, img_mul]
  exact (inv.below (fun _ => inf_le_left) (x.trans (.image_sum fun o => (k i o F a).2.1 _ _ (.of_le fun j y => le_sup (f := (A j · y)) (mem_univ o)) f))).le_inf
    ((inv.below (fun j => (Y j).gauss.range_le ..) ((x.trans (.image_sum fun o => (k i o F a).1)).trans (den.sections_le_image_narrower c))).mono le_rfl
      fun j => sections_mono₃ _ (by simpa using Divisor.smul_std_le (n := n) (den.nonneg j)))

theorem regular (h : Split l Y A m) (p : Presents l Y (total A) D D' b) (big : n ^ 3 • m ≤ deg D) {Z : ∀ j, _} {S : Λ → _} (G : ∀ j, Gauge (Y j) (Z j) (S j))
    (on : ∀ j y, (b j y).On (S j)) : Lifting.Piece.Regular l (fun j => (Y j).unit) fun j => (G j).image ⟨D, D', b j, (p.acts j).mem, (p.acts j).off, on j⟩ := by
  refine fun W => .fun_sum fun a _ => .fun_sum fun k _ => isLittleO_iff.2 fun c pos => ?_
  obtain ⟨w, wide⟩ := ((Set.finite_Iic n).eventually_all.2 fun j _ => (eventually_ge_atTop (deg (D' + hodge n (a + Pi.single k j)))).and
    (eventually_ge_atTop (deg (D + hodge n (a + Pi.single k j)) + n • m + 1))).exists
  have key (t : Fin n) (s : ℕ) (le : s ≤ n) : ∀ᶠ j in l, t < s → nullity (E := std n w) (D + hodge n (a + Pi.single k s)) (Y j) (pre b ⊥ j) k t ≤ c / 2 ^ n * ‖(Y j).unit‖ := by
    refine eventually_imp_distrib_left.2 fun lt => ?_
    obtain ⟨π, P⟩ := exists_projects (E := std n w) h p ((wide s le).2.trans (by simp))
    let box (v : Fin 2 × Fin n) : ℝ := if v.1 = k ∧ v.2 ≤ t then 1 else 0
    have mem {i} (le : i ≤ t) : Pi.single (k, i) 1 ∈ Set.Icc 0 box := ⟨by simp, fun v => by simp only [box, Pi.single_apply]; grind⟩
    have := P.inf_le (s := (Iio t).image fun i => Pi.single (k, i) 1) (forall_mem_image.2 fun i m => mem (mem_Iio.1 m).le) (mem le_rfl) fun j => by
      rw [Finset.sup_apply]; simp only [map_zero, sub_zero]
      refine frameSections_le_sup_charts _ (add_nonneg ((mem le_rfl).1.trans (mem le_rfl).2) (nsmul_nonneg (fun _ => h.nonneg _) _)) ?_
      rw [map_add, map_add, map_add, add_comm]
      refine add_le_add (fun k => le_of_eq_of_le (by simp [deg_walls]; ring) (big k)) fun r => ?_
      obtain rfl | ne := eq_or_ne r k
      · simp [deg_walls, box, hodge, filter_ge_eq_Iic]; norm_cast; omega
      · simp [deg_walls, box, hodge, ne]
    refine (isLittleO_iff.1 this (c := c / 2 ^ n) (by positivity)).mono fun j => (le_trans (le_of_eq ?_) (le_abs_self _)).trans
    simp only [nullity, Pi.inf_apply, Pi.sup_apply, Finset.sup_apply, sup_image, Function.comp_def, walls_single]
    refine congrArg _ (congrArg _ (sup_congr rfl fun i m => ?_))
    rw [show Pi.single (k, i) 1 ⊔ Pi.single (k, t) 1 = (Pi.single (k, t) 1 + Pi.single (k, i) 1 : _ → ℝ) by ext; simp only [Pi.sup_apply, Pi.add_apply, Pi.single_apply]; grind]
    simp only [map_add, walls_single, sub_sub]
  filter_upwards [eventually_all.2 fun t => (Set.finite_Iic n).eventually_all.2 (key t)] with j key
  have := homology_le (E := std n w) (a := a) (k := k) (e := c / 2 ^ n * ‖(Y j).unit‖) (G j) ⟨D, D', b j, (p.acts j).mem, (p.acts j).off, on j⟩ (by positivity)
    ((nsmul_nonneg h.nonneg _).trans big) (fun s le => (wide s le).1.trans (by simp)) fun t s lt le => key t s le lt
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at this
  exact (Real.norm_of_nonneg (Lifting.Degrees.Mod.homology_nonneg _ ((G j).A.isChain a k))).trans_le this

end SteinbergForms.Sections
