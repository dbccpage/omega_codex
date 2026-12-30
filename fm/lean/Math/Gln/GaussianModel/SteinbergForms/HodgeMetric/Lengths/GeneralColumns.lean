import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Lattices

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub HodgeMetricFramesVote
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap)
open Filling.FilledFibreForms (Rep Packing columns columns_within diag_within)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {U : Set Site} {ε δ θ T : ℝ} {A : Y.Pt → K.Sub κ} {X : K.Sub κ} {D E : Filling.Divisor n}
set_option linter.unusedSectionVars false

theorem sum_len_le [DecidableEq ι] {a b : ι → Bop K} {x : Bop K} (int : ∀ k, Bop.Deep 0 (b k)) (orth : ∀ k l, a k * b l = if k = l then a k else 0)
    (deep : ∀ k, Bop.Deep (θ - T) (a k)) (l : Bop.Deep 0 x) (p : 0 ≤ T) (v : Bop K) :
    ∑ k, len v.lattice (ball θ ⊔ (a k).lattice) ≤ ∑ k, ((v + a k * x).len θ - (a k).len θ) + (T - x.len T + T * v.rank) := by
  obtain ⟨e, proj, rank, fix⟩ := v.exists_right_proj
  have le (a : Bop K) {b} (h : Bop.Deep 0 b) := Bop.lattice_mul_le a (Bop.deep_zero_iff.1 h)
  have sub (a : Bop K) {b} (h : Bop.Deep 0 b) θ : len a.lattice (ball θ ⊔ (a * b).lattice) = a.len θ - (a * b).len θ := by
    rw [len_ball_sup (Bop.lattice_within_ball ..) (Bop.lattice_within_ball ..), sup_eq_left.2 (le a h)]; rfl
  have z : Bop.Deep 0 (x * (1 - e)) := l.mul proj.compl.deep
  have w (a : Bop K) (θ Z) : a.lattice ≲ ball θ ⊔ Z := (a.lattice_within_ball θ).trans_le le_sup_left
  have one k : len v.lattice (ball θ ⊔ (a k).lattice) ≤ (v + a k * x).len θ - (a k * (x * (1 - e))).len θ := by
    have q := sub (v + a k * x) proj.compl.deep θ
    rw [add_mul, mul_one_sub v, fix, sub_self, zero_add, mul_assoc] at q
    have s := Bop.lattice_add_le (v + a k * x) (-(a k * x))
    grw [add_neg_cancel_right, Bop.lattice_neg, le _ l] at s
    exact ((len_mono_left s _ (sup_within_iff.2 ⟨w .., w ..⟩)).trans_eq (len_sup_of_le le_sup_right)).trans
      ((len_mono_right _ (sup_le_sup_left (le _ z) _) (w ..)).trans_eq q)
  have all := (len_mono (W := .pi fun k => (a k).lattice) (X := .pi fun k => ball θ ⊔ (a k * (x * (1 - e))).lattice) (fun y m => by
    choose u m e using fun k => (mem_act _).1 (Lin.Sub.mem_pi.1 m k)
    refine (mem_act _).2 ⟨∑ k, ValuedField.sub.onMap (Bop.val (b k)) (u k), sum_mem fun k _ => Bop.lattice_one (K := K) ▸ Bop.deep_iff.1 (int k) ((mem_act _).2 ⟨_, m k, rfl⟩), ?_⟩
    have o k l y := congr(ValuedField.sub.onMap (Bop.val $(orth k l)) y)
    simp only [map_mul, Hom.onMap_mul, Lin.Map.mul_apply] at o
    ext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply, Fintype.sum_eq_single k fun l n => by simp [o, n.symm]]; simp [o, e])
    (act_le_iff.2 fun y m => (mem_preact _).2 <| Lin.Sub.mem_pi.2 fun k => (show (Bop.val (a k)).act (ball T ⊔ (x * (1 - e)).lattice) ≤ _ by
      rw [act_sup, Bop.lattice_mul (a k)]
      exact sup_le_sup_right (by grw [act_ball, ← Bop.lattice, Bop.deep_iff.1 (deep k)]; simp) _) ((mem_act _).2 ⟨y, m, by simp⟩)) ((w ..).act _)).trans
    (len_act_le (.tuple fun k => Bop.val (a k)) _ _ (w 1 T (x * (1 - e)).lattice))
  rw [len_pi _ _ fun _ => w ..] at all
  have split := (x * (1 - e)).len_add_le (x * e) T
  grw [← mul_add, sub_add_cancel, mul_one, l.len_mul_left e (add_zero T).ge, proj.len p, rank] at split
  have unit := sub 1 z T
  grw [one]
  simp only [sub _ z, Finset.sum_sub_distrib, Bop.IsProj.one.len p, Bop.rank_one, one_mul] at all unit ⊢; linarith

theorem len_le_of_rows [Nonempty ι] [Nonempty μ] (P : Packing K (ι × μ) U) {h : μ → Bop K} {x : ι × μ → Bop K} {v : Bop K} (o : ∀ j, (h j).On U)
    (deep : ∀ j, Bop.Deep (θ - T) (h j)) (int : ∀ i, ‖x i‖ ≤ 1) (p : 0 ≤ T)
    (hi : ∀ i k, (P.w i * (v + ∑ j, h j * x (k, j))).len θ ≤ P.q.rank * (len (Finset.univ.sup (h · |>.lattice)) (ball θ) + δ))
    (lo : ∀ i, T ≤ (∑ p, P.u p * P.w i * x p).len T + P.q.rank) :
    Fintype.card ι * len v.lattice (ball θ ⊔ Finset.univ.sup (h · |>.lattice)) ≤ Fintype.card ι * δ + (1 + T) := by
  classical
  have w i := Bop.deep_zero_iff.2 (P.norm_w i)
  have wu i j : P.w i * P.u j = if i = j then P.q else 0 := by split <;> simp [P.w_u, P.w_u_ne, *]
  have comm j {c : Bop K} (q : c.On Uᶜ) := ((o j).commute q disjoint_compl_right).eq
  have au k p : (∑ j, h j * P.w (k, j)) * P.u p = if k = p.1 then h p.2 * P.q else 0 := by simp [Finset.sum_mul, mul_assoc, wu, Prod.ext_iff, ite_and]
  have lat k : (∑ j, h j * P.w (k, j)).lattice = (Bop.val P.q).act (Finset.univ.sup (h · |>.lattice)) := by
    simp only [Canonical.act_finsetSup, ← Bop.lattice_mul, ← comm _ P.on_q]
    exact le_antisymm (Bop.lattice_le_sup_iff.2 ⟨fun j => P.w (k, j), fun _ => P.norm_w _, by simp [mul_assoc, P.q_w]⟩)
      (Finset.sup_le fun j _ => Bop.lattice_le_iff.2 ⟨_, P.norm_u (k, j), by simp [au]⟩)
  have lies : Lies U (Finset.univ.sup (h · |>.lattice)) := matrixLattice_row_eq_sup h ▸ Lies.act (by sites) (FilledFibreForms.on_toMap fun _ => o)
  have size := FilledFibreForms.len_diag_proj (t := θ) P.on_q P.norm_q P.q_q lies (matrixLattice_row_eq_sup h ▸ matrixLattice_within_ball ..)
  generalize Finset.univ.sup (h · |>.lattice) = N at *
  have within (a : Bop K) Z : a.lattice ≲ ball θ ⊔ Z := (a.lattice_within_ball θ).trans_le le_sup_left
  have part i : Fintype.card ι * len (P.u i * (P.w i * v)).lattice (ball θ ⊔ N) ≤ P.q.rank * (Fintype.card ι * δ + (1 + T)) := by
    have s := sum_len_le (θ := θ) (a := fun k => ∑ j, h j * P.w (k, j)) (b := fun k => ∑ j, P.u (k, j) * P.w (k, j)) (x := ∑ p, P.u p * P.w i * x p)
      (fun _ => .sum fun _ _ => Bop.deep_zero_iff.2 (norm_u_mul_w_le_one ..)) (fun k l => by simp only [Finset.mul_sum, ← mul_assoc, au]; simp +contextual [mul_assoc, P.q_w])
      (fun _ => .sum fun j _ => (deep j).mul (w _)) (.sum fun p _ => (Bop.deep_zero_iff.2 (norm_u_mul_w_le_one ..)).mul (Bop.deep_zero_iff.2 (int p))) p (P.w i * v)
    have e k : (∑ j, h j * P.w (k, j)) * ∑ p, P.u p * P.w i * x p = P.w i * ∑ j, h j * x (k, j) := by
      simp only [Finset.mul_sum, ← mul_assoc, au, ← comm _ (P.on_w i)]; simp [Fintype.sum_prod_type, mul_assoc _ P.q, P.q_w]
    have r : (P.w i * v).rank ≤ P.q.rank := by rw [← P.q_w, mul_assoc]; exact Bop.rank_mul_le_left ..
    have l k : (∑ j, h j * P.w (k, j)).len θ = P.q.rank * len N (ball θ) := by rw [Bop.len, lat]; simpa using size
    simp only [e, ← mul_add, lat, l] at s
    grw [hi, r] at s
    grw [Bop.lattice_mul, (len_mono_right _ (by
      rw [act_sup, ← act_mul, ← map_mul, P.u_q]
      exact sup_le_sup (by simpa using FilledFibreForms.diag_le_self (M := (ball θ : K.Mod Unit)) (P.on_u i) (P.norm_u i) (by sites))
        (by simpa using FilledFibreForms.diag_le_self (P.on_u i) (P.norm_u i) lies)) ((within ..).act _)).trans (len_act_le _ _ _ (within _ ((Bop.val P.q).act N)))]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s; linarith [lo i]
  have sum := Bop.lattice_sum_le .univ fun i => P.u i * (P.w i * v)
  rw [show ∑ i, P.u i * (P.w i * v) = v by simp only [← mul_assoc, ← Finset.sum_mul, P.sum, one_mul]] at sum
  grw [len_mono_left sum _ (finsetSup_within_iff.2 fun _ _ => within ..), len_finsetSup_le _ _ _ fun _ _ => within .., Finset.mul_sum, part, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← Nat.card_eq_fintype_card, P.rank_q, one_mul]

variable (Y) in
def Stable (M : K.Mod ι) : Prop := ∀ᶠ S in Site.large, ∀ r : Y.ringOff Y.sites, Off S r.1 → ‖valueHom Y r‖ ≤ 1 → (diag ι (Bop.val (valueHom Y r))).act M ≤ M

theorem eventually_commute (g : Matrix κ ι (Y.ringOff Y.sites)) : ∀ᶠ S in Site.large, ∀ r : Y.ringOff Y.sites, Off S r.1 →
    (diag κ (Bop.val (valueHom Y r))).comp (toMap (g.map (valueHom Y))) = (toMap (g.map (valueHom Y))).comp (diag ι (Bop.val (valueHom Y r))) :=
  have ⟨_, c, o⟩ := Y.exists_sites fun p : κ × ι => (g p.1 p.2).2.1
  (Site.eventually_subset c).mono fun _ l r k => diag_toMap fun i j =>
    Commute.map (x := r) (y := g i j) (Subtype.ext (funext fun y => (k y).commute ((o (i, j) y).mono l) disjoint_compl_left)) (valueHom Y)

theorem left_comp (g : K.Map κ μ) (f : K.Map ι κ) (m : Type) [Finite m] : (g.comp f).left m = (g.left m).comp (f.left m) := by ext; simp
theorem diag_left (a : K.Map Unit Unit) : diag (ι × μ) a = (diag ι a).left μ := by ext; simp [diag_apply]
theorem diag_right (a : K.Map Unit Unit) : diag (ι × μ) a = (diag μ a).right ι := by ext; simp [diag_apply]

theorem Stable.act {M : K.Mod (ι × μ)} (h : Stable Y M) (g : Matrix κ ι (Y.ringOff Y.sites)) : Stable Y (((toMap (g.map (valueHom Y))).left μ).act M) := by
  filter_upwards [h, eventually_commute g] with S h k r o l
  grw [← act_comp, diag_left, ← left_comp, k r o, left_comp, act_comp, ← diag_left, h r o l]

theorem Reads.eventually_stable (a : Reads Y A X) : ∀ᶠ S in Site.large, ∀ r : Y.ringOff Y.sites, Off S r.1 → (diag κ (Bop.val (valueHom Y r))).image X ≤ X := by
  choose μ _ g m near using fun k : ℕ => a.exists_range (ε := 1 / (k + 1)) (by positivity)
  have t := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) near tendsto_one_div_add_atTop_nhds_zero_nat)
  let _ k := Fintype.ofFinite (μ k)
  filter_upwards [eventually_countable_forall.2 fun k => eventually_commute (.of fun i j => ⟨_, m k i j⟩)] with S h r o
  refine le_of_tendsto_of_tendsto' (((Lin.Map.continuous_image _).tendsto _).comp t) t fun k => ?_
  simp only [Function.comp, gaussValueMap, ← toMap_eq, ← Lin.Map.image_comp]
  exact (congrArg Lin.Map.range (h k r o)).trans_le ((Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top))

theorem right_le_iff {M N : K.Mod ι} : M.right Unit ≤ N.right Unit ↔ M ≤ N :=
  ⟨fun l x m => mem_right.1 (l (x := (x ·.2)) (mem_right.2 fun _ => m)) (), fun _ => by gcongr⟩

theorem exists_forms_le {A B : Type} [Finite A] [Finite B] (ample : D.Ample) (flat : Y.gauss.height D = 0) {S : K.Mod (ι × _)} (l : S ≤ (lat (Y.frame D)).right ι) (c : A → ι → Y.ringOff Y.sites)
    (k : B → ι → Y.ringOff Y.sites) (int : ∀ b j, Y.gauss.Integral (D - D) (k b j)) {T : B → ℝ} (pos : ∀ b, 0 < T b + Y.gauss.height D) {β : A → ℝ} (e : 0 < ε)
    (h : ∀ a E, ∃ M, M ≲ ball θ ∧ Stable Y M ∧ len M (ball θ) ≤ rk (Y.frame E) * β a ∧
      ((toMap (.of fun (_ : Unit) j => valueHom Y (c a j))).left _).act (((Y.gauss.jet D E).right ι).act S) ≤ M) :
    ∃ s : ι → Y.ringOff Y.sites, (∀ j, Y.gauss.Integral D (s j)) ∧ (∀ a, (∑ j, valueHom Y (c a j) * valueHom Y (s j)).len θ ≤ β a + ε) ∧
      ∀ b, len ((rowAct _ (valueHom Y <| k b ·)).act (((Y.gauss.jet D D).right ι).act S)) (ball (T b)) ≤
        rk (Y.frame D) * ((∑ j, valueHom Y (k b j) * valueHom Y (s j)).len (T b) + ε) := by
  obtain ⟨H, t, p, eq, deep, i⟩ := exists_integral c.uncurry θ
  replace i a j : Y.gauss.Integral (H + D - D) (p * c a j :) := (add_sub_cancel_right H D).symm ▸ i (a, j)
  choose E _ z wide using fun a => exists_wide Y (H + D) (lt_add_of_pos_right (β a) e)
  choose M within stable short inside using fun a => h a (H + D + E a)
  obtain ⟨U, u, stable⟩ := Site.exists_large (eventually_all.2 stable)
  obtain ⟨δ, q, tiny, small⟩ := ((eventually_le_nhds (mul_pos (Y.rk_frame D ▸ mul_pos Y.unit_pos ample.volume_pos : 0 < rk (Y.frame D)) e)).and
    (eventually_all.2 fun a => eventually_lt_nhds (sub_pos.2 (wide a)))).exists_gt
  obtain ⟨X, x, image⟩ := exists_sources l
  obtain ⟨s, m, h⟩ := Frames.Vertex.Good.sections (v := Y.gauss) (D := fun _ => D) (F := Sum.elim (fun _ => H + D) fun _ => D) (E := Sum.elim E 0)
    (c := Sum.elim (fun a j => (p * c a j :)) (k · ·)) (θ := Sum.elim (fun _ => t + θ + Y.gauss.height (H + D)) (T · + Y.gauss.height D)) q
    (Sum.forall.2 ⟨fun _ => by simpa [flat], pos⟩) u x (Sum.forall.2 ⟨fun a j => ⟨i a j, (p * c a j).2.2⟩, fun b j => ⟨int b j, (k b j).2.2⟩⟩)
  obtain ⟨s, rfl⟩ : ∃ r : ι → Y.ringOff Y.sites, (r · |>.1) = s := ⟨fun j => ⟨s j, ⟨_, (m j).1.1⟩, (m j).2⟩, rfl⟩
  refine ⟨s, (m · |>.1), fun a => ?_, fun b => ?_⟩
  swap
  · have : len ((∑ j, (Y.act D D (k b j)).comp (X j)).act (ball 0)) (twist (T b + Y.gauss.height D) (Y.gauss.lattice D)) ≤
        rk (Y.frame D) * Y.gauss.depth D (T b + Y.gauss.height D) (∑ j, k b j * s j) + δ := (h (.inr b)).1
    grw [← Y.gauss.len_jet_le D _ (image (int b)).1.within, (image (int b)).2, depth_sum (int b) (m · |>.1), add_sub_cancel_right, tiny] at this
    exact this.trans_eq (mul_add ..).symm
  specialize within a; specialize stable a; specialize short a; specialize inside a
  obtain ⟨N, e⟩ : ∃ N, M a = Lin.Sub.right Unit N := ⟨(M a).comap (.pull Prod.snd), by ext; simp [Unique.forall_iff]⟩
  simp only [e, ← rowAct_right, diag_right, act_right, right_le_iff] at stable inside
  replace within : N ≲ ball θ := within.imp fun _ l => by rwa [e, Lax.map_right, ← ball_right, right_le_iff] at l
  rw [e, ← ball_right, len_right _ _ within, Nat.card_unique, Nat.cast_one, one_mul] at short
  have upper : ∀ M ≤ Y.gauss.lattice (H + D + E a), (∀ r, Y.gauss.Integral (E a) r → Off (Y.sites ∪ U) r →
      (Y.act (H + D) _ r).act ((∑ j, (Y.act D (H + D) (p * c a j :)).comp (X j)).act (ball 0)) ≤ M) →
      rk (Y.frame (E a)) * Y.gauss.depth (H + D) (t + θ + Y.gauss.height (H + D)) (∑ j, (p * c a j :) * s j) ≤
        len M (twist (t + θ + Y.gauss.height (H + D)) (Y.gauss.lattice _)) + δ := (h (.inl a)).2
  have := upper (_ ⊓ (Y.gauss.jet _ _).submodulePreimage (twist t N)) inf_le_left fun r int o => le_inf
    ((act_mono _ (image (i a)).1).trans (Y.gauss.act_le_lattice (by simpa) (o.mono (by simp)))) (by
      have off : Off Y.sites r := o.mono (by simp)
      rw [← act_le_iff, Y.gauss.act_jet ⟨by simpa using int.1, off⟩, (image (i a)).2]
      simp only [map_mul, eq]
      grw [rowAct_power, inside, act_twist, twist_le_twist_iff]
      exact stable ⟨r, ⟨_, int.1⟩, off⟩ (o.mono (by simp)) (norm_value_le int (z a)))
  rw [depth_sum (i a) (m · |>.1), Y.gauss.len_eq_jet _ inf_le_left.within, map_add _ _ (E a), z, add_zero, add_sub_cancel_right, act_inf_preact] at this
  simp only [map_mul, eq, mul_assoc, ← Finset.mul_sum] at this
  replace within t := within.trans (ball_within_ball _ t)
  grw [len_mono_left inf_le_right _ (twist_within_iff.2 (within _)), FilledFibreForms.lattice_power_mul, len_twist_ball (Bop.lattice_within _), len_twist_ball (within 0), short] at this
  exact (lt_of_mul_lt_mul_left (this.trans_lt (lt_sub_iff_add_lt'.1 (small a))) (rk_nonneg (Y.frame (E a)))).le

theorem Reads.exists_modules (a : Reads Y A X) (p : 0 < θ) (e : 0 < ε) : ∃ (μ : Type) (_ : Fintype μ) (_ : Nonempty μ) (g : Matrix κ μ (Y.ringOff Y.sites)),
    gap θ (matrixLattice (g.map (valueHom Y))) X ≤ ε ∧ ∃ U, U.Countable ∧ ∀ E, ∃ M, M ≲ ball θ ∧ Stable Y M ∧ Lies U M ∧
      (lat (Y.gauss.jets E)).right κ ⊓ (ball θ ⊔ sub (X.left _)) ⊔ columns (Y.gauss.jets E) (g.map (valueHom Y)) ≤ M ∧
      len M (ball θ ⊔ columns (Y.gauss.jets E) (g.map (valueHom Y))) ≤ rk (Y.frame E) * ε := by
  classical
  obtain ⟨μ, _, _, g, small⟩ : ∃ (μ : Type) (_ : Fintype μ) (_ : Nonempty μ) (g : Matrix κ μ _), gap θ (matrixLattice (g.map (valueHom Y))) X ≤ ε :=
    have ⟨μ, _, g, l⟩ := a.exists_gap_matrixLattice_le p e
    ⟨μ ⊕ Unit, inferInstance, inferInstance, g.fromCols 0, by
      rwa [Matrix.fromCols_map, matrixLattice_fromCols, sup_eq_left.2 (by rw [matrixLattice, show toMap _ = 0 by ext; simp [Bop.toMap_apply]]; simp)]⟩
  obtain ⟨U, u, sub, oX, og⟩ := Site.exists_large ((Site.eventually_subset Y.countable).and ((eventually_on X).and (eventually_on (toMap (g.map (valueHom Y))).graph)))
  refine ⟨μ, ‹_›, ‹_›, g, small, U, u, fun E => ?_⟩
  have w : (lat (Y.gauss.jets E)).right κ ≲ ball θ := lat_right (κ := κ) (Y.gauss.jets E) ▸ lat_within_ball ..
  have oJ : On U (Y.gauss.jets E) := On.mono (Rep.jets Y.gauss E).on_space sub
  have s (κ : Type) [Fintype κ] : Stable Y ((lat (Y.gauss.jets E)).right κ) := .of_forall fun _ _ _ l => by grw [diag_right, act_right, act_jets_le l]
  have lies : Lies U (columns (Y.gauss.jets E) (g.map (valueHom Y))) := Lies.act (by sites) (Class.HasMap.left og)
  refine ⟨_, sup_within_iff.2 ⟨inf_le_left.trans_within w, columns_within _⟩, ?_, by sites, le_rfl, ?_⟩
  · filter_upwards [s κ, (s μ).act g, a.eventually_stable] with S a b c r o l
    rw [act_sup]
    refine sup_le_sup (le_inf ((act_mono _ inf_le_left).trans (a r o l)) ?_) (b r o l)
    grw [inf_le_right, act_sup, FilledFibreForms.diag_le_ball (Bop.norm_le_one_iff.1 l) le_rfl, zero_add, act_sub, diag_left, Lin.Map.image_left, c r o]
  have one : toMap ((1 : Matrix κ κ _).map (valueHom Y)) = 1 := by
    rw [Matrix.map_one _ (map_zero _) (_root_.map_one _)]
    ext x k; rw [Bop.toMap_apply, Fintype.sum_eq_single k fun _ n => by simp [n.symm]]; simp
  have x := (a.sup (reads_range g)).len_columns (f := (1 : Matrix κ κ _)) (by simp only [matrixLattice, one, act_one, le_rfl]) p E
  have y := (len_left_eq g (columns_le_sub (1 : Matrix κ κ _) E)).trans ((even_len 1 g θ).2 E)
  rw [show (toMap (g.map (valueHom Y))).range = span (matrixLattice (g.map (valueHom Y))) by simp] at x
  rw [len_sup_of_le le_sup_right, ← len_left_eq g (by grw [inf_le_left, lat_le_sub])]
  generalize matrixLattice (g.map (valueHom Y)) = N at x y small ⊢
  simp only [columns, matrixLattice, one, show (1 : K.Map κ κ).left (Fin (Y.dim E)) = 1 by ext; simp, act_one] at x y
  have top := (abs_le.1 (abs_len_le p.le le_rfl N (X ⊔ span N))).1
  rw [len_eq_of_le_right _ (Y := ball θ ⊔ ValuedField.sub ((X ⊔ span N).left _)) (by rw [Lax.map_left]; gcongr; exact span_le_iff.1 le_sup_right) (w.trans_le le_sup_left), x] at y
  refine (len_mono_left (by gcongr; exact le_sup_left) _ (inf_le_left.trans_within (w.trans_le le_sup_left))).trans ((eq_sub_of_add_eq' y).trans_le ?_)
  have : dist (span N) (X ⊔ span N) ≤ dist (span N) X := by simpa using dist_sup_sup (span N) (span N) X (span N)
  have z := rk_nonneg (Y.frame E)
  grw [gap, this, ← gap, small] at top
  linear_combination rk (Y.frame E) * top

theorem len_act_le_add {f : K.Map ι κ} {M N} (l : f.act (ball θ) ≤ ball θ) (w : M ≲ ball θ) (k : N ≤ M) :
    len (f.act M) (ball θ) ≤ len M (ball θ ⊔ N) + len (f.act N) (ball θ) := by
  rw [len_eq_of_le_left (act_mono f k) _ ((w.act f).trans_le l)]
  exact add_le_add ((len_mono_right _ (by grw [act_sup, l, sup_comm]) ((w.trans_le le_sup_left).act f)).trans (len_act_le f _ _ (w.trans_le le_sup_left))) le_rfl

theorem act_select_le {N} {k : Fin N} {f : Matrix κ ι (Y.ringOff Y.sites)} {g : Matrix κ μ _} {G : Matrix κ (ι ⊕ Fin N × μ) _} {S Z}
    (jets : (Y.gauss.jet D E).act (lat (Y.frame D)) ≤ lat (Y.gauss.jets E)) (int : matrixLattice (f.map (valueHom Y)) ≤ ball 0) (l : S ≤ (lat (Y.frame D)).right ι)
    (inside : ((toMap (f.map (valueHom Y))).left _).act (((Y.gauss.jet D E).right ι).act S) ≤ Z)
    (e : ∀ i, (∀ j, G i (.inl j) = f i j) ∧ ∀ p, G i (.inr p) = if p.1 = k then g i p.2 else 0) :
    ((toMap (G.map (valueHom Y))).left _).act (((Y.gauss.jet D E).right _).act (S.comap (.pull fun p => (.inl p.1, p.2)) ⊓ (lat (Y.frame D)).right _)) ≤
      (lat (Y.gauss.jets E)).right κ ⊓ Z ⊔ columns (Y.gauss.jets E) (g.map (valueHom Y)) := by
  have a : ((toMap (f.map (valueHom Y))).left _).act (((Y.gauss.jet D E).right ι).act S) ≤ (lat (Y.gauss.jets E)).right κ := by
    grw [l, act_right, jets, ← lat_right (κ := κ)]; exact le_inf (by simpa using! columns_le_sub f E) (columns_le_ball int _)
  refine le_trans (act_le_iff.2 (act_le_iff.2 fun x ⟨m, h⟩ => (mem_preact _).2 ((mem_preact _).2 ?_)))
    (sup_le_sup (le_inf a inside) (act_mono _ (show ((Y.gauss.jet D E).right μ).act ((lat (Y.frame D)).right μ) ≤ _ by grw [act_right, jets])))
  simp only [Lin.Sub.mem_sup, mem_act, exists_exists_and_eq_and]
  refine ⟨_, Lin.Sub.mem_comap.1 m, fun p => x (.inr (k, p.1), p.2), mem_right.2 fun j => mem_right.1 h (.inr (k, j)), ?_⟩
  generalize valueHom Y = φ
  ext; simp [Bop.onMap_toMap_apply, e, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single k fun _ n => by simp [n]]; simp

theorem len_le_fold (P : Packing K κ U) {g : Matrix κ μ (Bop K)} (comm : ∀ l i j, Commute (P.u l * P.w l) (g i j)) {M} (w : M ≲ ball θ)
    (h : ∀ l, len ((toMap (fold P l)).act M) (ball θ ⊔ (toMap (fold P l)).act (matrixLattice g)) ≤ δ) : len M (ball θ ⊔ matrixLattice g) ≤ Fintype.card κ * δ := by
  have k (a : Bop K) : (diag κ (Bop.val a)).act M ≲ ball θ ⊔ matrixLattice g := (diag_within _ (w.trans (ball_within_ball ..))).trans_le le_sup_left
  refine ((len_mono_left (le_sup_unfold P (f := .id _) rfl M) _ (finsetSup_within_iff.2 fun _ _ => k _)).trans (len_finsetSup_le _ _ _ fun _ _ => k _)).trans
    ((Finset.sum_le_sum fun l _ => le_trans ?_ (h l)).trans (by simp))
  replace w := ((w.act _).trans_le (fold_ball P l θ)).trans_le (le_sup_left (b := (toMap (fold P l)).act (matrixLattice g)))
  rw [AddMonoidHom.id_apply, ← unfold_fold, act_comp]
  refine (len_mono_right _ ?_ (w.act _)).trans (len_act_le _ _ _ w)
  grw [act_sup, unfold_ball, ← act_comp, unfold_fold, matrixLattice, ← act_comp, diag_toMap (comm l), act_comp,
    FilledFibreForms.diag_le_ball (Bop.norm_le_one_iff.1 (norm_u_mul_w_le_one ..)) le_rfl, add_zero]

theorem Reads.exists_column (a : Reads Y A X) {f : Matrix κ ι (Y.ringOff Y.sites)} (int : matrixLattice (f.map (valueHom Y)) ≤ ball 0) (ample : D.Ample)
    (flat : Y.gauss.height D = 0) (p : 0 < θ) (e : 0 < ε) {S} (l : S ≤ (lat (Y.frame D)).right ι)
    (inside : ∀ E, ((toMap (f.map (valueHom Y))).left _).act (((Y.gauss.jet D E).right ι).act S) ≤ ball θ ⊔ sub (X.left _)) :
    ∃ s : Matrix ι Unit (Y.ringOff Y.sites), (∀ j, Y.gauss.Integral D (s j ())) ∧ len (matrixLattice ((f * s).map (valueHom Y))) (ball θ ⊔ sub X) ≤ ε ∧
      ∀ j, len (S.map (.pull (j, ·))) (ball θ) ≤ rk (Y.frame D) * ((valueHom Y (s j ())).len θ + ε) := by
  classical
  wlog ne : Nonempty κ generalizing κ
  · obtain ⟨s, i, -, k⟩ := this (κ := Unit) (f := 0) .top (toMap_ball (by simp) 0) (by simp) inferInstance
    have := not_nonempty_iff.1 ne
    exact ⟨s, i, (len_of_le fun x _ => Subsingleton.elim 0 x ▸ zero_mem _).trans_le e.le, k⟩
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt e (Fintype.card κ * 3 + 1)
  obtain ⟨μ, _, _, g, near, U, u, modules⟩ := a.exists_modules p q
  obtain ⟨_, P, F, -, eF, comm⟩ := exists_packing (μ := κ) g
  obtain ⟨T, pT, deep⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun l => eventually_all.2 fun j =>
    have ⟨t, h⟩ := (valueHom Y ((F l * g) () j)).exists_deep; (eventually_ge_atTop (θ - t)).mono fun T _ => h.mono (s := θ - T))).exists
  obtain ⟨N, large⟩ := exists_nat_gt ((1 + T) / δ)
  have pN : (0 : ℝ) < N := large.trans' (by positivity)
  have : Nonempty (Fin N) := ⟨0, Nat.cast_pos.1 pN⟩
  obtain ⟨V, v, sY, sU, oF, oh⟩ := Site.exists_large ((Site.eventually_subset Y.countable).and ((Site.eventually_subset u).and
    ((eventually_all.2 fun l => eventually_on (toMap (fold P l)).graph).and
      (eventually_all.2 fun l => eventually_all.2 fun j => eventually_on (Bop.val (valueHom Y ((F l * g) () j))).graph))))
  obtain ⟨Q⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Fin N × μ) v
  have pQ : 0 < Q.q.rank := pos_of_mul_pos_right (Q.rank_q ▸ one_pos) (Nat.cast_nonneg (Nat.card (Fin N × μ)))
  obtain ⟨η, z, z₁, z₂, z₃⟩ := ((eventually_le_nhds e).and ((eventually_le_nhds pQ).and (eventually_le_nhds (mul_pos pQ q)))).exists_gt
  have off := Set.compl_subset_compl.2 sY
  obtain ⟨G, eG⟩ : ∃ G : Fin N → Matrix κ (ι ⊕ Fin N × μ) _, ∀ k i, (∀ j, G k i (.inl j) = f i j) ∧ ∀ p, G k i (.inr p) = if p.1 = k then g i p.2 else 0 :=
    ⟨fun k => f.fromCols (.of fun i p => if p.1 = k then g i p.2 else 0), by simp⟩
  have jets E : ((Y.gauss.jet D E).act (lat (Y.frame D))) ≤ lat (Y.gauss.jets E) := by simpa [flat, Y.gauss_lattice] using Y.gauss.jet_le D E
  obtain ⟨s, i, hi, lo⟩ := exists_forms_le (A := κ × (Fin N × μ) × Fin N) (B := ι ⊕ Fin N × μ) (θ := θ) ample flat
    (inf_le_right (a := S.comap (.pull fun p => (.inl p.1, p.2)))) (fun a j => Y.constOff _ ((Q.on_w a.2.1).mono off) * (F a.1 * G a.2.2) () j)
    (Sum.elim (fun j => Pi.single (.inl j) 1) fun i => Sum.elim 0 fun p => Y.constOff _ (((Q.on_u p).mul (Q.on_w i)).mono off))
    (Sum.forall.2 ⟨fun j k => by simp only [Sum.elim_inl, Pi.single_apply, sub_self]; split; exacts [.one, .zero],
      fun i => Sum.forall.2 ⟨fun _ => .zero, fun _ => sub_self D ▸ .const (norm_u_mul_w_le_one ..)⟩⟩) (T := Sum.elim (fun _ => θ) fun _ => T) (by simp [flat, p, pT])
    (β := fun a => Q.q.rank * (len (matrixLattice ((F a.1 * g).map (valueHom Y))) (ball θ) + δ)) z fun ⟨l₀, i, k⟩ E => by
      obtain ⟨M, w, stable, lies, le, short⟩ := modules E
      have b : ((toMap (fold P l₀)).left (Fin (Y.dim E))).act (ball θ) ≤ ball θ := by
        grw [← ball_left, act_left, fold_ball, ball_left]
      replace lies := Lies.act (Lies.mono lies sU) (Class.HasMap.left (α := Fin (Y.dim E)) (oF l₀))
      have w' := (((w.act _).trans_le b).trans (ball_within_ball _ 0))
      refine ⟨(diag _ (Bop.val Q.q)).act _, diag_within _ w', ?_, ?_, ?_⟩
      · simpa only [eF, Bop.toMap_unit, Matrix.map_apply, Matrix.of_apply, Rep.const, diag_left, Reduction.ValuationRanks.Valuations.diag_unit] using
          (stable.act (F l₀)).act (.of fun (_ _ : Unit) => Y.constOff _ (Q.on_q.mono off))
      · have := (len_columns_jets_eq_rk_mul_len_matrixLattice (F l₀ * g) θ).2 E
        nth_rw 1 [Matrix.map_mul, eF, FilledFibreForms.columns_mul] at this
        grw [FilledFibreForms.len_diag_proj Q.on_q Q.norm_q Q.q_q lies w', len_act_le_add b w (le_sup_right.trans le), short, this]; linarith
      refine le_trans ?_ (act_mono _ (FilledFibreForms.diag_le_self (Q.on_w i) (Q.norm_w i) lies))
      refine le_of_eq_of_le ?_ (act_mono _ (act_mono _ (act_mono _ ((act_select_le (jets E) int l (inside E) (eG k)).trans le))))
      rw [← act_mul, ← map_mul, ← map_mul, Q.q_w, ← eF]
      generalize ((Y.gauss.jet D E).right (ι ⊕ Fin N × μ)).act _ = Z
      rw [diag_left, Reduction.ValuationRanks.Valuations.diag_unit, show Bop.val (Q.w i) = toMap (.of fun _ _ => Q.w i) by rw [Bop.toMap_unit]; rfl]
      simp only [← act_comp, ← left_comp, ← Bop.toMap_mul, ← Matrix.map_mul]
      congr 3; ext : 1
      rw [Matrix.mul_apply (M := .of _)]; simp only [Matrix.of_apply, map_mul, Rep.const, Fintype.sum_unique, Matrix.map_apply]
  have bounded {Z} : ((Y.gauss.jet D D).right (ι ⊕ Fin N × μ)).act (Z ⊓ (lat (Y.frame D)).right _) ≲ ball 0 :=
    LE.le.within (by grw [inf_le_right, act_right, jets, lat_le_ball, ball_right])
  have norm j := norm_value_le (i j) flat
  refine ⟨.of fun j _ => s (.inl j), fun _ => i _, ?_, fun j => ?_⟩
  swap
  · have le : S.map (.pull (j, ·)) ≤ lat (Y.frame D) := map_le_iff.2 fun x m => by simpa using mem_right.1 (l m) j
    rw [← Canonical.len_frame le, Y.gauss.len_eq_jet _ (Y.gauss_lattice D ▸ le.within), flat, sub_zero]
    refine (len_mono_left (act_le_iff.2 (map_le_iff.2 fun x m => ?_)) _ (rowAct_within _ bounded)).trans
      ((lo (.inl j)).trans (mul_le_mul_of_nonneg_left (by simpa [Pi.single_apply]) (rk_nonneg _)))
    simp only [Lin.Sub.mem_comap, mem_preact, mem_act, exists_exists_and_eq_and]
    refine ⟨fun p => p.1.elim (fun j => x (j, p.2)) 0, ⟨by simpa, mem_right.2 (Sum.forall.2 ⟨mem_right.1 (l m), fun _ => zero_mem _⟩)⟩, ?_⟩
    rw [rowAct_apply, Fintype.sum_eq_single (.inl j) fun _ n => by simp [n]]; simp
  have rows l₀ : len (valueHom Y (∑ j, (F l₀ * f) () j * s (.inl j))).lattice (ball θ ⊔ matrixLattice ((F l₀ * g).map (valueHom Y))) ≤ 3 * δ := by
    have := len_le_of_rows (δ := 2 * δ) (v := valueHom Y (∑ j, (F l₀ * f) () j * s (.inl j))) Q (oh l₀) (deep l₀) (norm <| .inr ·) pT.le (fun i k => ?_) fun i => ?_
    · rw [← matrixLattice_row_eq_sup, Fintype.card_fin] at this
      exact le_of_mul_le_mul_left (this.trans (by linarith [(div_lt_iff₀ q).1 large])) pN
    · refine le_of_eq_of_le (congrArg (Bop.len · θ) ?_) ((hi (l₀, i, k)).trans ((add_le_add le_rfl z₃).trans_eq (by rw [← matrixLattice_row_eq_sup, ← mul_add, add_assoc, two_mul]; rfl)))
      simp only [map_mul _ (Y.constOff ..), Rep.const, mul_assoc, ← Finset.mul_sum]
      simp only [← map_mul, ← map_sum, ← map_add]
      congr 2; simp [Matrix.mul_apply, eG, Fintype.sum_prod_type]
    refine le_of_mul_le_mul_left ?_ (Y.rk_frame D ▸ mul_pos Y.unit_pos ample.volume_pos : 0 < rk (Y.frame D))
    nth_rw 1 [← Y.gauss.rk_jets, mul_comm, ← len_lat_ball _ pT.le, ← jet_lat flat]
    refine (len_mono_left (fun x m => ?_) _ (rowAct_within _ bounded)).trans
      ((lo (.inr i)).trans (mul_le_mul_of_nonneg_left (by simp only [Fintype.sum_sum_type, Sum.elim_inr, Rep.const]; simpa) (rk_nonneg _)))
    choose y mem eq using fun p => (mem_act _).1 (FilledFibreForms.diag_le_self ((Q.on_u i).mul (Q.on_w p)) (norm_u_mul_w_le_one ..)
      (Lies.mono (Lies.act (M := lat (Y.frame D)) (Y.gauss_lattice D ▸ Y.gauss.lies_lattice D) (Y.gauss.on_jet D D)) sY) ((mem_act _).2 ⟨x, m, rfl⟩))
    simp only [mem_act, exists_exists_and_eq_and]
    refine ⟨fun p => p.1.elim 0 (y · p.2), ⟨by simpa using! zero_mem S, mem_right.2 (Sum.forall.2 ⟨fun _ => zero_mem _, mem⟩)⟩, ?_⟩
    have one : ∑ p, Q.u p * Q.w i * (Q.u i * Q.w p) = 1 := (Finset.sum_congr rfl fun _ _ => by rw [mul_assoc, ← mul_assoc (Q.w i), Q.w_u, Q.q_w]).trans Q.sum
    simp only [rowAct_apply, Fintype.sum_sum_type, Sum.elim_inr, Rep.const]
    simpa [eq] using congr(sub.onMap (diag _ (Bop.val $one)) x)
  have le : matrixLattice ((f * Matrix.of fun j (_ : Unit) => s (.inl j)).map (valueHom Y)) ≤ ball 0 := by
    rw [Matrix.map_mul, matrixLattice, Bop.toMap_mul, act_comp]; exact (act_mono _ (toMap_ball (fun _ _ => norm _) 0)).trans int
  have sum := len_le_fold P comm (M := matrixLattice ((f * Matrix.of fun j (_ : Unit) => s (.inl j)).map (valueHom Y))) (matrixLattice_within_ball _ θ) fun l₀ => (rows l₀).trans_eq' (by
    simp only [← act_comp, ← Bop.toMap_mul, ← eF, ← Matrix.map_mul, ← Matrix.mul_assoc, Bop.toMap_unit]; rfl)
  linarith [(abs_le.1 (abs_len_le p.le le (matrixLattice (g.map (valueHom Y))) X)).2]

end SteinbergForms.Cover.Lengths
