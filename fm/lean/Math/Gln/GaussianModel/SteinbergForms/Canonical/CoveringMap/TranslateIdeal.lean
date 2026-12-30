import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.CoordinatePower
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Expressions

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.FilledFibreForms Cover.Flags Lin.Sub Finset
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (std deg)
open scoped MatrixGroups

theorem exists_perm_into {R S U : Set Site} (r : R.Countable) (u : U.Countable) (sub : R ⊆ S) (spare : (S \ R).Infinite) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ R, g s = s) ∧ g '' U ⊆ S := by
  classical
  obtain ⟨f, inj⟩ := Set.countable_iff_exists_injOn.1 u
  have m (k) := (spare.natEmbedding _ k).2
  have i := Subtype.val_injective.comp (spare.natEmbedding _).injective
  obtain ⟨g, e⟩ := Site.exists_extend (r.union u) (f := fun s => if s ∈ R then s else spare.natEmbedding _ (f s)) fun a x b y h => by
    dsimp only at h; split_ifs at h with p q q
    exacts [h, ((m _).2 (h ▸ p)).elim, ((m _).2 (h ▸ q)).elim, inj (x.resolve_left p) (y.resolve_left q) (i h)]
  exact ⟨g, fun s k => by simp [e s (.inl k), k], Set.image_subset_iff.2 fun s k => by rw [Set.mem_preimage, e s (.inr k)]; split; exacts [sub ‹_›, (m _).1]⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo]

omit [n.AtLeastTwo] in
@[simp] theorem deg_moved (b : SL(n, ℚ_[ℓ])) (D : Filling.Divisor n) : deg (D.mapDomain (b • ·)) = deg D := Finsupp.linearCombination_mapDomain ..

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {J : Type} [Fintype J] {D E F : Filling.Divisor n} {a : Y.Pt → Bop K} {θ Θ x γ : ℝ} {S : Set Site}
set_option linter.unusedSectionVars false

theorem exists_exact {D : J → _} {c : J → _} (hc : ∀ j, Y.Acts (D j) F (c j)) (k : J) {Z : K.Mod (Fin (Y.dim (D k)))}
    (h : ∀ z ∈ Z, ∃ x : ∀ j, Fin (Y.dim (D j)) → _, x k = z ∧ (∀ j, x j ∈ Y.gauss.lattice (D j)) ∧ ∑ j, Y.app (D j) F (c j) (x j) = 0) :
    ∃ s : J → Y.Pt → Bop K, (∀ j, Y.gauss.Integral (D j) (s j)) ∧ ∑ j, c j * s j =ᶠ[Y.large] 0 ∧
      len Z (twist θ (Y.gauss.lattice (D k))) ≤ rk (Y.frame (D k)) * Y.gauss.depth (D k) θ (s k) := by
  classical
  let π (j) : K.Map (Σ j, Fin (Y.dim (D j))) (Fin (Y.dim (D j))) := .ofMat (.pull fun i => ⟨j, i⟩)
  obtain ⟨X, e⟩ := exists_act_ball (M := (inter fun j => (π j).submodulePreimage (Y.gauss.lattice (D j))) ⊓ (∑ j, (Y.act (D j) F (c j)).comp (π j)).submodulePreimage ⊥) <| inf_le_left.trans_within <| by
    rw [← sigma_ball]; exact Within.inter fun j => by simpa [π, Lin.Map.submodulePreimage] using (Y.gauss.bounded (D j)).comap _
  have l := e.le
  simp only [le_inf_iff, le_inter_iff, ← act_le_iff, ← act_comp] at l
  obtain ⟨s, hs, r⟩ := Y.gauss.exists_forms (A := Bool) (F := (cond · F (D k))) (c := (cond · c (Pi.single k 1))) _ l.1 <|
    Bool.rec (fun j => by obtain rfl | e := eq_or_ne j k; exacts [by simpa using .one le_rfl, by simpa [e] using .zero]) hc
  refine ⟨s, (hs · |>.1), Frames.List.Vanishes.eq_zero fun t => (r true).1 t (le_trans (le_of_eq (congrArg (Lin.Map.act · _) (Lin.Map.ext fun x => ?_))) (l.2.trans bot_le)), ?_⟩
  · exact (Lin.Map.sum_apply ..).trans (Lin.Map.sum_apply (X x) _ fun j => (Y.act (D j) F (c j)).comp (π j)).symm
  have r : let B := Frames.rowImage (D k) (Pi.single k 1) fun j => (π j).comp X; B ≤ Y.gauss.lattice (D k) →
      len B (twist θ (Y.gauss.lattice (D k))) ≤ rk (Y.frame (D k)) * Y.gauss.depth (D k) θ (∑ j, (Pi.single k 1 : J → Y.Pt → Bop K) j * s j) := (r false).2.2 θ
  rw [Frames.rowImage, Fintype.sum_eq_single k fun _ h => by simp [h], Fintype.sum_eq_single k fun _ h => by simp [h], Pi.single_eq_same, one_mul, act_comp,
    Y.act_self ((l.1 k).trans inf_le_left)] at r
  refine (len_mono_left (fun z m => ?_) _ (by within [l.1 k])).trans (r (l.1 k))
  obtain ⟨x, rfl, a, b⟩ := h z m
  rw [act_comp, e, mem_act]
  exact ⟨fun p => x p.1 p.2, ⟨by simp [mem_preact, π, a], (mem_preact _).2 (by simpa [π] using b)⟩, by simp [π]⟩

theorem exists_narrow {D : J → _} {c : J → _} (hc : ∀ j, Y.Acts (D j) F (c j)) (le : E ≤ F) (flat : Y.gauss.height (F - E) = 0) (p : 0 ≤ θ) :
    ∃ (u : _) (z : J → _), Y.gauss.Integral E u ∧ (∀ j, Y.gauss.Integral (D j) (z j)) ∧ u =ᶠ[Y.large] ∑ j, c j * z j ∧ rk (Y.frame E) * (θ - Y.gauss.depth E θ u) ≤
      len (Y.gauss.lattice F) ((univ.sup fun j => (Y.act (D j) F (c j)).act (Y.gauss.lattice _)) ⊔ twist θ (Y.gauss.lattice F)) := by
  set I := univ.sup fun j => (Y.act (D j) F (c j)).act (Y.gauss.lattice _)
  obtain ⟨s, int, sum, long⟩ := exists_exact (θ := θ) (D := Option.elim' E D) (c := Option.elim' 1 c) (Option.rec (.one le) hc) none
    (Z := Y.gauss.lattice E ⊓ (Y.act E F 1).submodulePreimage I) fun z m => by
      obtain ⟨y, k, e⟩ := exists_sum_eq ((mem_preact _).1 m.2)
      choose x k eq using fun j => (mem_act _).1 (k j)
      have sum : Y.app E F 1 z + ∑ j, Y.app (D j) F (c j) (-x j) = 0 := by simp [eq, e]; exact add_neg_cancel _
      refine ⟨fun | none => z | some j => -x j, rfl, ?_, (Fintype.sum_option _).trans sum⟩
      rintro (_ | j); exacts [m.1, neg_mem (k j)]
  refine ⟨s none, (-s ·), int none, fun j => (int j).neg, sum.mono fun y e => by simpa [eq_neg_iff_add_eq_zero] using e, ?_⟩
  have := Y.gauss.bounded E; have := Y.gauss.bounded F
  have a := len_sup_twist_mono (Y.gauss.act_le_lattice (flat ▸ Y.gauss.vanishes_one (sub_nonneg.2 le)).integral .one) (le_refl I) p
  rw [len_act_eq _ _ _ (by within), ← len_inf] at a
  refine le_trans ?_ ((len_mono_right (Y.gauss.lattice E) (show _ ≤ Y.gauss.lattice E ⊓ (Y.act E F 1).submodulePreimage I ⊔ twist θ (Y.gauss.lattice E) from fun z m => ?_)
    ⟨θ, le_inf (twist_le _ p) (act_le_iff.1 (by simp))⟩).trans a)
  · have := len_eq_of_le_left (inf_le_left (a := Y.gauss.lattice E) (b := (Y.act E F 1).submodulePreimage I)) (twist θ (Y.gauss.lattice E))
    rw [len_twist_self _ p, Y.gauss.span_lattice] at this
    linarith [show len (Y.gauss.lattice E ⊓ (Y.act E F 1).submodulePreimage I) (twist θ (Y.gauss.lattice E)) ≤ rk (Y.frame E) * Y.gauss.depth E θ (s none) from long]
  · obtain ⟨i, k, _, l, e⟩ := Lin.Sub.mem_sup.1 ((mem_preact _).1 m.2)
    obtain ⟨y, l', rfl⟩ := (mem_act _).1 ((act_twist ..).ge l)
    exact Lin.Sub.mem_sup.2 ⟨z - y, ⟨sub_mem (H := Y.gauss.lattice E) m.1 (twist_le _ p l'), (mem_preact _).2 (by simpa [← e])⟩, y, l', by simp⟩

theorem le_len_row {c : J → _} (h : ∀ j, Y.gauss.Integral (E - D) (c j) ∧ Off Y.sites (c j)) :
    rk (Y.frame D) * Y.gauss.mean (fun y => len (univ.sup (c · y |>.lattice) ⊓ ball (-Y.gauss.height (E - D))) (ball (θ - Y.gauss.height (E - D)))) ≤
      len (univ.sup fun j => (Y.act D E (c j)).act (Y.gauss.lattice D)) (twist θ (Y.gauss.lattice E)) := by
  have w := (Finset.sup_le (s := univ) fun j _ => Y.gauss.act_le_lattice (h j).1 (h j).2).within
  have := (Frames.List.Reads.finsetSup (v := Y.gauss) (E := D) (fun j => .act (.ball (-Y.gauss.height D)) (h j).1.mem (h j).2) univ).len_eq (-Y.gauss.height E) (θ - Y.gauss.height E)
  refine le_trans (le_of_eq (congrArg _ (congrArg _ (funext fun y => ?_)))) (this.ge.trans ((len_mono_left (inf_le_left.trans (Finset.sup_le fun j m => ?_)) _
    (Y.gauss.jet_within D w)).trans (Y.gauss.len_jet_le D θ w)))
  · rw [show (univ.sup fun j => (Bop.val (c j y)).act (ball (-Y.gauss.height D))) = twist (-Y.gauss.height D) (univ.sup (c · y |>.lattice)) by
      simp only [GaussianFoundations.Hom.map_finsetSup, Bop.lattice, ← act_twist, twist_ball, add_zero], len_twist_inf_ball, map_sub]
    ring_nf
  · rw [← Y.gauss.onto le_rfl, ← Y.gauss.act_jet ⟨(h j).1.mem, (h j).2⟩]; exact act_mono _ (le_sup_of_le m le_rfl)

theorem lead_sup_le {c : J → Bop K} {U : J → Set Site} (o : ∀ j, (c j).On (U j)) (d : Pairwise fun i j => Disjoint (U i) (U j)) (t) (s : Finset J) :
    (1 - rk (lead t (s.sup (c · |>.lattice)))) * (1 + ∑ j ∈ s, (c j).count t) ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s m ih =>
    have x := (o j).lattice
    have y : Lies (U j)ᶜ (s.sup (c · |>.lattice)) := Class.finsetSup _ fun k l => ((o k).mono (d fun e => m (e ▸ l) : Disjoint (U k) (U j)).subset_compl_right).lattice
    have pos := sum_nonneg fun j (_ : j ∈ s) => (count_mem t (c j)).1
    rw [sup_cons, sum_cons]
    generalize s.sup (c · |>.lattice) = M, ∑ j ∈ s, (c j).count t = z at *
    have : 1 - rk (lead t ((c j).lattice ⊔ M)) ≤ (1 - (c j).count t) * (1 - rk (lead t M)) := by
      linarith [rk_mono (sup_le (lead_mono (le_refl t) (le_sup_left (a := (c j).lattice) (b := M))) (lead_mono le_rfl le_sup_right)),
        rk_sup_add_inf (lead t (c j).lattice) (lead t M), show rk (lead t (c j).lattice ⊓ lead t M) = (c j).count t * _ from Indep.rk_inf (by sites),
        show (c j).count t = rk (lead t (c j).lattice) from rfl]
    obtain ⟨a, b⟩ := count_mem t (c j)
    have := sub_nonneg.2 (rk_le_one (lead t M))
    nlinarith [mul_nonneg (mul_nonneg this a) (add_nonneg a pos)]

theorem mean_sup {l m : ℕ} {f : Fin (l + 1) → _} (mix : Y.Mixes γ f) (mem : a ∈ Y.forms D) (o : ∀ y, (a y).On S) {σ : Fin m × Fin (l + 1) → Equiv.Perm Site}
    (d : Pairwise fun i j => Disjoint (σ i '' S) (σ j '' S)) {t} (p : 0 < θ) (le : θ ≤ Θ) (px : 0 < x) (pm : 0 < m) (long : x * θ ≤ Y.gauss.length t (θ + t) a) :
    (Θ - θ) * (1 - (γ + 1 / m) / x) ≤ Y.gauss.mean fun y => len ((univ.sup fun j => (σ j • a (f j.2 y)).lattice) ⊓ ball t) (ball (Θ + t)) := by
  replace le := sub_nonneg.2 le
  replace mix := mix _ a mem t (θ + t)
  rw [add_sub_cancel_right, abs_of_pos p, ← div_le_iff₀ p] at mix
  refine le_trans (b := Y.gauss.mean fun y => (Θ - θ) * (1 - (|(∑ j, lenIn t (θ + t) (a (f j y))) / (l + 1) - Y.gauss.length t (θ + t) a| / θ + 1 / m) / x))
    (by grw [← mix]; simp) (Weight.mono _ fun y => ?_)
  have key := lead_sup_le (c := fun j => σ j • a (f j.2 y)) (fun j => by simpa [Bop.On, Bop.val_perm] using On.image (o (f j.2 y)) (σ j)) d (θ + t) univ
  generalize (univ.sup fun j => (σ j • a (f j.2 y)).lattice) = M at *
  refine le_trans ?_ ((mul_rk_lead_le M (s := θ + t) (by linarith)).trans (len_mono_left (inf_le_inf_left _ (ball_le_ball (by linarith))) _))
  rw [add_sub_add_right_eq_sub]
  refine mul_le_mul_of_nonneg_left (sub_le_comm.1 ((le_div_iff₀ px).2 ?_)) le
  have sum : m * ((∑ j, lenIn t (θ + t) (a (f j y))) / (l + 1) / θ) ≤ ∑ j, (σ j • a (f j.2 y)).count (θ + t) := by
    grw [div_le_self (a := ∑ j, lenIn t (θ + t) (a (f j y))) (b := l + 1) (sum_nonneg fun _ _ => len_nonneg ..) (by simp)]
    refine le_of_eq_of_le (b := ∑ j, lenIn t (θ + t) (σ j • a (f j.2 y)) / θ) (by simp [Fintype.sum_prod_type, sum_div]) (sum_le_sum fun j _ => (div_le_iff₀' p).2 ?_)
    exact (le_mul_rk_lead _ (by linarith)).trans_eq (by rw [add_sub_cancel_right]; rfl)
  generalize (∑ j, lenIn t (θ + t) (a (f j y))) / (l + 1) = z at *
  have : x ≤ |z - Y.gauss.length t (θ + t) a| / θ + z / θ := by rw [← add_div, le_div_iff₀ p]; linarith [neg_abs_le (z - Y.gauss.length t (θ + t) a)]
  have b := sub_nonneg.2 (rk_le_one (lead (θ + t) M))
  grw [this, mul_add]
  exact add_le_add (mul_le_of_le_one_left (by positivity) (by simp)) ((le_div_iff₀ (by positivity)).2 (by nlinarith))

theorem len_ideal_le {k : Fin 2} {W} {D : Fin n → _} {c u : Fin n → J → _} (pW : 0 ≤ W) (wide : n * W ≤ deg F k) (p : 0 ≤ Θ)
    (h : ∀ i j, Y.gauss.Integral (D i - .single (.coord k i) W) (u i j) ∧ Y.gauss.Vanishes (D i) Θ (c i j - u i j) ∧ Off Y.sites (u i j) ∧ Off Y.sites (c i j))
    (long : ∀ i, letI t := Y.gauss.height (D i - .single (.coord k i) W); x ≤ Y.gauss.mean fun y => len (univ.sup (u i · y |>.lattice) ⊓ ball (-t)) (ball (Θ - t))) :
    len (Y.gauss.lattice F) ((univ.sup fun j : Fin n × J => (Y.act (F - D j.1) F (c j.1 j.2)).act (Y.gauss.lattice _)) ⊔ twist Θ (Y.gauss.lattice F)) ≤
      ∑ i, (Θ * rk (Y.frame (F - .single (.coord k i) W)) - rk (Y.frame (F - D i)) * x) := by
  have flat (i) : Y.gauss.height (.single (.coord k i) W) = 0 := by rw [Cover.Flags.height_single, Cover.Flags.ht, Y.gauss_height, mul_zero]
  nth_rw 1 [Y.graded.lattice_eq (k := k) (e := fun _ => W) (fun _ => rfl) (fun _ => pW) (by simpa using wide)]
  refine (len_finsetSup_le _ _ _ fun _ _ => inf_le_left.trans_within ⟨_, le_sup_right⟩).trans (sum_le_sum fun i _ => ?_)
  have eff : (0 : Filling.Divisor n) ≤ .single (.coord k i) W := Finsupp.single_nonneg.2 pW
  have e : F - .single (.coord k i) W - (F - D i) = D i - .single (.coord k i) W := by abel
  have int (j) := e.symm ▸ (h i j).1
  have a := le_len_row (θ := Θ) fun j => ⟨int j, (h i j).2.2.1⟩
  have b := len_eq_of_le_left (Finset.sup_le (s := univ) fun j _ => Y.gauss.act_le_lattice (int j) (h i j).2.2.1) (twist Θ (Y.gauss.lattice _))
  have one := Y.gauss.act_le_lattice (D := F - .single (.coord k i) W) (E := F) (a := 1) (by simpa using (flat i ▸ Y.gauss.vanishes_one eff).integral) .one
  rw [len_twist_self _ p (Y.gauss.bounded _), Y.gauss.span_lattice] at b
  rw [e] at a
  rw [Y.gauss.lattice_inf_part eff (sub_add_cancel ..), flat, neg_zero, twist_zero, len_act_eq _ _ _ (one.trans_within ⟨_, le_sup_right⟩)]
  refine (len_mono_right _ (Z := (univ.sup fun j => (Y.act (F - D i) _ (u i j)).act (Y.gauss.lattice _)) ⊔ twist Θ (Y.gauss.lattice _))
    (sup_le (Finset.sup_le fun j _ => act_le_iff.1 ?_) (act_le_iff.1 (le_sup_of_le_right (by grw [act_twist, one]))))).trans
    (by linarith [mul_le_mul_of_nonneg_left (long i) (rk_nonneg (Y.frame (F - D i)))])
  obtain ⟨-, v, o, o'⟩ := h i j
  have acts := (Frames.Acts.one (sub_le_self F eff)).mul ⟨(int j).mem, o⟩
  have err : Y.Acts (F - D i) F (c i j - u i j) := .of_mem v.mem (o'.sub o)
  rw [← act_comp, ← (Frames.Acts.one (sub_le_self F eff)).act_mul ⟨(int j).mem, o⟩, show 1 * u i j = c i j + -(c i j - u i j) by simp,
    Frames.Acts.act_add (by simpa using acts.add err) err.neg]
  exact (act_add_le ..).trans (sup_le_sup (le_sup_of_le (mem_univ (i, j)) le_rfl) (Y.gauss.act_le (by simpa only [sub_sub_cancel] using v.neg) err.neg.off))
end

variable (n) in
set_option maxHeartbeats 600000 in
theorem exists_ideal {size : Fin 2 → ℝ} (pos : ∀ k, 0 < size k) (k : Fin 2) {W x ε : ℝ} (pW : 0 < W) (px : 0 < x) (pε : 0 < ε) :
    ∃ δ > 0, ∃ γ > 0, ∃ Θ > 0, ∃ (m : ℕ) (H : Set SL(n, ℚ_[ℓ])), IsCompact H ∧ ∀ {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] {T : Y.Toric Γ}
      {w a l} {g : Fin (l + 1) → Γ} {S : Set Site} {σ : Fin m × Fin (l + 1) → Equiv.Perm Site} {ρ : ℝ}, 0 < ρ → T.size = ρ • size → T.Ergodic → Y.Mixes γ (fun j => T.move (g j, 1)) →
      w k = W → w (k + 1) ∈ Set.Ioc 0 δ → Y.gauss.Integral (std n w) a → x ≤ share Y.gauss ρ a → S.Countable → (∃ R ⊆ S, (S \ R).Infinite ∧ ∀ y, (a y).On R) →
      (Pairwise fun i j => Disjoint (σ i '' S) (σ j '' S)) → (∀ j, Disjoint Y.sites (σ j '' S)) → ∀ i, ∃ (u : _) (h : Fin n → _) (z : Fin n × _ → _), (∀ j, h j ∈ H) ∧
        letI F := ε • std n 1 + .single (.coord k i) (n * W); letI c (j : Fin n × _) := σ j.2 • a ∘ T.move (g j.2.2, h j.1)
        (∀ j, z j ∈ Y.forms (F - (std n w).mapDomain (h j.1 • ·)) ∧ Y.gauss.Integral F (c j * z j)) ∧
          Y.gauss.Integral (ε • std n 1) u ∧ (1 - ε) * (ρ * Θ) ≤ Y.gauss.depth (ε • std n 1) (ρ * Θ) u ∧ u =ᶠ[Y.large] ∑ j, c j * z j := by
  have pv := ((Filling.Divisor.ample_std (n := n)).smul pε).volume_pos
  let B := std n (ε • 1 + Pi.single k (n * W - W))
  have c₁ := Filling.Divisor.continuous_volume (std n (Pi.single k n)) B; have c₂ := Filling.Divisor.continuous_volume (-std n 1) B
  obtain ⟨η, pη, one, big, small⟩ := ((eventually_le_nhds one_pos).and ((ContinuousAt.eventually_lt (x₀ := 0) (f := fun η : ℝ => n * η) (by fun_prop)
    (continuousAt_const (y := W)) (by simpa)).and (((c₁.sub (((continuous_sub_left 1).pow 2).mul c₂)).const_mul (n : ℝ)).continuousAt.eventually_lt
      (continuousAt_const (y := ε * (ε • std n 1).volume)) (by simpa using mul_pos pε pv)))).exists_gt
  obtain ⟨δ, pδ, Θ, pΘ, H, compact, corner⟩ := exists_corner n pos k px ⟨pη, one⟩ big.le
  have pr : 0 < x / 8 / 2 ^ (2 * (n - 1)) := by positivity
  generalize x / 8 / 2 ^ (2 * (n - 1)) = r at *
  obtain ⟨m, many⟩ := exists_nat_one_div_lt (half_pos (mul_pos pη pr))
  refine ⟨min δ η, lt_min pδ pη, _, half_pos (mul_pos pη pr), Θ, pΘ, m + 1, H, compact, ?_⟩
  rintro K _ _ Y Γ _ T w a l g S σ ρ pρ size erg mix rfl ⟨pw', thin⟩ int large count ⟨R, sub, spare, on⟩ apart off i
  rw [le_min_iff] at thin
  replace corner {w a} := corner (w := w) (a := a) pρ size erg
  replace pΘ := mul_pos pρ pΘ
  generalize ρ * Θ = Θ at corner pΘ ⊢
  have key (i) : ∃ h ∈ H, ∃ t u, Bop.On ∅ t ∧ (∀ y, Bop.On S (u y)) ∧ letI D := (std n w).mapDomain (h • ·); letI E := D - .single (.coord k i) (w k - n * η)
      Y.gauss.Integral E u ∧ Y.gauss.Vanishes D Θ ((fun _ => t) * a ∘ T.move (1, h) - u) ∧ r * (η * Θ) ≤ Y.gauss.depth E (η * Θ) u := by
    obtain ⟨p, o⟩ := Y.exists_off Y.countable int.mem
    obtain ⟨h, mem, t, u, ot, x, y, z⟩ := corner rfl ⟨pw', thin.1⟩ (int.perm p) o (by simpa [share] using large) i
    obtain ⟨U, c, oU⟩ := Y.exists_on (x.perm p⁻¹).mem
    obtain ⟨q, fix, into⟩ := exists_perm_into (count.mono sub) c sub spare
    refine ⟨h, mem, t, q • p⁻¹ • u, ot, fun y => Bop.On.mono (by simpa [Bop.On, Bop.val_perm] using On.image (oU y) q) into, (x.perm _).perm _, ?_, by simpa using z⟩
    convert (y.perm p⁻¹).perm q using 1; ext1
    simp [smul_sub, smul_mul', (on _).fixed fix, fun g : Equiv.Perm Site => ot.fixed (g := g) (by simp)]
  choose h mem t u ot oU main error long using key
  let D (i) := (std n w).mapDomain (h i • ·)
  let F : Filling.Divisor n := ε • std n 1 + .single (.coord k i) (n * w k)
  have side (i : Fin n) : (Wall.coord k i).side = k := rfl
  have fresh {u : Y.Pt → Bop K} (o : ∀ y, (u y).On S) (j) : Off Y.sites (σ j • u) := fun y =>
    Bop.On.mono (by simpa [Bop.On, Bop.val_perm] using On.image (o y) (σ j)) (off j).subset_compl_left
  have near (i j) : Y.gauss.Vanishes (D i) Θ ((fun _ => t i) * σ j • a ∘ T.move (g j.2, h i) - σ j • u i ∘ T.move (g j.2, 1)) := by
    convert ((Y.gauss.vanishes_iff_length (t := Θ) ((T.keeps (g j.2)).2 (error i).mem)).2 fun s =>
      ((T.keeps _).3 _ _ (error i).mem).trans ((Y.gauss.vanishes_iff_length (error i).mem).1 (error i) s)).perm (σ j) using 1
    ext1; simp [smul_sub, smul_mul', ← T.move_mul, (ot i).fixed (g := σ j) (by simp)]
  have copy (i j) := (integral_move T (g j.2) (main i)).perm (σ j)
  have whole (i j) : Y.gauss.Integral (D i) ((fun _ => t i) * σ j • a ∘ T.move (g j.2, h i)) := by
    simpa using (((near i j).mono pΘ.le).add ((copy i j).vanishes.change (Y.forms_mono (sub_le_self _ (Finsupp.single_nonneg.2 (sub_pos.2 big).le)) (copy i j).mem)
      (by simp [D, Cover.Flags.height_single _ _ (w k - n * η), Cover.Flags.ht, Y.gauss_height, -Finsupp.single_sub]))).integral
  have oc (i j) := Off.mul (fun _ : Y.Pt => (ot i).mono (Set.empty_subset Y.sitesᶜ)) (fresh (u := a ∘ T.move (g j.2, h i)) (fun _ => (on _).mono sub) j)
  obtain ⟨v, z, unit, form, sum, short⟩ := exists_narrow (E := ε • std n 1) (F := F) (D := fun j : Fin n × _ => F - D j.1) (fun j => .of_mem (whole j.1 j.2).mem (oc j.1 j.2))
    (le_add_of_nonneg_right (Finsupp.single_nonneg.2 (by positivity))) (by rw [add_sub_cancel_left, Cover.Flags.height_single, Cover.Flags.ht, Y.gauss_height, mul_zero]) pΘ.le
  have eq (j : Fin n × _) : σ j.2 • a ∘ T.move (g j.2.2, h j.1) * ((fun _ => t j.1) * z j) = (fun _ => t j.1) * σ j.2 • a ∘ T.move (g j.2.2, h j.1) * z j := by
    rw [← mul_assoc, (Off.commute (S := ∅) (b := fun _ => t j.1) (fun _ => by rw [Set.compl_empty]; exact on_univ _) fun _ => ot _).eq]
  refine ⟨v, h, fun j => (fun _ => t j.1) * z j, mem, fun j => ⟨Y.mul_mem' (Y.const_mem _) (form j).mem (zero_add _), (eq j).symm ▸ (whole j.1 j.2).mul (form j) (add_sub_cancel ..)⟩, unit, ?_,
    by simpa only [eq] using sum⟩
  have bound := len_ideal_le (F := F) (x := (1 - η) ^ 2 * Θ) (sub_pos.2 big).le (by simp [F, side, -Finsupp.single_mul]; nlinarith [show 0 ≤ n * (n * η) by positivity]) pΘ.le
    (fun i j => ⟨copy i j, near i j, fresh (u := u i ∘ _) (fun _ => oU i _) j, oc i j⟩) fun i =>
      le_trans (by rw [show (1 - η) ^ 2 * Θ = (Θ - η * Θ) * (1 - η) by ring]; gcongr; exacts [by nlinarith, (div_le_iff₀ pr).2 (by push_cast; linarith)])
        (mean_sup mix (main i).mem (oU i) apart (mul_pos pη pΘ) (mul_le_of_le_one_left pΘ.le one) pr m.succ_pos (long i))
  have pu := Y.unit_pos
  replace short := (short.trans bound).trans (sum_le_sum (g := fun _ => Θ * Y.unit * ((η • std n (Pi.single k n) + B).volume - (1 - η) ^ 2 * (η • -std n 1 + B).volume)) fun j _ => by
    have other (l) : l = k ∨ l = k + 1 := by omega
    have ne : k + 1 ≠ k := by omega
    have a : (F - .single (.coord k j) (w k - n * η)).volume ≤ (η • std n (Pi.single k n) + B).volume :=
      Filling.Divisor.volume_le fun l => by rcases other l with rfl | rfl <;> simp [F, B, side, -Finsupp.single_mul, ne]; linarith
    have b : (η • -std n 1 + B).volume ≤ (F - D j).volume := Filling.Divisor.volume_le fun l => by
      rcases other l with rfl | rfl <;> simp [F, B, side, -Finsupp.single_mul, D, ne] <;> linarith [thin.2]
    simp only [Y.rk_frame]; linear_combination Θ * Y.unit * (a + (1 - η) ^ 2 * b))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Y.rk_frame, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at short small
  exact le_of_mul_le_mul_left (by linear_combination short + Θ * Y.unit * small.le) (mul_pos pu pv)

end SteinbergForms.Canonical.Map
