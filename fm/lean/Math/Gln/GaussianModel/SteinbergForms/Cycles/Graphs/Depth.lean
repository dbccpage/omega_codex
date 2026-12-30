import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.EdgeToLeaves

namespace SteinbergForms.Scalar.Equations
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology Function Finset
open SteinbergRankThree (AdicField Bop)
open Graphs (edges back)

noncomputable section

variable {K : Lin} [Tensor K] [ValuedField K]

section

variable {M : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M]

theorem layer_le {T T' J N Y : ComplexSubmodule K M} (f : Endo K M) (a : N ≤ Y) (b : N ≤ J) (maps : ∀ x ∈ T, f x ∈ T') (inj : ∀ x ∈ T, f x ∈ N → x ∈ N) (keeps : ∀ x ∈ J, f x ∈ J)
    (h : T ⊓ J ≤ (fullHull Y).comap f) (l : quot T J ≤ quot T' J) : quot (T' ⊓ J) Y + quot T N ≤ quot T' N := by
  rw [← quot_add T b, ← quot_add T' b, ← quot_add (T' ⊓ J) (a.trans (le_hull Y)), quot_hull, add_left_comm]
  exact add_le_add l (add_le_add le_rfl (quot_le_of_injective f (fun x m => ⟨⟨maps x m.1, keeps x m.2⟩, h m⟩) fun x m => inj x m.1))

theorem cdim_le_two_pow_mul {l} {y : Fin l → Endo K M} {A A' B : Finset (Fin l) → ComplexSubmodule K M} (a : IsCube y A) (a' : IsCube y A') (b : IsCube y B) (le : A' ≤ A) {k e}
    (z : cubeCohomologyDim y A' B k = 0) (h : ∀ s, quot (A s) (A' s ⊔ B s) ≤ e) : cubeCohomologyDim y A B k ≤ 2 ^ l * e := by
  have c : IsCube y (A' ⊔ B) := ⟨a.1, (a'.stable.sup b.stable).mem 0⟩
  have := cubeCohomDim_congr (A' := A ⊓ (A' ⊔ B)) (B := B) (f := fun _ => .id) a' b (fun s => ⟨fun m => ⟨le s m, Submodule.mem_sup_left m⟩, fun _ => .rfl, fun x m => by
    obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m.2; exact ⟨u, p, by simpa⟩⟩) (by simp) k
  grw [(cubeCohomDim_exact_inequalities a b c le_sup_right k).1, ← this, z, add_zero, cubeCohomDim_le_sum_quot, sum_le_sum_of_subset (subset_univ _)]
  exact (sum_le_sum fun s _ => h s).trans (by simp)

end

variable [SteinbergForms.Datum] {σ : Scale} [AdicField σ K] {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι] {S : Variety K 𝔾 Lam.Point}
  (R : Minors.Roots K V) (g : V → 𝔾) {F : Forest 𝔾 V E} {s a b : E} {w : V → Width} {τ : Width} {φ : Profile 𝔾} (h : IsLam S)
include h

set_option maxHeartbeats 400000 in
theorem Hangs.layer_le (H : Hangs F s a b) (small : ∀ k, S.Small (F.cell k)) (p : τ.Pos) (sub : tsupport φ ⊆ S.nhd) (one : ∀ u, φ u ≤ 1) {x δ c : ℝ} {k : ℕ} (x₀ : 0 ≤ x)
    (o : 0 < δ) (thin : δ ≤ 1 / 144) (narrow : 8 * (21 * x + 2) * δ ≤ (k + 2 : ℝ)⁻¹) (steady : Steady τ φ (δ / 2) (F.cell a).star (F.cell b).star) (sp : Spare S F w τ (x + 1))
    (size : ∀ w' ∈ (mod S R g (F.sub (· ≠ s))).dom, (∀ z, w' z ≤ w z + S.bound • τ) → (mod S R g (F.sub (· ≠ s))).size w' ≤ (k + 1) * c) :
    quot (coxTopSubspace R w ⊓ forestRelations R g (F.put s (simplexLevelCell τ φ x (1 / 4 + δ))))
      (coxTopSubspace R w ⊓ edge R g (F.tip a) (F.tip b) (simplexLevelCell τ φ (x + δ) (1 / 4 - 8 * δ)) ⊔ forestRelations R g (F.sub (· ≠ s))) ≤ .ofReal c := by
  obtain ⟨y, y₀, inv, narrow⟩ : ∃ y > (0 : ℝ), (k + 2) * y = 1 ∧ 8 * (21 * x + 2) * δ ≤ y := ⟨_, by positivity, mul_inv_cancel₀ (by positivity), narrow⟩
  have b₀ := one_pos.trans_le S.one_le_bound
  have ky : 0 ≤ k * y := by positivity
  obtain ⟨I, q, -, eqs⟩ := exists_areEquations R g h (H.parts small) (F.injective.ne H.ne) p sub one (e := id) (by simp) (N := 64) (d := 1 / 8) (by simp) y₀ (by norm_num) le_rfl le_rfl 1
  have u₀ : ((S.bound * y / 2) • τ).Pos := p.smul (by positivity)
  have free := (free_single (R := R) (e := id) (F.tip a) u₀).add (free_single (F.tip b) u₀)
  have le (z j) : (Pi.single (F.tip a) ((S.bound * y / 2) • τ) + Pi.single (F.tip b) ((S.bound * y / 2) • τ) : V → Width) z j ≤ y * (S.bound * τ j) := by
    have := u₀ j; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> dsimp at this ⊢ <;> linarith
  simp only [id] at free
  generalize (Pi.single (F.tip a) _ + Pi.single (F.tip b) _ : V → Width) = v at eqs free le
  obtain ⟨w, rfl⟩ : ∃ u, w = u + v := ⟨w - v, by simp⟩
  replace sp : Spare S F w τ (x + 1 - y) := fun z j => by have := sp z j; dsimp at this; linarith [le z j]
  have sp' : Spare S (F.sub (· ≠ s)) w τ (x + 1 - y) := sp.mono (fun z j => add_le_add_left (F.load_sub _ z j) _) le_rfl
  have dom := sp'.dom R g p (by linarith)
  have cell (x d) : S.Small (simplexLevelCell τ φ x d) := small_of_subset (supp_slab_subset_tsupport.trans sub)
  have good := h.good (R := R) (g := g) (F := F.sub (· ≠ s)) (small ·)
  have good' := h.good (R := R) (g := g) (small_cell_put (s := s) small (cell x (1 / 4 + δ)))
  have mono := free.size_le good' ((sp.mono (y := 1 - y) (fun z j => by
    linarith [vertexWeight_update_le F s (simplexLevelCell τ φ x (1 / 4 + δ)) z j, show _ ≤ x * τ j from peak_slab_le_smul (d := 1 / 4 + δ) p x₀ one j]) le_rfl).dom R g p (by linarith)) 1
  rw [one_nsmul] at mono
  have key := Equations.layer_le (T' := coxTopSubspace R (w + v)) (R.pi.times (q 0).1) le_sup_right (edgeRelations_sub_le_put R g _) (fun _ m => cox_acts_scalarSections (a := q 0) (eqs.width 0) m)
    (fun _ => eqs.inj 0 (by linarith) sp') (fun _ => Graphs.times_mem_jointKer (q 0).2 (Graphs.isForest_edges _))
    (H.le_comap R g h small (steady.carries_back p one o thin x₀ narrow) (cell _ _) (cell _ _) (eqs.width 0) (fun _ m => eqs.le y₀.le le_rfl y₀ (eqs.first 0 m)) p sp
      ((peak_slab_le_smul p x₀ one).trans (smul_le_smul_of_nonneg_right (by linarith) p.le)) (peak_slab_le_smul p (by positivity) one) (by linarith))
    ((good'.1.ofReal_size _).ge.trans ((ENNReal.ofReal_le_ofReal mono).trans (good'.1.ofReal_size _).le))
  obtain ⟨f, reg⟩ := free.reg good
  have convex := (reg.mul_size_le free good (w := w + v) (by rwa [add_sub_cancel_right]) k).trans <|
    size _ (good.add_mem (good.add_mem dom free.nonneg) (nsmul_nonneg free.nonneg k)) fun z j => by
      change w z j + v z j + k • v z j ≤ w z j + v z j + S.bound * τ j
      refine add_le_add le_rfl ?_
      grw [nsmul_eq_mul, le z j, ← mul_assoc]; exact mul_le_of_le_one_left (mul_pos b₀ (p j)).le (by linarith)
  refine ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := (mod S R g (F.sub (· ≠ s))).size w)) ((add_le_add le_rfl (good.1.ofReal_size _).le).trans (key.trans
    ((good.1.ofReal_size _).ge.trans ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le))))
  linarith [reg.size_cut good.1 dom, le_of_mul_le_mul_left convex (by positivity)]

set_option maxHeartbeats 600000 in
theorem exists_equations {O : Set 𝔾} (o : O ∈ 𝓝 1) : ∃ X : Shape 𝔾, X.hi.supp ⊆ O ∧ ∀ l n : ℕ, ∀ ε > 0, ∀ᶠ m in atTop,
    ∀ᶠ W in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ (V E ι : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι]
      (R : Minors.Roots K V) g (F : Forest 𝔾 V E) (s a b) (thin : Finset E) (e : ι → V) (τ u u' : Width) (r : ℕ), Fintype.card V ≤ n → τ.Pos → r ∈ Icc 1 n →
      (∀ k, S.Small (F.cell k) ∧ F.tip k ≠ F.src s) → s ∉ thin → a ∈ thin → b ∈ thin → F.src a = F.src s → F.src b = F.tip s →
      (∀ k ∈ thin, (∀ k', F.src k' ≠ F.tip k) ∧ (F.cell k).supp ⊆ W ∧ (F.cell k).peak ≤ η • τ) → {F.tip a, F.tip b} ⊆ Set.range e →
      {u, u'} ⊆ Set.Icc ((S.bound * r / 2) • τ) ((n : ℝ) • τ) → ∃ q : Fin l → functions σ V, letI v : V → Width := Pi.single (F.tip a) u + Pi.single (F.tip b) u'
      letI J (j : ℕ) := forestRelations R g (F.put s (τ • (j : ℝ) • X.γ m))
      (∀ c, q c ∈ within σ e ∧ HasWidth v (q c).1 ∧ ∀ w, ∀ x ∈ coxTopSubspace R w, letI y := R.pi.times (q c).1 x
        ((∀ z, (w z).Pos) → y = 0 → x = 0) ∧ (∀ j, x ∈ J j → y ∈ J (j + r)) ∧ y ∈ edge R g (F.tip a) (F.tip b) (τ • (r : ℝ) • X.α m)) ∧
      ∀ j ≤ n, ∀ w : V → Width, (∀ z, w z ∈ Set.Icc (S.bound • (F.load z + (j + l * r + 1 : ℝ) • τ)) ((n : ℝ) • τ)) → ∀ k < (l : ℤ),
        cubeCohomologyDim (fun c => R.pi.times (q c).1) (fun t => coxTopSubspace R (w + #t • v) ⊓ J (j + #t * r)) (fun _ => forestRelations R g (F.sub (· ≠ s))) k ≤
          .ofReal (ε * ((∏ z, Lam.cellUnit (R.label z).toCuts * 𝔾.vol τ) * ∏ k ∈ thin, (F.cell k).area / 𝔾.vol τ)) := by
  obtain ⟨φ, sub, one, top⟩ := exists_bump (inter_mem o S.nhd_mem)
  obtain ⟨inside, sub⟩ := Set.subset_inter_iff.1 sub
  refine ⟨shape one top, supp_level.trans inside, fun l n ε ε₀ => ?_⟩
  obtain ⟨k, big⟩ := exists_nat_ge ((((2 * n + 1) * (n + l * (2 * n) + S.bound)) ^ (2 * m)) ^ n / (ε / 2 ^ l))
  have lim := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 8)
  filter_upwards [lim.eventually_le_const (u := 1 / 144) (by simp), (lim.const_mul (8 * (21 * (n + l * n) + 2) : ℝ)).eventually_le_const (u := (k + 2 : ℝ)⁻¹)
    (by rw [mul_zero]; positivity)] with N tiny narrow
  simp only [comp, shape] at tiny narrow ⊢
  have N₀ : 0 < N + 8 := by simp
  generalize N + 8 = N at *
  have δ₀ : 0 < (N : ℝ)⁻¹ := by positivity
  filter_upwards [eventually_steady φ (half_pos δ₀), eventually_smallSets_subset.2 S.nhd_mem] with W steady near
  filter_upwards [Ioc_mem_nhdsGT (show 0 < (N : ℝ)⁻¹ / 2 / 4 by positivity)] with η lt V E ι _ _ _ _ _ R g F s a b thin e τ u u' r card p mem cells out ma mb sa sb leaf range wide
  have H : Hangs F s a b := ⟨(cells · |>.2), ne_of_mem_of_not_mem ma out, ne_of_mem_of_not_mem mb out, sa, sb, (leaf a ma).1, (leaf b mb).1⟩
  have small (k) := (cells k).1
  have peak (k m) := (leaf k m).2.2.trans (smul_le_smul_of_nonneg_right lt.2 p.le)
  obtain ⟨forth, back⟩ := steady p (leaf a ma).2.1 (leaf b mb).2.1 (peak a ma) (peak b mb)
  rw [Set.pair_subset_iff] at wide; rw [mem_Icc] at mem
  have r₁ : (1 : ℝ) ≤ r := mod_cast mem.1
  obtain ⟨I, q, within, eqs⟩ := exists_areEquations R g h (H.parts small) (F.injective.ne H.ne) p sub one range (d := 1 / 4) N₀ (one_pos.trans_le r₁) (by linarith) wide.1.1 wide.2.1 l
  have le (z j) : (Pi.single (F.tip a) u + Pi.single (F.tip b) u' : V → Width) z j ≤ 2 * n * τ j := by
    have x := wide.1.2 j; have y := wide.2.2 j; have := mul_nonneg n.cast_nonneg (p j).le
    simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> dsimp at x y ⊢ <;> linarith
  have v₀ : (0 : V → Width) ≤ Pi.single (F.tip a) u + Pi.single (F.tip b) u' := have o := smul_nonneg (show 0 ≤ S.bound * r / 2 by nlinarith [S.one_le_bound]) p.le
    add_nonneg (Pi.single_nonneg.2 (o.trans wide.1.1)) (Pi.single_nonneg.2 (o.trans wide.2.1))
  generalize (Pi.single (F.tip a) u + Pi.single (F.tip b) u' : V → Width) = v at eqs le v₀ ⊢
  have zero (c w x) (m : x ∈ coxTopSubspace R w) := eqs.le r.cast_nonneg le_rfl (one_pos.trans_le r₁) (eqs.first c m)
  have next (c) {w x} (m : x ∈ coxTopSubspace R w) (j : ℕ) := H.times_mem R g h small (forth.carries p δ₀ j.cast_nonneg (.inl r₁)) (small_of_subset (supp_slab_subset_tsupport.trans sub)) (zero c) m
  simp only [← Nat.cast_add] at next
  refine ⟨q, fun c => ⟨within c, eqs.width c, fun w x m => ⟨eqs.eq_zero c m, next c m, zero c w x m⟩⟩, fun j few w room i lt => ?_⟩
  have sp : Spare S F w τ (j + l * r + 1) := (room · |>.1)
  have less (t : Finset (Fin l)) : #t ≤ l := by simpa using card_le_univ t
  have comm (c d) := (isTimes (q c)).commute_times (L := R.pi.toCuts) (q d).2
  have up {t : Finset (Fin l)} {c x} (n : c ∉ t) (m : x ∈ coxTopSubspace R (w + #t • v)) : R.pi.times (q c).1 x ∈ coxTopSubspace R (w + #(insert c t) • v) := by
    rw [card_insert_of_notMem n, succ_nsmul, ← add_assoc]; exact cox_acts_scalarSections (a := q c) (eqs.width c) m
  have U₀ : 0 ≤ (∏ z, Lam.cellUnit (R.label z).toCuts * 𝔾.vol τ) * ∏ k ∈ thin, (F.cell k).area / 𝔾.vol τ :=
    mul_nonneg (prod_nonneg fun _ _ => (mul_pos (cellUnit_pos _) (𝔾.vol_pos p)).le) (prod_nonneg fun _ _ => div_nonneg (Cell.area_nonneg _) (𝔾.vol_pos p).le)
  have size (w dom) (le) := size_le_unit (F := F.sub (· ≠ s)) (w := w) (thin := thin.subtype _) (B := n + l * (2 * n) + S.bound) R g h (small ·)
    (fun k m => have h := leaf k (mem_subtype.1 m); ⟨(h.1 ·), h.2.1.trans near⟩) dom p (le_add_of_nonneg_of_le (by positivity) S.one_le_bound) le card
  simp only [prod_subtype_of_mem (p := (· ≠ s)) (fun k => (F.cell k).area / 𝔾.vol τ) fun _ m => ne_of_mem_of_not_mem m out] at size
  generalize (∏ z, Lam.cellUnit (R.label z).toCuts * 𝔾.vol τ) * ∏ k ∈ thin, (F.cell k).area / 𝔾.vol τ = U at size U₀ ⊢
  refine (cdim_le_two_pow_mul (e := .ofReal (ε / 2 ^ l * U)) (A := fun t => coxTopSubspace R (w + #t • v) ⊓ forestRelations R g (F.put s (simplexLevelCell τ φ (j + #t * r : ℕ) (1 / 4 + (N : ℝ)⁻¹))))
    (A' := fun t => coxTopSubspace R (w + #t • v) ⊓ I (j + (N : ℝ)⁻¹ + #t * r)) (B := fun _ => forestRelations R g (F.sub (· ≠ s)))
    ⟨comm, fun n m => ⟨up n m.1, ?_⟩⟩ ⟨comm, fun n m => ⟨up n m.1, ?_⟩⟩
    ⟨comm, fun _ => Graphs.times_mem_jointKer (q _).2 (Graphs.isForest_edges _)⟩ (fun t => inf_le_inf_left _ ?_)
    (eqs.exact (t := j + (N : ℝ)⁻¹) (by positivity) (sp.mono (fun z i => ?_) le_rfl) i lt) fun t => ?_).trans_eq ?_
  · rw [card_insert_of_notMem n, add_one_mul, ← add_assoc]; exact next _ m.1 _ m.2
  · rw [card_insert_of_notMem n, Nat.cast_succ, add_one_mul, ← add_assoc]; exact eqs.next _ (by positivity) m.2
  · have := H.inf_le R g (forth.carries (x := (j + #t * r : ℕ)) p δ₀ le_rfl (by norm_cast; omega))
    rw [zero_add] at this
    refine le_trans (le_inf (fun x _ => Edge.mem_ker.2 fun δ y Z _ k => ?_) (eqs.le (by positivity) (by push_cast; linarith) (by positivity))) this
    obtain rfl | ⟨u, m⟩ := Z.eq_empty_or_nonempty; simp
    have k := (mem_simplexLevelCell p le_rfl (by positivity)).1 (Graphs.mem_back.1 (k u m))
    simpa using (Graphs.total_pos p k.1).trans k.2
  · exact add_le_add (F.load_sub _ z i) (mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ l * r by positivity]) (p i).le)
  · refine (quot_mono le_rfl (sup_le_sup_right (le_inf inf_le_left ?_) _)).trans (H.layer_le (k := k) R g h small p sub one (j + #t * r).cast_nonneg δ₀ tiny
      (le_trans (by push_cast; grw [less t, few, mem.2]) narrow) back (sp.mono (fun z i => by have := p i; push_cast; grw [less t]) (le_add_of_nonneg_right (nsmul_nonneg v₀ _)))
      fun w' dom hi => (size w' dom fun z i => (hi z i).trans ?_).trans ?_)
    · exact (eqs.ge _ (by positivity)).trans (congrArg I (by push_cast; ring)).le
    · have := p i; have x := (room z).2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at x ⊢; grw [x, le z i, nsmul_eq_mul, less t]; linarith
    · rw [← mul_assoc (k + 1 : ℝ)]; exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).1 (big.trans (le_add_of_nonneg_right zero_le_one))) U₀
  · rw [show (2 : ENNReal) ^ l = .ofReal (2 ^ l) by simp, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp

end

end SteinbergForms.Scalar.Equations
