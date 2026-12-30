import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.InjectivityOnForests
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.ForestRank

noncomputable section

namespace SteinbergForms.Twigs

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Frame Scalar

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P V E I : Type} [MulAction G P] [Fintype V] (F : Twigs G V E I) {T T₀ : V → Frame Ω G P} {t : Width}
  {η ε : ℝ} {n : ℕ}

theorem unit_nonneg (p : 0 ≤ t) : 0 ≤ F.unit T t := mul_nonneg (prod_nonneg fun _ _ => mul_nonneg (unit_pos _).le (G.vol_nonneg p))
  (prod_nonneg fun _ _ => div_nonneg (Cell.area_nonneg _) (G.vol_nonneg p))

theorem unit_eq [DecidableEq V] (p : t.Pos) : F.unit T t = (∏ v, (T v).unit) * (∏ e ∈ F.thin, (F.cell e).area) * G.vol t ^ #(F.thin.image F.tip)ᶜ := by
  have := G.vol_pos p
  rw [unit, prod_mul_distrib, prod_div_distrib, ← prod_compl_mul_prod (F.thin.image F.tip) fun _ => G.vol t, prod_image F.injective.injOn]
  simp only [prod_const]; field_simp

theorem unit_smul_le (p : t.Pos) {c : ℝ} (l : 1 ≤ c) (k : Fintype.card V ≤ n) : F.unit T (c • t) ≤ (c ^ (2 * G.m)) ^ n * F.unit T t := by
  classical
  rw [F.unit_eq (p.smul (by positivity)), G.vol_smul, mul_pow, mul_left_comm, ← F.unit_eq p]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ l) ((card_le_univ _).trans k)) (F.unit_nonneg p.le)

variable [Fintype E]

include F in
theorem card_le (a : Finset E) : #a ≤ Fintype.card V := a.card_le_univ.trans (Fintype.card_le_of_injective _ F.injective)

variable [Complete Ω] {S : Variety Ω G P}

theorem excess_le_unit (h : F.Wide S.toFrames T) (s : ∀ e ∈ F.thin, (F.cell e).supp ⊆ S.nhd) (p : t.Pos) (k : Fintype.card V ≤ n) {c : ℝ} (c₁ : 1 ≤ c)
    (l : ∀ v, (T v).width ≤ c • t) : exc (joint T) (F.forestDiagonalSum T univ) ≤ (((2 * n + 1) * c) ^ (2 * G.m)) ^ n * F.unit T t := by
  classical
  have := G.vol_pos p; have z := smul_nonneg (zero_le_one.trans c₁) p.le
  have : 0 ≤ (∏ v, (T v).unit) * ∏ e ∈ F.thin, (F.cell e).area := mul_nonneg (prod_nonneg fun _ _ => (unit_pos _).le) (prod_nonneg fun _ _ => Cell.area_nonneg _)
  refine (excess_mono₃ le_rfl (sup_mono (subset_univ F.thin))).trans ((h.excess_forestDiagonalSum fun e m => ⟨s e m, by simpa using fun x k => (F.leaf k e).symm⟩).2.trans ?_)
  beta_reduce
  grw [prod_le_prod₀ (s := (F.thin.image F.tip)ᶜ) (f := fun v => G.vol (F.total (T · |>.width) F.thin S.bound v))
    (g := fun _ => G.vol (((2 * n + 1) * c) • t)) (fun v _ => G.vol_nonneg ?_)
    fun v _ => G.vol_mono ?_ ((add_le_add (l v) ((sum_le_card_nsmul _ _ _ fun e _ => add_le_add (l _) ((h.peak_le e).1.trans (l _))).trans
      (nsmul_le_nsmul_left (add_nonneg z z) ((F.card_le _).trans k)))).trans_eq (by module) : F.total (T · |>.width) F.thin S.bound v ≤ _)]
  · grw [prod_const, G.vol_smul, mul_pow (_ ^ _), pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by simp : (1 : ℝ) ≤ 2 * n + 1) c₁))
      ((card_le_univ _).trans k), F.unit_eq p, mul_left_comm]
  all_goals exact add_nonneg (width_pos _).le (sum_nonneg fun _ _ => add_nonneg (width_pos _).le (smul_nonneg S.bound_pos.le (Cell.peak_nonneg _)))

def Misses (T : V → Frame Ω G P) (Y Z : Ω.Sub Unit) (u : Finset E) (ε : ℝ) : Prop :=
  ∀ a, ∀ e ∈ u, e ∉ a → exc (Y ⊓ (Z ⊔ F.forestDiagonalSum T a ⊔ F.diag T e (F.cell e))) (Z ⊔ F.forestDiagonalSum T a) ≤ ε

variable {F} [DecidableEq E] {Y Z : Ω.Sub Unit} {u : Finset E}

omit [Fintype V] [Fintype E] in
theorem Misses.excess_le_card_mul (h : F.Misses T Y Z u ε) {a} (d : Disjoint u a) : exc (Y ⊓ (Z ⊔ F.forestDiagonalSum T (u ∪ a))) (Z ⊔ F.forestDiagonalSum T a) ≤ #u * ε := by
  induction u using Finset.induction with
  | empty => simp [excess_eq_zero₂.2 inf_le_right]
  | insert e u n ih =>
    rw [disjoint_insert_left] at d
    grw [quotRank_inf_triangle _ _ (Z ⊔ F.forestDiagonalSum T (u ∪ a)), ih (fun a e m => h a e (by simp [m])) d.2, insert_union, Forest.forestDiagonalSum, sup_insert,
      sup_comm (F.diag ..), ← sup_assoc,
      card_insert_of_notMem n, Nat.cast_succ, add_one_mul, add_comm]
    exact add_le_add_right (h _ e (by simp) (by simp [n, d.1])) _

variable (G) in
theorem eventually_excess_le₃ (n : ℕ) (e : 0 < ε) : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] {P V E I : Type} [MulAction G P] [Fintype V]
    [Fintype E] [DecidableEq E] {S : Variety Ω G P} {F : Twigs G V E I} {T η t u}, Fintype.card V ≤ n → F.Fits S.toFrames T η t → t.Pos → 0 ≤ η →
      S.bound * η ≤ κ → u ⊆ F.thin → (∀ e ∈ u, (T (F.tip e)).width ≤ κ • t) → exc (joint T) (F.forestDiagonalSum T F.thin) ≤
        exc (joint T) (F.forestDiagonalSum T (F.thin \ u)) * ∏ e ∈ u, (F.cell e).area / G.vol (T (F.tip e)).width + ε * F.unit T t := by
  have : ∀ᶠ κ : ℝ in 𝓝 0, ∀ r ∈ Iic n, ((n + 1 + n * (3 * κ)) ^ (2 * G.m)) ^ r - ((n + 1) ^ (2 * G.m)) ^ r < ε :=
    (eventually_all_finset _).2 fun r _ => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with κ small (κ₀ : 0 < κ) Ω _ _ P V E I _ _ _ _ S F T η t u c f p η₀ l sub narrow
  classical
  have k {a} (l : a ⊆ F.thin) := f.toWide.excess_forestDiagonalSum (a := a) fun e m => ⟨f.supp (l m), by simpa using fun x k => (F.leaf (l k) e).symm⟩
  have pos {e} := G.vol_pos (T e).width_pos
  grw [(k le_rfl).2, ← (k sdiff_subset).1]
  swap; exact prod_nonneg fun _ _ => div_nonneg (Cell.area_nonneg _) pos.le
  have eq : ((F.thin \ u).image F.tip)ᶜ = (F.thin.image F.tip)ᶜ ∪ u.image F.tip := by rw [image_sdiff _ _ F.injective, sdiff_eq_inter_compl, compl_inter, compl_compl]
  beta_reduce
  rw [eq, prod_union (disjoint_compl_left.mono_right (image_subset_image sub)), prod_image F.injective.injOn, ← mul_assoc, mul_assoc _ (∏ _ ∈ u, _),
    ← prod_mul_distrib, prod_congr (s₁ := u) (g := fun e => (F.cell e).area) rfl fun e m => by simp [Forest.total, F.leaf (sub m), mul_div_cancel₀ _ pos.ne'],
    mul_right_comm _ _ (∏ _ ∈ u, _), mul_assoc _ _ (∏ _ ∈ u, _), prod_sdiff sub, F.unit_eq p, mul_left_comm ε, ← mul_add]
  refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.1 ?_) (mul_nonneg (prod_nonneg fun _ _ => (unit_pos _).le) (prod_nonneg fun _ _ => Cell.area_nonneg _))
  refine (prod_sub_prod_le (A := fun _ => (n + 1) ^ (2 * G.m) * G.vol t) (B := fun _ => (n + 1 + n * (3 * κ)) ^ (2 * G.m) * G.vol t) fun v _ => ?_).trans ?_
  swap
  · simp only [prod_const, mul_pow, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (small _ (mem_Iic.2 ((card_le_univ _).trans c))).le (pow_nonneg (G.vol_nonneg p.le) _)
  have sum {g : E → Width} {b} (z : 0 ≤ b) {a} (h : ∀ e ∈ a, g e ≤ b) : ∑ e ∈ a, g e ≤ (n : ℝ) • b := by
    rw [Nat.cast_smul_eq_nsmul]; exact (sum_le_card_nsmul _ _ _ h).trans (nsmul_le_nsmul_left z ((F.card_le a).trans c))
  have pk (e) : 0 ≤ S.bound • (F.cell e).peak := smul_nonneg S.bound_pos.le (Cell.peak_nonneg _)
  set a := F.total (T · |>.width) (F.thin \ u) (-S.bound) v
  set b := F.total (T · |>.width) F.thin S.bound v
  have a₀ : 0 ≤ a := add_nonneg (width_pos _).le (sum_nonneg fun e _ => by simpa using (f.toWide.peak_le e).2)
  have a₁ : a ≤ (n + 1 : ℝ) • t := (add_le_add (f.width_le v) (sum p.le fun e _ => by simpa using le_add_of_le_of_nonneg (f.width_le _) (pk e))).trans_eq (by module)
  have d : b - a = ∑ e ∈ F.thin with F.src e = v, ((if e ∈ u then (T (F.tip e)).width else S.bound • (F.cell e).peak) + S.bound • (F.cell e).peak) := by
    simp only [a, b, Forest.total, add_sub_add_left_eq_sub]
    rw [sdiff_eq_filter, filter_comm, sum_filter (· ∉ u), ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by by_cases h : e ∈ u <;> simp [h]
  have ab : a ≤ b := sub_nonneg.1 (d ▸ sum_nonneg fun e _ => add_nonneg (by split; exacts [(width_pos _).le, pk e]) (pk e))
  refine ⟨G.vol_nonneg a₀, (G.vol_mono a₀ a₁).trans_eq (G.vol_smul ..), G.vol_mono a₀ ab, (G.vol_sub_le a₀ ab a₁ ?_).trans_eq (sub_mul ..)⟩
  rw [d, mul_smul]
  refine sum (smul_nonneg (by positivity) p.le) fun e m => ?_
  have : S.bound • (F.cell e).peak ≤ κ • t := by
    have := S.bound_pos; have := p.le
    grw [(f.peak_le (mem_filter.1 m).1).2, f.width_le, smul_smul, l]
  refine (add_le_add (b := κ • t) (by split; exacts [narrow e ‹_›, this]) this).trans fun j => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [mul_pos κ₀ (p j)]

theorem Misses.excess_sup_le₃ (h : F.Misses T Y ⊥ u ε) (l : Y ≤ joint T) (sub : u ⊆ F.thin) {c}
    (k : exc (joint T) (F.forestDiagonalSum T F.thin) ≤ exc Y (F.forestDiagonalSum T (F.thin \ u)) + c) : exc (joint T) (F.forestDiagonalSum T F.thin ⊔ Y) ≤ c + #u * ε := by
  have a := h.excess_le_card_mul (a := F.thin \ u) disjoint_sdiff
  rw [bot_sup_eq, bot_sup_eq, union_sdiff_of_subset sub, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (show F.forestDiagonalSum T _ ≤ F.forestDiagonalSum T _ from sup_mono sdiff_subset)] at a
  rw [excess_eq_rank_sub_rank_inf₂ Y] at k; rw [exc] at k ⊢
  rw [sup_comm _ Y, ← sup_assoc, sup_of_le_left l]; linarith [rk_sup_add_inf Y (F.forestDiagonalSum T F.thin)]

variable (F) [Fintype I] [LinearOrder I]

def mix {α : V → Sort*} (a b : ∀ v, α v) (s : Finset I) (v : V) : α v := if ∀ i ∈ F.colour v, i ∈ s then a v else b v

def corner (T : V → Frame Ω G P) (s : Finset I) : Ω.Sub Unit := ({v | ∀ i ∈ F.colour v, i ∈ s} : Finset V).inf fun v => (T v).space

set_option linter.unusedSectionVars false

theorem colour_src (e) : F.colour (F.src e) = none := Option.eq_none_iff_forall_ne_some.2 fun i h =>
  let ⟨_, m, k⟩ := F.colour_eq.1 h; F.leaf (F.subset i m) e k.symm

theorem colour_target_eq_some_iff {e i} : F.colour (F.tip e) = some i ↔ e ∈ F.edges i := by simp [colour_eq, F.injective.eq_iff]

theorem mem_present {e s} : e ∈ F.present s ↔ ∀ i, e ∈ F.edges i → i ∈ s := by simp [present]

theorem compl_present (s) : (F.present s)ᶜ = sᶜ.biUnion F.edges := by ext; simp [mem_present, and_comm]

variable {α : V → Sort*} {a b : ∀ v, α v} {s : Finset I}

@[simp] theorem mix_src (e) : F.mix a b s (F.src e) = a _ := by simp [mix, colour_src]

theorem mix_target_eq_ite (e) : F.mix a b s (F.tip e) = if e ∈ F.present s then a _ else b _ := by simp [mix, colour_target_eq_some_iff, mem_present]

theorem relations_mix_eq_rel (s) : F.forestDiagonalSum (F.mix T T₀ s) (F.present s) = F.rel T s := sup_congr rfl fun e (m : e ∈ F.present s) => by simp [Forest.diag, mix_target_eq_ite, m]

theorem joint_mix (T T₀ : V → Frame Ω G P) (s) : joint (F.mix T T₀ s) = F.corner T s ⊓ sᶜ.inf (F.space T₀) := by
  ext x
  simp only [joint, corner, mix, ← block_some, block, mem_finsetInf, Lin.Sub.mem_inf, mem_filter, mem_univ, true_and, forall_const]
  refine ⟨fun h => ⟨fun v k => by simpa only [ite_eq_left k] using h v, fun i m v e => by simpa [e, mem_compl.1 m] using h v⟩, fun h v => ?_⟩
  split <;> rename_i k
  exacts [h.1 v k, by push Not at k; exact k.elim fun i k => h.2 i (mem_compl.2 k.2) v k.1]

theorem joint_inf {x : I → Ω.Sub Unit} (l : x ≤ F.space T) (s) : joint T ⊓ sᶜ.inf x = F.corner T s ⊓ sᶜ.inf x := by
  rw [← inf_of_le_right (inf_mono_fun fun i _ => l i : sᶜ.inf x ≤ _), ← inf_assoc (F.corner ..), ← joint_mix, inf_of_le_right (inf_mono_fun fun i _ => l i)]
  congr 2; ext1; simp [mix]

variable {F} [IsRich Ω] {K : I → Type} [∀ i, Finite (K i)]

theorem exists_splittings {U : V → Set Site} (c : ∀ v, (U v).Countable) (d : Pairwise fun u v => Disjoint (U u) (U v)) (sub : ∀ v, (T₀ v).sites ⊆ U v)
    (fits : ∀ i, ∀ e ∈ F.edges i, S.Fits (T₀ (F.tip e)) (F.cell e) ∧ (T (F.src e)).sites ⊆ U (F.src e)) {ρ : I → ℕ}
    (hi : ∀ i, ρ i * F.jets T₀ i ≤ rk (F.space T₀ i)) (one : ∀ i, ρ i = 1 ∨ #(F.edges i) = 1) {X : I → ℕ → Ω.Map Unit Unit}
    (o : ∀ i c, (On (⋃ e ∈ F.edges i, U (F.tip e))).HasMap (X i c)) (inj : ∀ i c, ∀ v ∈ F.space T₀ i, X i c v = 0 → v = 0) {W B : ∀ i, K i → Ω.Sub Unit}
    (oB : ∀ i k, On ((⋃ v, U v) \ (⋃ e ∈ F.edges i, U (F.tip e)) ∪ F.sites T₀ i) (B i k)) (pure : ∀ i e k, Scalar.Pure (T (F.src e)) (W i k) (B i k)) (e : 0 < ε) :
    ∃ (Q : I → Set Site) (σ : ∀ i, Splitting Ω (ρ i) (X i) ((⋃ e ∈ F.edges i, U (F.tip e)) ∪ Q i)), Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧ ∀ i,
      (Q i).Countable ∧ (∀ v, Disjoint (U v) (Q i)) ∧ rk (σ i).sum = ρ i * F.jets T₀ i ∧ (∀ c, (σ i).Γ c ≤ F.space T₀ i) ∧ ∀ c < ρ i,
        rk ((σ i).Γ c) = F.jets T₀ i ∧ ∀ e ∈ F.edges i, ∀ k, On (T₀ (F.tip e)).sitesᶜ (B i k) →
          exc (W i k ⊓ (σ i).Γ c ⊓ (B i k ⊔ (T (F.src e)).D (T₀ (F.tip e)) (F.cell e))) (B i k) ≤ ε := by
  have apart : Pairwise fun u v => Disjoint (T₀ u).sites (T₀ v).sites := fun u v n => (d n).mono (sub u) (sub v)
  obtain ⟨Q, p, q⟩ := exists_pairwise_disjoint (p := fun i Q => ∃ σ : Splitting Ω (ρ i) (X i) ((⋃ e ∈ F.edges i, U (F.tip e)) ∪ Q),
      Q.Countable ∧ (∀ v, Disjoint (U v) Q) ∧ rk σ.sum = ρ i * F.jets T₀ i ∧ (∀ c, σ.Γ c ≤ F.space T₀ i) ∧ ∀ c < ρ i,
        rk (σ.Γ c) = F.jets T₀ i ∧ ∀ e ∈ F.edges i, ∀ k, On (T₀ (F.tip e)).sitesᶜ (B i k) →
          exc (W i k ⊓ σ.Γ c ⊓ (B i k ⊔ (T (F.src e)).D (T₀ (F.tip e)) (F.cell e))) (B i k) ≤ ε) fun i A cA => by
    have inside {e} (m : e ∈ F.edges i) := (sub _).trans (Set.subset_iUnion₂ (s := fun e _ => U (F.tip e)) e m)
    have away (e) : Disjoint (U (F.src e)) (⋃ e ∈ F.edges i, U (F.tip e)) := Set.disjoint_iUnion₂_right.2 fun _ m => d (F.leaf (F.subset i m) e)
    replace o := o i; replace oB := oB i
    have all := Set.subset_iUnion U; have cZ := Set.countable_iUnion c
    generalize (⋃ e ∈ F.edges i, U (F.tip e)) = H, (⋃ v, U v) = Z at *
    have cR : ((A ∪ Z) \ H).Countable := (cA.union cZ).mono Set.sdiff_subset
    obtain ⟨σ, r, l, k⟩ := exists_splitting cR (fun c => On.mono (o c) (by sites)) (inj i) (F.jets_nonneg T₀ i) (ρ i) (hi i)
      (fun Y y z big => exists_product (S := S) (T := fun e => T (F.src e)) (L := fun e => T₀ (F.tip e)) (F.edges i) (apart.comp_of_injective F.injective) cR
        (fun e m => ⟨(fits i e m).1, by sites [inside m], by sites [(fits i e m).2, away e, all (F.src e)], pure i e⟩) y
        (fun k => On.mono (oB k) (Set.union_subset_union_left _ (by sites))) (z.imp_right fun l => (one i).resolve_left l.ne') big e)
      (Class.finsetInf _ fun e m => On.mono (on_space _) (by sites [inside m]))
    choose Q a b o using fun c => On.exists_countable (σ.on_Γ c)
    choose Q' a' b' o' using fun c => On.exists_countable (σ.on_π c)
    have m := Set.subset_iUnion fun c => Q c ∪ Q' c
    have a := Set.iUnion_subset fun c => Set.union_subset (a c) (a' c)
    have b := (Set.countable_iUnion fun c => (b c).union (b' c)).mono (Set.sdiff_subset (t := H))
    generalize (⋃ c, Q c ∪ Q' c) = Y at *
    exact ⟨_, b, by sites, { σ with on_Γ c := by sites [o c, m c], on_π c := On.mono (o' c) (by sites [m c]) }, b, fun v => by sites [all v], r, l, k⟩
  choose σ q using q
  exact ⟨Q, σ, p, q⟩

end SteinbergForms.Twigs
