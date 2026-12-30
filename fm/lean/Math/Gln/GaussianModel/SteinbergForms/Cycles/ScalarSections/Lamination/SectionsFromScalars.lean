import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.Operators
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.DiagonalEquations

noncomputable section

namespace SteinbergForms.Twigs

open GaussianFoundations GaussianFoundations.Galois Maass Finset Function

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P V E I : Type} [MulAction G P] [DecidableEq V] (F : Twigs G V E I) (T : V → Frame Ω G P) (κ : ℝ)

abbrev tips (i : I) : F.edges i ↪ V := ⟨(F.tip ·), F.injective.comp Subtype.val_injective⟩

def base (v : V) : Width := if F.colour v = none then (T v).width else κ • (T v).width

def step (i : I) : V → Width := ∑ e ∈ F.edges i, Pi.single (F.tip e) ((1 - κ) • (T (F.tip e)).width)

theorem step_apply [DecidableEq I] (i v) : F.step T κ i v = if F.colour v = some i then (1 - κ) • (T v).width else 0 := by
  rw [step, ← sum_image (f := fun v => (Pi.single v ((1 - κ) • (T v).width) : V → Width)) F.injective.injOn]; simp [colour_eq]

theorem base_add [Fintype I] : F.base T κ + ∑ i, F.step T κ i = fun v => (T v).width := funext fun v => by
  classical
  cases h : F.colour v <;> simp [step_apply, base, h, ← add_smul]

variable {F T} in
theorem _root_.SteinbergForms.Frames.NoTorsion.pure [Complete Ω] [Fintype V] [Fintype E] {S : Variety Ω G P} (h : S.NoTorsion) {F : Forest G V E}
    (w : F.Wide S.toFrames T) (v a) : Scalar.Pure (T v) (Frame.joint T) (F.forestDiagonalSum T a) := fun β z => by
  classical
  rw [Forest.forestDiagonalSum, ← sup_attach]
  exact h _ a (F.sub (· ∈ a)) T (by convert w.sub (· ∈ a)) v β z

end SteinbergForms.Twigs

namespace SteinbergForms.Scalar

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Lam Filter Topology Function Finset Minors SteinbergForms.Frame
open SteinbergRankThree (AdicField)

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E]
  [Fintype I] [LinearOrder I] {S : Variety K 𝔾 Lam.Point} (F : Twigs 𝔾 V E I) (T : V → Frame K 𝔾 Lam.Point) (κ : ℝ)

structure Tower where
  R : Roots K V
  g : V → 𝔾
  (A B : R.At)
  eq : framesAt A g = T
  narrow : B.w = κ • A.w

variable {T κ}

theorem IsLam.nonempty_tower (h : IsLam S) (f : S.IsFamily T) (p : κ ∈ Set.Ioo 0 1) : Nonempty (Tower T κ) := by
  obtain ⟨A, g, e⟩ := Lam.Graphs.exists_family (b := 0) (U := ∅) (T := T) ⟨fun v => h.frames ▸ f.mem v, f.sites⟩
  obtain ⟨Q, d, q⟩ := exists_pairwise_disjoint (p := fun v Q => Q.Countable ∧ (∀ u, Disjoint (A u).source.sites Q) ∧
      ∃ B : (A v).label.Source (Lam.canonical (κ • (A v).w)), B.sites ⊆ (A v).source.sites ∪ Q) fun v R c => by
    obtain ⟨B, l⟩ := exists_narrow (A v) ((A v).pos.smul p.1) (smul_le_of_le_one_left (A v).pos.le p.2.le)
      (c.union (Set.countable_iUnion fun v => (A v).source.countable))
    have d : Disjoint (R ∪ ⋃ v, (A v).source.sites) (B.sites \ (A v).source.sites) := Set.disjoint_left.2 fun _ a b => b.2 (l ⟨b.1, a⟩)
    rw [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
    exact ⟨_, B.countable.mono Set.sdiff_subset, d.1, B.countable.mono Set.sdiff_subset, d.2, B, by simp⟩
  choose c o B l using q
  exact ⟨⟨(A · |>.label), _, fun v => (A v).source.countable.union (c v), fun u v n => ((A.disjoint n).union_right (o v u)).union_left
    ((o u v).symm.union_right (d n)), A.apart⟩, g, ⟨(A · |>.w), (A · |>.pos), (A · |>.source), fun _ => Set.subset_union_left⟩,
      ⟨_, fun v => (A v).pos.smul p.1, B, l⟩, e, rfl⟩

namespace Tower

variable (Y : Tower T κ)

theorem unit_eq (v) : Lam.cellUnit (Y.R.label v).toCuts = (T v).unit := congr(($Y.eq v).unit)

theorem width_eq (v) : (framesAt Y.B Y.g v).width = κ • (T v).width := by rw [← congrFun Y.eq v]; simp [Y.narrow, smul_comm κ]

theorem exists_corner (s) : ∃ A : Y.R.At, ∀ v, A.framings v = F.mix Y.A.framings Y.B.framings s v := by
  let d (A : Y.R.At) (v) : {p : Σ w, (Y.R.label v).Source (Lam.canonical w) // p.1.Pos ∧ p.2.sites ⊆ Y.R.sites v} := ⟨⟨_, A.src v⟩, A.pos v, A.subset v⟩
  let e := F.mix (d Y.A) (d Y.B) s
  exact ⟨⟨(e · |>.1.1), (e · |>.2.1), (e · |>.1.2), (e · |>.2.2)⟩, fun v => apply_ite (fun p : type_of% (e v) => Lam.Framing.mk _ _ p.2.1 p.1.2) ..⟩

def corner (s : Finset I) : Y.R.At := (Y.exists_corner F s).choose

theorem framings_corner (s v) : (Y.corner F s).framings v = F.mix Y.A.framings Y.B.framings s v := (Y.exists_corner F s).choose_spec v

theorem frames_corner (s) : framesAt (Y.corner F s) Y.g = F.mix T (framesAt Y.B Y.g) s := funext fun v => by
  rw [framesAt, Roots.At.frame, framings_corner, Twigs.mix, Twigs.mix]; split; exacts [congrFun Y.eq v, rfl]

theorem widths_corner (s) : widthsAt (Y.corner F s) = F.base T κ + ∑ i ∈ s, F.step T κ i := funext fun v => congr(($(Y.frames_corner F s) v).width).trans <| by
  rw [Twigs.mix, apply_ite Frame.width, width_eq]
  cases h : F.colour v <;> simp [F.step_apply, Twigs.base, h]; split <;> module

theorem relations_framesAt_corner_eq_mix (s) : F.forestDiagonalSum (framesAt (Y.corner F s) Y.g) univ = F.forestDiagonalSum (F.mix T (framesAt Y.B Y.g) s) univ := by rw [frames_corner]

theorem space_corner (s) : (Y.corner F s).source.space = joint (F.mix T (framesAt Y.B Y.g) s) := Y.frames_corner F s ▸ (Lam.Graphs.joint_eq ..).symm

structure Ideal (x : I → ℕ → functions σ V) (N : I → K.Sub Unit) (Z : Finset I → K.Sub Unit) (J : Finset I → Y.R.pi.Sub) : Prop where
  full (s) : SteinbergRankThree.Lam.Full (J s)
  on_sites (s) : On (sitesOf F.colour T none) (Z s)
  sub (s) : (Y.corner F s).source.sub (J s) = (Y.corner F s).source.space ⊓ (Z s ⊔ F.forestDiagonalSum (framesAt (Y.corner F s) Y.g) univ)
  pure (s v a) : letI T := framesAt (Y.corner F s) Y.g; Pure (T v) (joint T) (Z s ⊔ F.forestDiagonalSum T a)
  mono {y} : y ≤ N → Monotone fun s => joint T ⊓ sᶜ.inf y ⊓ (Z s ⊔ F.rel T s)
  stable : Stable (fun i c => (cox Y.R).act (x i c)) fun s => coxTopSubspace Y.R (F.base T κ + ∑ i ∈ s, F.step T κ i) ⊓ J s

structure IsSection (i : I) (N : K.Sub Unit) (f : functions σ V) : Prop where
  mem : f ∈ within σ (F.tips i)
  deg : HasWidth (F.step T κ i) f.1
  inj : ∀ s ∈ coxTopSubspace Y.R (widthsAt (Y.corner F {i}ᶜ)), (cox Y.R).act f s = 0 → s = 0
  range : ∃ J, (Y.corner F univ).source.sub J ≤ N ∧ ∀ w, ∀ s ∈ coxTopSubspace Y.R w, (cox Y.R).act f s ∈ J

variable {F Y}

theorem IsSection.exists_op {i N f} (h : Y.IsSection F i N f) (o : On (F.sites T i) N) : ∃ X, (On (⋃ e ∈ F.edges i, Y.R.sites (F.tip e))).HasMap X ∧
    (∀ s, i ∉ s → ActsAs (Y.corner F s) (Y.corner F (insert i s)) f X) ∧ ∀ v ∈ F.space (framesAt Y.B Y.g) i, X v ∈ N ∧ (X v = 0 → v = 0) := by
  classical
  have col (a : F.edges i) := F.colour_target_eq_some_iff.2 a.2
  obtain ⟨X, oX, k⟩ := Scalar.exists_op (F.tips i) h.mem h.deg (A := Y.corner F ∅) (B := Y.corner F {i}) (by simp only [widths_corner]; simp)
  simp only [Set.iUnion_subtype, Embedding.coeFn_mk] at oX
  replace k (s) (n : i ∉ s) := k (Y.corner F s) (Y.corner F (insert i s)) (by simp only [widths_corner, sum_insert n]; abel)
    (fun v o => by
      have : F.colour v ≠ some i := by simpa [F.colour_eq] using o
      rw [Y.framings_corner, Y.framings_corner]; exact if_congr (by clear * - this; cases h : F.colour v <;> simp_all) rfl rfl) fun a => by
    rw [Y.framings_corner, Y.framings_corner, Y.framings_corner, Y.framings_corner]; simp [Twigs.mix, col, n]
  refine ⟨X, oX, k, ?_⟩
  replace k := k {i}ᶜ (by simp)
  rw [insert_compl_self] at k
  have oS : On (⋃ e ∈ F.edges i, Y.R.sites (F.tip e)) (F.space (framesAt Y.B Y.g) i) :=
    On.mono ((F.room (T := framesAt Y.B Y.g) Y.B.framings.disjoint).on_space i) (Set.iUnion₂_mono fun _ _ => Y.B.subset _)
  have sub (v) : (T v).sites ⊆ Y.R.sites v := congrFun Y.eq v ▸ Y.A.subset v
  have e : (Y.corner F {i}ᶜ).source.space = F.space (framesAt Y.B Y.g) i ⊓ F.corner T {i}ᶜ := by simp [space_corner, F.joint_mix, inf_comm]
  have cancel {A B : K.Sub Unit} (a : On (⋃ e ∈ F.edges i, Y.R.sites (F.tip e)) A) (b : On (⋃ e ∈ F.edges i, Y.R.sites (F.tip e)) B)
      (l : A ⊓ F.corner T {i}ᶜ ≤ B) : A ≤ B := by
    have := Modules.excess_inf_sup_eq_mul₆ (Y := F.corner T {i}ᶜ) a b (Class.finsetInf _ fun v m => On.compl (on_space _) (Set.disjoint_iUnion₂_left.2 fun e k =>
      (Y.R.disjoint (by rintro rfl; simp [F.colour_target_eq_some_iff.2 k] at m)).mono_right (sub v))) (Class.bot _) disjoint_compl_right
    rw [sup_bot_eq, excess_eq_zero₂.2 l, excess_bot₂] at this
    exact excess_eq_zero₂.1 ((mul_eq_zero.1 this.symm).resolve_right (ne_of_gt ((rk_joint_pos (T := framesAt (Y.corner F {i}ᶜ) Y.g)
      (Y.corner F _).framings.disjoint).trans_le (rk_mono ((Lam.Graphs.joint_eq ..).trans_le (e.trans_le inf_le_right))))))
  obtain ⟨J, l, m⟩ := h.range
  have a := cancel oS (Class.relPreimage _ oX (On.mono o (Set.iUnion₂_mono fun _ _ => sub _))) (e ▸ Lin.Map.image_le_iff.1 ((k.image_le (m _)).trans l))
  have b := cancel (A := _ ⊓ X.ker) (Class.inf _ oS (Class.relPreimage _ oX (Class.bot _))) (Class.bot _)
    (by rw [inf_right_comm, ← e]; exact k.ker_le h.inj)
  exact fun v m => ⟨Lin.Map.mem_preimage.1 (a m), fun z => Lin.Sub.mem_bot.1 (b ⟨m, by simpa⟩)⟩

theorem wide (Y : Tower T κ) (h : IsLam S) {η t} (f : F.Fits S.toFrames T η t) (l : S.bound * η ≤ κ) (s) : F.Wide S.toFrames (framesAt (Y.corner F s) Y.g) := by
  refine ⟨h.family _ _, f.small, fun v => ?_⟩
  rw [frames_corner, Twigs.mix]; split <;> rename_i k
  · exact f.wide v
  push Not at k
  obtain ⟨i, k, -⟩ := k
  obtain ⟨e, m, rfl⟩ := F.colour_eq.1 k
  rw [width_eq, Forest.load, sum_eq_single_of_mem e (by simp) (by simp [F.leaf (F.subset i m), F.injective.eq_iff])]
  have := S.bound_pos; have := (T (F.tip e)).width_pos.le
  grw [(f.peak_le (F.subset i m)).2, smul_smul, l]

theorem base_mem (Y : Tower T κ) (h : IsLam S) {η t} (f : F.Fits S.toFrames T η t) (l : S.bound * η ≤ κ) : F.base T κ ∈ (mod S Y.R Y.g F.toForest).dom := by
  rw [show F.base T κ = widthsAt (Y.corner F ∅) by simp [Y.widths_corner]]; exact fun v => ⟨widthsAt_pos _ v, (Y.wide h f l ∅).wide v⟩

end Tower

theorem injective_of_reg {R : Roots K V} {g v f s} {w : V → Width} {F : Forest 𝔾 V E} (r : (cox R).Reg (mod S R g (F.sub fun _ => False)) v f) (p : ∀ v, (w v).Pos)
    (m : s ∈ coxTopSubspace R w) (z : (cox R).act f s = 0) : s = 0 := by
  have := r.inj (fun v => ⟨p v, by simpa [Forest.load] using (p v).le⟩) s m (z ▸ zero_mem _)
  simp only [mod, null, Lam.jointKer, Submodule.mem_iInf] at this
  simpa [(Label.mem_sections.1 (scalarSections_le_sec_smul _ m)).1] using this 1 0 .univ .univ

variable (h : IsLam S) (n : ℕ) {ε : ℝ} (ε₀ : 0 < ε)
include h ε₀

set_option maxHeartbeats 800000 in
theorem IsLam.eventually_choice : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [LinearOrder I]
    {F : Twigs 𝔾 V E I} {T t} (Y : Tower T κ) {ρ : I → ℕ} {N x Z Z' J J'}, Fintype.card V ≤ n → Fintype.card I ≤ n → F.Fits S.toFrames T η t → t.Pos →
      (∀ i, ρ i ∈ Set.Icc 1 n ∧ (ρ i = 1 ∨ #(F.edges i) = 1)) → (∀ i, N i ≤ F.space T i ∧ On (F.sites T i) (N i)) → (∀ i c, Y.IsSection F i (N i) (x i c)) →
        Z' ≤ Z → Y.Ideal F x N Z J → Y.Ideal F x N Z' J' → ∀ δ > 0, ∃ y : Choice (F.sites T) N fun i => ρ i * F.jets T i,
          (∀ v i, Disjoint (T v).sites (y.spare i)) ∧ ∀ k : ℕ, letI A (J : Finset I → _) s := coxTopSubspace Y.R (F.base T κ + ∑ i ∈ s, F.step T κ i) ⊓ J s
            .ofReal (Cube.coh (fun s => joint T ⊓ sᶜ.inf y.sub ⊓ (Z s ⊔ F.rel T s)) (fun s => Z' s ⊔ F.rel T s) k) ≤
              multiCubeCohomologyDim ρ (fun i c => (cox Y.R).act (x i c)) (A J) (A J') k + .ofReal (ε * F.unit T t + δ) := by
  obtain ⟨e, e₀, small⟩ := exists_pos_mul_lt ε₀ (2 * 2 ^ n * ((n + 1) ^ n : ℕ))
  filter_upwards [Twigs.eventually_excess_le₃ 𝔾 n e₀, Ioo_mem_nhdsGT one_pos] with κ rank ⟨κ₀, κ₁⟩
  have b₀ := S.bound_pos
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < κ * κ / (S.bound * (n + 1)))] with η ⟨η₀, thin⟩ V E I _ _ _ _ _ F T t Y ρ N x Z Z' J J' cV cI f t₀ r o sec l
    j j' δ δ₀
  classical
  rw [lt_div_iff₀' (by positivity)] at thin
  have η₁ : S.bound * η ≤ κ * κ := by grw [← thin, ← n.cast_nonneg (α := ℝ)]; simp
  have κ₂ := mul_le_of_le_one_right κ₀.le κ₁.le
  have wide := Y.wide h f (η₁.trans κ₂)
  choose X oX acts inj using fun i c => (sec i c).exists_op (o i).2
  replace acts (s c i) := acts i c s
  have comm (i c j d) (n : i ≠ j) : Commute (X i c) (X j d) := SteinbergRankThree.commute_of_indep (On.indep (oX i c) (oX j d) (Set.disjoint_iUnion₂_left.2 fun a p =>
    Set.disjoint_iUnion₂_right.2 fun b q => Y.R.disjoint (F.injective.ne (disjoint_iff_ne.1 (F.disjoint n) a p b q))))
  have fits {i e} (m : e ∈ F.edges i) {c : ℕ} (p : c ∈ Set.Icc 1 (n + 1)) : S.Fits (framesAt Y.B Y.g (F.tip e)) ((c : ℝ) • F.cell e) := by
    have c₀ : (0 : ℝ) < c := Nat.cast_pos.2 p.1; have := (T (F.tip e)).width_pos.le
    refine ⟨(h.family ..).mem _, (Cell.supp_smul_subset ..).trans (f.supp (F.subset i m)), ?_⟩
    grw [Y.width_eq, Cell.peak_smul, max_eq_left c₀.le, (f.peak_le (F.subset i m)).2, smul_smul, smul_smul, p.2, Nat.cast_succ, thin, κ₂]
  have area {i e} (m : e ∈ F.edges i) {c : ℕ} (p : c ∈ Set.Icc 1 (n + 1)) :
      c * ((framesAt Y.B Y.g (F.tip e)).unit * (F.cell e).area) ≤ rk (framesAt Y.B Y.g (F.tip e)).space := by
    refine le_trans ?_ ((S.exc_K (fits m p) S.nonempty.some).ge.trans (excess_le_rk₂ ..))
    rw [Cell.area_smul, max_eq_left c.cast_nonneg, mul_left_comm]
    gcongr _ * (?_ * _)
    exacts [(unit_pos _).le, Cell.area_nonneg _, le_self_pow₀ (Nat.one_le_cast.2 p.1) (by simpa using 𝔾.m_pos.ne')]
  have jets (i) : F.jets (framesAt Y.B Y.g) i = F.jets T i := by simp only [Twigs.jets, ← Y.unit_eq]; rfl
  have stable {Z J} (j : Y.Ideal F x N Z J) : Stable (fun i c => (cox Y.R).act (x i c)) fun s => coxTopSubspace Y.R (widthsAt (Y.corner F s)) ⊓ J s := by
    simpa only [Y.widths_corner] using j.stable
  have key := F.exists_choice (S := S) (T := T) (T₀ := framesAt Y.B Y.g) Y.R.countable Y.R.disjoint (fun v => ⟨congrFun Y.eq v ▸ Y.A.subset v, Y.B.subset v⟩)
    (fun i e m => by simpa using fits m (c := 1) (by simp)) (r · |>.1.1) (fun i => (r i).2.elim (fun e => by
      rw [e, F.rk_space (h.family ..).sites, Nat.cast_one, one_mul]
      exact prod_le_prod₀ (fun _ _ => mul_nonneg (unit_pos _).le (Cell.area_nonneg _)) fun e m => by simpa using area m (c := 1) (by simp)) fun e => by
      obtain ⟨a, e⟩ := card_eq_one.1 e
      simpa [Twigs.jets, Twigs.space, e] using area (e ▸ mem_singleton_self a) ⟨(r i).1.1, Nat.le_succ_of_le (r i).1.2⟩) (r · |>.2) oX inj (o · |>.1) l
    (fun s => by
      simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, bot_sup_eq, ← F.mix_src (a := T) (b := framesAt Y.B Y.g) (s := s), ← Y.frames_corner]
      exact ⟨⟨Class.bot _, fun _ => h.pure.pure (wide s) _⟩, ⟨j.on_sites s, fun _ => j.pure s _⟩, j'.on_sites s, fun _ => j'.pure s _⟩) (by
      have k {Z J} (j : Y.Ideal F x N Z J) := And.intro (@j.mono) ((stable j).into acts comm)
      simpa only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, j.sub, j'.sub, Y.space_corner, Y.relations_framesAt_corner_eq_mix] using And.intro (k j) (k j'))
    (mul_nonneg e₀.le (F.unit_nonneg (T := T) t₀.le)) δ₀ fun s => ?_
  · simp only [← Y.space_corner, ← Y.relations_framesAt_corner_eq_mix, ← j.sub, ← j'.sub, multiCubeCohomologyDim_into acts (stable j) (stable j') j'.full comm, Y.widths_corner] at key
    obtain ⟨y, a, b⟩ := key
    refine ⟨{ y with rk_sub i := jets i ▸ y.rk_sub i }, a, fun k => (b k).trans ?_⟩
    have := F.unit_nonneg (T := T) t₀.le
    grw [← small, ← mul_assoc, prod_le_pow_card _ _ (n + 1) fun i _ => Nat.le_succ_of_le (r i).1.2, card_univ, cI, cI] <;> simp
  have same (v) : (F.mix T (framesAt Y.B Y.g) s v).unit = (T v).unit := by unfold Twigs.mix; split; exacts [rfl, Y.unit_eq v]
  have near (v) : (F.mix T (framesAt Y.B Y.g) s v).width ∈ Set.Icc (κ • (T v).width) (T v).width := by
    have := smul_le_of_le_one_left (T v).width_pos.le κ₁.le
    unfold Twigs.mix; split; exacts [⟨this, le_rfl⟩, ⟨(Y.width_eq v).ge, (Y.width_eq v).trans_le this⟩]
  have up {p v} (l : p ≤ η • (T v).width) : p ≤ (η / κ) • (F.mix T (framesAt Y.B Y.g) s v).width := by
    grw [l, ← (near v).1, smul_smul, div_mul_cancel₀ _ κ₀.ne']
  simpa only [Twigs.unit, same] using rank (F := F) (u := (F.present s)ᶜ) cV ⟨Y.frames_corner F s ▸ wide s, fun v => (near v).2.trans (f.width_le v), f.supp,
    fun m => (f.peak_le m).imp up up⟩ t₀ (by positivity) (by rwa [← mul_div_assoc, div_le_iff₀ κ₀]) (F.compl_present s ▸ biUnion_subset.2 fun i _ => F.subset i)
      fun e m => by grw [F.mix_target_eq_ite, ite_eq_right (mem_compl.1 m), Y.width_eq, f.width_le]

set_option maxHeartbeats 800000 in
theorem IsLam.eventually_cohLe : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [LinearOrder I]
    {F : Twigs 𝔾 V E I} {T t} {ρ : I → ℕ} {p : Finset ℕ} {c}, Fintype.card V ≤ n → Fintype.card I ≤ n → #p ≤ n → F.Fits S.toFrames T η t → t.Pos → 0 ≤ c →
      (∀ i, ρ i ∈ Set.Icc 1 n ∧ (ρ i = 1 ∨ #(F.edges i) = 1)) → (∀ (R : Roots K V) g N, (∀ v, Lam.cellUnit (R.label v).toCuts = (T v).unit) →
        F.base T κ ∈ (mod S R g F.toForest).dom → (cox R).Good N → ∃ x : I → ℕ → _, (∀ i c, x i c ∈ within σ (F.tips i) ∧ (cox R).Reg N (F.step T κ i) (x i c)) ∧
          ∑ k ∈ p, (cox R).coh (mod S R g F.toForest) ρ (F.step T κ) x (F.base T κ) k ≤ .ofReal c) → F.CohLe T ρ p (c + ε * F.unit T t) := by
  obtain ⟨e, e₀, small⟩ := exists_pos_mul_lt ε₀ n
  filter_upwards [h.eventually_choice n e₀, Ioo_mem_nhdsGT one_pos] with κ k κ₀
  filter_upwards [k, Ioo_mem_nhdsGT (div_pos κ₀.1 S.bound_pos)] with η k thin V E I _ _ _ _ _ F T t ρ p c cV cI cp f t₀ c₀ r ex ζ ζ₀
  obtain ⟨Y⟩ := h.nonempty_tower f.1.1 κ₀
  obtain ⟨δ, δ₀, tiny⟩ := exists_pos_mul_lt ζ₀ n
  have wide := Y.wide h f ((lt_div_iff₀' S.bound_pos).1 thin.2).le
  obtain ⟨x, reg, le⟩ := ex Y.R Y.g _ Y.unit_eq (Y.base_mem h f ((lt_div_iff₀' S.bound_pos).1 thin.2).le)
    (h.good (g := Y.g) (F := F.sub fun _ => False) fun e => e.2.elim)
  have d (i c) := (reg i c).2.deg
  have M := isMod (S := S) (R := Y.R) (g := Y.g) (F := F.toForest)
  have mono (y : I → K.Sub Unit) (Z) : Monotone fun s => joint T ⊓ sᶜ.inf y ⊓ (Z ⊔ F.rel T s) := fun _ _ l => by
    beta_reduce; gcongr; exact F.rel_mono T l
  obtain ⟨y, fresh, b⟩ := k Y (N := F.space T) (x := x) (Z := ⊤) (Z' := ⊥) (J := ⊤) (J' := fun _ => (mod S Y.R Y.g F.toForest).B 0) cV cI f t₀ r
    (fun i => ⟨le_rfl, (F.room f.sites).on_space i⟩) (fun i c => ⟨(reg i c).1, d i c, fun _ => injective_of_reg (reg i c).2 (widthsAt_pos _),
      ⊤, by simpa [Y.space_corner, show F.mix T (framesAt Y.B Y.g) univ = T by ext1; simp [Twigs.mix]] using F.joint_le_space T i, by simp⟩) bot_le
    ⟨fun _ => .top, fun _ => Class.top _, by simp, by simp [Pure], fun _ => mono _ _, by simpa using! M.top.stable d _⟩
    ⟨fun _ => M.full 0, fun _ => Class.bot _, fun s => by simpa using! h.sub_null f.small _ (wide s).wide, fun s => by simpa using! h.pure.pure (wide s),
      fun _ => mono _ _, (M.top.stable d _).inf (M.bot.stable d 0)⟩ δ δ₀
  have eq (k) : multiCubeCohomologyDim ρ (fun i c => (cox Y.R).act (x i c)) (fun s => coxTopSubspace Y.R (F.base T κ + ∑ i ∈ s, F.step T κ i))
      (fun s => coxTopSubspace Y.R (F.base T κ + ∑ i ∈ s, F.step T κ i) ⊓ (mod S Y.R Y.g F.toForest).B 0) k = (cox Y.R).coh (mod S Y.R Y.g F.toForest) ρ (F.step T κ) x _ k :=
    multiCubeCohomologyDim_congr (f := fun _ => .id) (M.top.stable d (F.base T κ)) (M.bot.stable d (F.base T κ))
      (fun _ => ⟨id, fun m => (and_iff_right m).symm, fun v m => ⟨v, m, by simp⟩⟩) (by simp) k
  simp only [Pi.top_apply, Pi.bot_apply, top_sup_eq, inf_top_eq, bot_sup_eq, eq] at b
  have U := F.unit_nonneg (T := T) t₀.le
  have := sum_le_sum fun k (_ : k ∈ p) => b k
  grw [sum_add_distrib, le, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => Cube.coh_nonneg .., sum_const, ← ENNReal.ofReal_nsmul,
    ← ENNReal.ofReal_add c₀ (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), nsmul_eq_mul, cp] at this
  exact ⟨y, fresh, this.trans (by linarith [mul_le_mul_of_nonneg_right small.le U])⟩

end SteinbergForms.Scalar
