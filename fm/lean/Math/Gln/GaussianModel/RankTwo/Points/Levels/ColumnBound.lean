import Gln.GaussianModel.RankTwo.Points.Levels.MirrorMeans
import Gln.GaussianModel.RankTwo.Points.Levels.Rescaling
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices
import Gln.GaussianModel.RankTwo.Points.Values.Products

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset ValuedField

section
variable {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} {Θ : ℝ}

def lenOn (Θ : ℝ) (M : K.Mod Unit) (N : K.Sub Unit) (A : Fin n → K.Sub Unit) : ℝ := len (M ⊓ lat N) (univ.inf fun r => ball Θ ⊔ sub (A r))

theorem lenOn_mono {M M' : K.Mod Unit} (l : M ≤ M') (N) (A : Fin n → _) : lenOn Θ M N A ≤ lenOn Θ M' N A :=
  len_mono_left (inf_le_inf_right _ l) _ (within_finsetInf_iff.2 fun _ _ => by within)

theorem bdd_lenOn {P : Type*} (M : P → K.Mod Unit) (N : P → _) (A : P → Fin n → _) : Bdd fun z => lenOn Θ (M z) (N z) (A z) :=
  .of_mem (b := len (ball 0 : K.Mod Unit) (ball Θ)) fun _ => ⟨len_nonneg .., len_mono (inf_le_right.trans (lat_le_ball _)) (by simp)⟩

theorem lenOn_perm (g) (M : K.Mod Unit) (N) (A : Fin n → _) : lenOn Θ (move g M) (perm g N) (perm g <| A ·) = lenOn Θ M N A := by
  rw [lenOn, lenOn, ← len_move g (M ⊓ _)]; simp

theorem length_le_excess {Y Z : K.Mod Unit} {N : K.Sub Unit} (p : 0 ≤ Θ) (l : Y ≤ ball 0) (z : ball Θ ≤ Z) : len Y Z ≤ len (Y ⊓ sub N) Z + Θ * exc (span Y) N := by
  have a := len_eq_of_le_left (inf_le_left (b := sub N)) (twist Θ Y) (within_twist ..)
  rw [len_twist_self Y p, ← len_inf_of_le (Z := twist Θ Y) (inf_le_right (a := Y) (b := sub N)), show twist Θ Y ⊓ sub N = twist Θ (Y ⊓ sub N) by simp,
    len_twist_self _ p, Hom.map_inf, span_sub] at a
  have : twist Θ Y ≤ Z := le_trans (by simpa using (twist Θ).mono l) z
  rw [len_eq_of_le_left (inf_le_left (b := sub N)) Z, excess_eq_rank_sub_rank_inf₂]
  linarith [len_mono_right Y (sup_le_sup_left this (Y ⊓ sub N))]

theorem lenOn_le_add (p : 0 ≤ Θ) (M : K.Mod Unit) (N N') (A A' : Fin n → _) :
    lenOn Θ M N A ≤ lenOn Θ M N' A' + Θ * (exc N N' + ∑ r, exc (A' r) (A r)) := by
  have z (A : Fin n → K.Sub Unit) : ball Θ ≤ univ.inf fun r => ball Θ ⊔ sub (A r) := by simp
  have a := length_le_excess (Y := M ⊓ lat N) (N := N') p (inf_le_right.trans (lat_le_ball _)) (z A)
  grw [show span (M ⊓ lat N) ≤ N by simp] at a
  have := z A; have := z A'
  have b := len_mono_left (X := M ⊓ lat N ⊓ sub N') (Y := M ⊓ lat N') (by rw [inf_assoc, lat_inf_sub]; gcongr; simp) (univ.inf fun r => ball Θ ⊔ sub (A r))
  have c := len_triangle (M ⊓ lat N') ((univ.inf fun r => ball Θ ⊔ sub (A' r)) ⊓ ball 0) (univ.inf fun r => ball Θ ⊔ sub (A r))
  have d (r) : len ((univ.inf fun r => ball Θ ⊔ sub (A' r)) ⊓ ball 0) (ball Θ ⊔ sub (A r)) ≤ Θ * exc (A' r) (A r) := by
    refine (len_mono_left (inf_le_inf_right _ (inf_le (mem_univ r))) _).trans ?_
    rw [sup_inf_assoc_of_le _ (ball_le_ball p), sup_comm, len_sup_of_le le_sup_left]
    simpa [len_of_le (Y := sub (A' r) ⊓ ball 0 ⊓ sub (A r)) (Z := ball Θ ⊔ sub (A r)) (inf_le_right.trans le_sup_right)] using
      length_le_excess (Y := sub (A' r) ⊓ ball 0) (Z := _ ⊔ sub (A r)) (N := A r) p inf_le_right le_sup_left
  have e := (len_finsetInf_le univ _ _ fun _ _ => by within).trans (sum_le_sum fun r _ => d r)
  rw [len_inf_of_le (inf_le_right.trans (lat_le_ball _))] at c
  rw [← mul_sum] at e; unfold lenOn; linarith

def ringLen (Θ : ℝ) (D : Finset ℝ) {β : Type} (k : ℝ → β) (X : Fin (n + 1) → K.Sub (Unit ⊕ Unit)) (E : Fin (n + 1) ⊕ β → K.Sub Unit) : ℝ :=
  lenOn Θ (D.sup fun t => twist t (lat (E (.inr (k t))))) ((X 0).map .fst) fun r => E (.inl r) ⊔ (X r).map .snd

theorem isLength_ringLen (p : 0 ≤ Θ) (D) {β : Type} (k : ℝ → β) : IsLength (ringLen (K := K) (n := n) Θ D k) where
  mem h a e := h.len_van ((IsGeneratedBoundedModule.finsetSup fun t _ => (e _).lat.twist t).inf ((a 0).map _).lat) (fun _ => inf_le_right.trans (lat_le_ball _))
    (fun r => (e _).sup ((a r).map _)) p _
  bdd := bdd_lenOn ..
  le := ⟨Θ * 2, by positivity, fun A B E => (lenOn_le_add p ..).trans <| add_le_add le_rfl <| by
    rw [mul_assoc, two_mul]; gcongr with r
    · grw [excess_map_le₃, excess_le_dist₂]; exact single_le_sum (f := fun r => dist (A r) (B r)) (by simp) (mem_univ 0)
    · grw [excess_sup_sup, excess_self₃, excess_map_le₃, excess_le_dist₂, dist_comm, zero_add]⟩

end

def shapes (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 2) → Shape := Sum.elim (fun _ => ⟨1, ((n + 1 : ℕ) : ℝ)⁻¹, by positivity, Nat.cast_inv_le_one _, le_rfl⟩)
  fun k => ⟨k.1 / (n + 1), 0, le_rfl, by positivity, div_le_one_of_le₀ (mod_cast k.is_le) (by positivity)⟩

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) (Λ : Planes.Levels W)
  {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) {X : Sys Ω} {a : ℝ}

def Reflects (X : Sys Ω) : Prop := ∃ N A, sys N A = X ∧ On Λ.sitesᶜ (N.prod A) ∧
  ∀ M n : ℕ, Mirrors F Λ (shapes n) (Sum.elim id 0) (M + 1 : ℕ) R (N.prod (N ⊓ A))

theorem explicitAt_inr (l n z k) : explicitAt F Λ (shapes n) (Sum.elim id 0) l z (.inr k) = Grid.polys F Λ l (k.1 / (n + 1)) :=
  congrArg F.limit.lim <| funext fun _ => eq_of_le_of_rk_le inf_le_left <| by rw [Acts.rk_polys_eq_min _ (by positivity)]; simp [shapes]

local instance (l : F.I → ℝ) (c : F.I → _) (ε) : HasLim fun i => (Λ.frame (l i)).kernel Unit 1 (c i) ε := .of_on Λ.finite.countable fun _ => Λ.on_kernel
local instance (l : F.I → ℝ) (v) : HasLim fun i => (Λ.frame (l i)).polys Unit v := .of_on Λ.finite.countable fun _ => Λ.sites_frame _ ▸ Frame.on_polys _

variable {F Λ R}

theorem columnLen_le {N N' : F.K.Sub Unit} {A A' : F.Pt → _} {M n : ℕ} (pos : 0 < M)
    (h : EqualMeans F Λ (shapes n) (Sum.elim id 0) M (N.prod <| A ·) (N'.prod <| A' ·)) (off : On Λ.sitesᶜ N') (off' : ∀ z, On Λ.sitesᶜ (A' z))
    {Θ v v' : ℝ} (p : 0 ≤ Θ) (z : 0 ≤ v) (lt : M / (n + 1) < v' - v) {D : Finset ℝ} (d : ∀ t ∈ D, 0 ≤ t) :
    (F.lattice fun l => F.slope.pow (n + 1) fun y => F.slope (Grid.columnLen F Λ M A N Θ v D l y)) ≤
      F.lattice fun l => F.slope fun y => F.slope.pow (n + 1) (Grid.rowLen F Λ M A' (lat N') (Θ + v') l y) := by
  let k (t : ℝ) : Fin (n + 2) := ⟨min ⌈(t + v) / M * (n + 1)⌉₊ (n + 1), by omega⟩
  unfold Grid.columnLen Grid.rowLen
  simp only [Weight.const_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ((h _ (isLength_ringLen p D k)).trans_le ?_)) M.cast_nonneg
  · refine (columns F (n + 1)).mono (f := fun z => lenOn Θ (D.sup fun t => twist t (lat (Grid.polys F Λ (F.p · * M) ((t + v) / M)))) N
      fun r => explicitAt F Λ (shapes n) (Sum.elim id 0) (F.p · * M) z (.inl r) ⊔ A (columnPt F z r)) (fun z => ?_) (bdd_lenOn ..) (bdd_lenOn ..)
    simp only [ringLen, Lin.Sub.map_fst_prod, Lin.Sub.map_snd_prod, explicitAt_inr]
    refine lenOn_mono (sup_mono_fun fun t _ => (twist t).mono (lat_mono ?_)) ..
    refine F.limit.lim_le_lim fun i => ?_
    rcases min_choice ⌈(t + v) / M * (n + 1)⌉₊ (n + 1) with e | e <;> simp only [k, e]
    · exact Acts.polys_mono _ ((le_div_iff₀ (by positivity)).2 (Nat.le_ceil _))
    · exact le_top.trans (Acts.polys_eq_top _ (by simp [Nat.cast_add_one_ne_zero])).ge
  · refine ((rows F (n + 1)).mono (g := fun z => lenOn (Θ + v') ⊤ N' fun r => Grid.zeros F Λ (fun _ => M) (fun i => (rowPt F z r i).2) (n + 1) ⊔ A' (rowPt F z r))
      (fun z => ?_) (bdd_lenOn ..) (bdd_lenOn ..)).trans_eq (by simp only [lenOn, top_inf_eq]; rfl)
    simp only [lenOn, top_inf_eq, Lin.Sub.map_fst_prod, Lin.Sub.map_snd_prod, explicitAt_inr]
    refine len_le_row F Λ (Nat.cast_pos.2 pos) D id _ (fun t m => ⟨by positivity, ?_⟩) _ _ off fun _ => off' _
    have := d t m
    grw [show (k t).1 ≤ _ from min_le_left .., Nat.ceil_lt_add_one (by positivity), ← add_lt_of_lt_sub_left lt]
    apply le_of_eq; rw [id]; field_simp; ring

theorem exists_fixing {f} {ι : Type} [Finite ι] {U : Set Site} (c : U.Countable) {X : (Fun F.K).Sub ι} {A : F.Pt → _} [lim : HasLim A] {g} (off : On Uᶜ X)
    (a : ∀ z, On Uᶜ (A z)) (h : (F.sample R f).Values F.w X (perm g <| A ·)) :
    ∃ k : Equiv.Perm Site, (∀ s ∈ U, k s = s) ∧ (F.sample R f).Values F.w X (perm k <| A ·) := by
  obtain ⟨⟨T, sub, hT, fix⟩, V, hV, on⟩ := And.intro off lim.1
  obtain ⟨u, fixes, dis⟩ := exists_perm_disjoint hT ((hV.mono (Set.sdiff_subset (t := U))).image g) c (Set.subset_compl_iff_disjoint_left.1 sub)
  obtain ⟨k, e, e'⟩ := Site.exists_glue₂ c (hV.mono Set.sdiff_subset) 1 (u * g) Set.disjoint_sdiff_right (by simpa [Set.image_image] using dis)
  refine ⟨k, e, ?_⟩
  simpa only [fix u fixes, ← perm_mul, On.congr (On.inter (on _) (a _)) e'] using h.copy u

theorem Reflects.columnRule (h : Reflects F Λ R X) (hX : X.Over S.const ⊤) {f} (emb : F.Embeds R f) (gen : (F.sample R f).IsGeneric F.w) {V}
    (ev : (F.sample R f).Evaluates F.w (sysOver S f X) V)
    (row : ∀ V, (F.sample R f).Evaluates F.w (sysOver S f (S.mirror.sysMap X)) V → Grid.RowRule F Λ V a) : Grid.ColumnRule F Λ V a := by
  obtain ⟨N₀, A₀, rfl, off, mirrors⟩ := h
  intro N A ⟨_, hN, hA, le, eq⟩ Θ p v hv η e D d
  have c := (Sys.over_sys.1 hX).1
  have c' := S.const_mirror c
  have o : On Λ.sitesᶜ N₀ ∧ On Λ.sitesᶜ A₀ := by simpa using And.intro ((On _).map (f := .fst) off) ((On _).map (f := .snd) off)
  obtain ⟨B', _, b', on'⟩ := gen.exists_values_on (fnOver_mem S f (S.mirror A₀)) ((fnEmb S f).on (S.mirror.on o.2))
  have n' := (F.sample R f).values_of_const F.w c'
  have off' := f.on (S.const.toLin.on c' (S.mirror.on o.1))
  have ev' := Sample.evaluates_sys b' (f (S.const.toLin (S.mirror N₀)))
  rw [← fnOver_const S f c', ← sysOver_sys, ← SitedFieldEmbedding.sysMap_sys] at ev'
  generalize f (S.const.toLin (S.mirror N₀)) = N' at *
  have copy : Grid.IsCopy F Λ (sampledSystem₂ N' B') N' (N' ⊓ B' ·) :=
    ⟨inferInstance, off', fun z => (On _).inf off' (on' z), fun _ => inf_le_left, sample_eq_iff.2 ⟨1, by simp [perm_one]⟩⟩
  have rank : F.w (sampledSystem₂ N' B').rank = F.w V.rank := by rw [ev'.isLattice.mean_rank gen, ev.isLattice.mean_rank gen, rank_sysOver, rank_sysOver, SitedFieldEmbedding.rank_sysMap]
  obtain ⟨k, fix, values⟩ : ∃ k : Equiv.Perm Site, (∀ s ∈ Λ.sites, k s = s) ∧
      (F.sample R f).Values F.w (fnOver S f (N₀.prod (N₀ ⊓ A₀))) fun z => perm k (N.prod (A z)) := by
    rw [sysOver_sys, fnOver_const S f c, Sample.evaluates_iff, ← eq] at ev
    obtain ⟨B, _, b, eq⟩ := ev
    obtain ⟨g, eN, eA⟩ := sample_eq_iff.1 eq.symm
    have n := (F.sample R f).values_of_const F.w c
    refine exists_fixing (g := g) Λ.finite.countable ((fnEmb S f).on ((On _).prod o.1 ((On _).inf o.1 o.2))) (fun z => (On _).prod hN (hA z)) ?_
    simp only [inf_of_le_right (le _)] at eA
    simpa only [← fnEmb_apply, Lax.map_prod, Hom.map_inf, eN, eA] using! n.prod (n.inf b)
  obtain ⟨v', lt, near⟩ := (ContinuousAt.eventually_lt (x₀ := v) (f := fun v => F.w V.rank * ((Θ + v) ^ 2 / 2 + a * (Θ + v)) + η / 2) (by fun_prop)
    continuousAt_const (add_lt_add_right (half_lt_self e) _)).exists_gt
  filter_upwards [row _ ev' copy (Θ + v') (by linarith) _ (half_pos e), eventually_gt_atTop 0] with M row pos
  filter_upwards [row, eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).eventually_lt_const (sub_pos.2 lt)] with n row pos' fine
  obtain ⟨⟨M, rfl⟩, n, rfl⟩ := And.intro (Nat.exists_eq_add_one.2 pos) (Nat.exists_eq_add_one.2 pos')
  simp only [Lax.map_prod] at values
  refine le_trans (le_of_eq ?_) ((columnLen_le pos (mirrors M n f emb gen _ _ values ?_) off' copy.kernel p hv.le (mod_cast fine) d).trans ((rank ▸ row).trans near.le))
  · refine F.lattice.congr fun l => Weight.congr _ fun y => F.slope.congr fun x => congrArg _ ((lenOn_perm k ..).symm.trans ?_)
    have a (l c n) : On Λ.sites (Grid.zeros F Λ l c n) := F.limit.on_lim (.of_forall fun _ => Λ.on_kernel)
    have b (l v) : On Λ.sites (Grid.polys F Λ l v) := F.limit.on_lim (.of_forall fun i => Λ.sites_frame (l i) ▸ Frame.on_polys _)
    simp [lenOn, On.congr (h := 1) (a ..) fix, On.congr (h := 1) (b ..) fix]
  · simpa only [← fnEmb_apply, Lax.map_prod, Hom.map_inf] using! n'.prod (n'.inf b')

variable (Λ R) [ValuedLimits] [HasCopies L] {Θ : Integers.Theta L} [Reciprocal Θ Y.toRules] [SmallExcess Y.toRules] (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem typical_reflects_closure {C : Set (Ω.Sub Unit × Ω.Sub Unit)} (c : C.Countable) : ∀ᶠ F in typicalFar W, ∀ X ∈ closure C, Reflects F Λ R (sys X.1 X.2) := by
  have := c.to_subtype
  obtain ⟨g, -, off⟩ := exists_perm_off_family (X := fun _ : Unit => (⊤ : Ω.Sub Unit)) Λ.finite.countable (fun _ => (On _).top) fun X : C => X.1.1.prod X.1.2
  filter_upwards [eventually_countable_forall.2 fun a : C × ℕ × ℕ => typical_mirrors Λ (shapes a.2.2) (Sum.elim id 0) R same (Nat.cast_pos.2 a.2.1.succ_pos)
    ((On _).prod ((On _).map (f := .fst) (off a.1)) ((On _).inf ((On _).map (f := .fst) (off a.1)) ((On _).map (f := .snd) (off a.1))))] with F h X m
  simp only [Lax.map_prod, Lin.Sub.map_fst_prod, Lin.Sub.map_snd_prod] at h off
  exact ⟨_, _, sys_perm g .., (On.closed _ _).closure_subset (map_mem_closure (f := fun X : _ × _ => (perm g X.1).prod (perm g X.2)) (by fun_prop) m fun X m => off ⟨X, m⟩),
    fun M n => (isClosed_mirrors ..).closure_subset <|
      map_mem_closure (f := fun X : _ × _ => (perm g X.1).prod (perm g X.1 ⊓ perm g X.2)) (by fun_prop) m fun X m => h (⟨X, m⟩, M, n)⟩

theorem typical_reflects (X : Sys Ω) : ∀ᶠ F in typicalFar W, Reflects F Λ R X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  exact (typical_reflects_closure Λ R same (Set.countable_singleton (N, A))).mono fun _ h => h (N, A) (subset_closure rfl)

theorem typical_reflects_prod : ∀ᶠ F in typicalFar W, ∀ s, Reflects F Λ R (S.prod s) := by
  have : SecondCountableTopology Member := TopologicalSpace.secondCountableTopology_induced ..
  choose C c h using fun k => TopologicalSpace.isSeparable_range (f := fun u : Fin k → Member => ((⊤ : Ω.Sub Unit), Stable.prodKer S u S.member))
    (continuous_const.prodMk (Continuous.finset_sup_apply fun _ _ => (perm _).continuous.comp (S.continuous_member.comp (continuous_apply _))))
  filter_upwards [eventually_countable_forall.2 fun k => typical_reflects_closure Λ R same (c k)] with F k s
  obtain ⟨s, rfl⟩ : ∃ l : List Member, l = s := Quot.exists_rep s
  convert k _ _ (h _ ⟨s.get, rfl⟩)
  rw [Stable.sys_prodKer S _ S.on_member]; exact (Fin.prod_univ_fun_getElem s S.sys).symm

end RankTwoForms.Points.Levels
