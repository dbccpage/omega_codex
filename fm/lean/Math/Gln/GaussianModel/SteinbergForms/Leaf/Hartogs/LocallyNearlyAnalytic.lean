import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.VerticalDivisors
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Tate

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Finset
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise MatrixGroups Topology
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {φ ψ : L.Fun} {Y V : Set (Pt n)} {Z : Set G} {v w : Pt n → ℝ≥0} {ι : Type*} {x : Bop K}

theorem _root_.SteinbergForms.Leaf.Special.smul (h : Special Y) (γ : SL(n, ℚ_[ℓ])) : Special (γ • Y) := fun Ω a => by
  classical
  obtain ⟨t, c, k⟩ := h _ (a.smul γ⁻¹)
  refine ⟨t.image (γ • ·), fun z m => ?_, forall_mem_image.2 fun V m => ⟨(k V m).1.smul γ, by simpa [Set.smul_set_inter] using Set.smul_set_mono (a := γ) (k V m).2⟩⟩
  obtain ⟨V, x, y⟩ := c ⟨Set.smul_mem_smul_set m.1, Set.mem_smul_set_iff_inv_smul_mem.1 m.2⟩
  exact ⟨_, mem_image_of_mem _ x, Set.mem_smul_set_iff_inv_smul_mem.2 y⟩

theorem _root_.SteinbergForms.Leaf.Special.biInter {s : Finset ι} {V : ι → Set (Pt n)} (h : ∀ i ∈ s, Special (V i)) : Special (⋂ i ∈ s, V i) := by
  simpa using inf_induction (p := Special) .univ (fun _ h _ => h.inter) h

theorem _root_.SteinbergForms.Leaf.Special.fixes (h : Special Y) (b : Bounded Y) : ∀ᶠ s : Stage in atTop, s.Fixes (· ∈ Y) := by
  obtain ⟨Ω, a, l⟩ := b.exists_affinoid
  obtain ⟨t, c, k⟩ := h Ω a
  rw [show Y = ⋃₀ t from Set.Subset.antisymm (fun z m => c ⟨l m, m⟩) fun z ⟨V, m, y⟩ => ((k V m).2 y).2]
  filter_upwards [t.eventually_all.2 fun V m => (k V m).1.fixes] with s f τ y z e
  exact propext (exists_congr fun V => and_congr_right fun m => (f V m e).to_iff)

variable (L) in
theorem exists_moves (h : Bounded Y) (k : Bounded V) : ∃ t : Finset Γ, ∀ γ, ∀ g ∈ L.window, ∀ z ∈ V, g ∈ L.toG γ • L.window → z ∈ L.toSL γ • Y → γ ∈ t := by
  obtain ⟨C, c, H⟩ := h.exists_isCompact k
  have := L.topGroup
  refine ⟨(L.proper (L.isCompact_window.mul L.isCompact_window.inv) c).toFinset, ?_⟩
  rintro γ _ a _ b ⟨g, x, rfl⟩ ⟨z, y, rfl⟩
  exact (Set.Finite.mem_toFinset _).2 ⟨⟨_, subset_closure a, _, Set.inv_mem_inv.2 (subset_closure x), mul_inv_cancel_right ..⟩, H _ z y b⟩

namespace Fun
section
omit [NeZero n]
theorem IsBoundedByPow.cover {s : Finset ι} {V : ι → Set (Pt n)} (c : ∀ z ∈ Y, ∃ i ∈ s, z ∈ V i ∧ φ.IsBoundedByPow Z (V i) w) : φ.IsBoundedByPow Z Y w := by
  classical
  refine (sup_induction (p := (φ.IsBoundedByPow Z · w)) (s := {i ∈ s | φ.IsBoundedByPow Z (V i) w}) (f := V) .empty (fun _ h _ => h.union) (by simp)).mono (by simp) (fun z m => ?_) (by simp)
  have := c z m; simp; grind
theorem IsBoundedByPow.cover_left {s : Finset ι} {V : ι → Set G} (c : ∀ g ∈ Z, g ∈ L.window → ∃ i ∈ s, g ∈ V i ∧ φ.IsBoundedByPow (V i) Y w) : φ.IsBoundedByPow Z Y w := by
  classical
  refine (sup_induction (p := (φ.IsBoundedByPow · Y w)) (s := {i ∈ s | φ.IsBoundedByPow (V i) Y w}) (f := V) .empty_left (fun _ h _ => h.union_left) (by simp)).mono (fun z m => ?_) le_rfl (by simp)
  have := c z m.1 m.2; simp; grind
theorem IsBoundedByPow.subset (h : φ.IsBoundedByPow Z Y w) (l : V ⊆ Y) : φ.IsBoundedByPow Z V w := h.mono (by simp) l (by simp)
theorem IsBoundedByPow.of_zero {Z'} (h : φ.IsBoundedByPow Z Y 0) (a : Z' ⊆ Z) (l : V ⊆ Y) : φ.IsBoundedByPow Z' V w := h.mono (fun _ m => a m.1) l (by simp)
theorem IsBoundedByPow.tri {χ} (h : (φ - ψ).IsBoundedByPow Z Y w) (k : (ψ - χ).IsBoundedByPow Z Y w) : (φ - χ).IsBoundedByPow Z Y w := by simpa using h.add k
theorem IsBoundedByPow.symm (h : (φ - ψ).IsBoundedByPow Z Y w) : (ψ - φ).IsBoundedByPow Z Y w := by simpa using h.neg
theorem IsBoundedByPow.integral (h : φ.IsBoundedByPow Z Y w) (k : ‖x‖ ≤ 1) : (op x • φ).IsBoundedByPow Z Y w := (h.smul x).mono (by simp) le_rfl fun _ _ => mul_le_of_le_one_left' k
theorem Invariant.integral (h : φ.Invariant Y w) (k : ‖x‖ ≤ 1) : (op x • φ).Invariant Y w := (h.smul x).mono le_rfl fun _ _ => mul_le_of_le_one_left' k

theorem mul_indicator {s : Stage} (h : s.Fixes (· ∈ Y)) (φ : L.Fun) :
    (L.mul (fun _ => Y.indicator 1) φ - φ).IsBoundedByPow .univ Y 0 ∧ (L.mul (fun _ => Y.indicator 1) φ).IsBoundedByPow .univ Yᶜ 0 := by
  have r {Y : Set (Pt n)} (h : s.Fixes (· ∈ Y)) : IsRow s fun (_ : σ) (_ : Unit) => Y.indicator 1 :=
    ⟨.of_forall fun _ _ τ y z e => by have := h e; by_cases m : y ∈ Y <;> simp_all, 1, .of_forall fun _ _ z => by by_cases m : z ∈ Y <;> simp [m]⟩
  have l {Y : Set (Pt n)} (h : s.Fixes (· ∈ Y)) : (L.mul (fun _ => Y.indicator 1) φ).IsBoundedByPow .univ Yᶜ 0 := by
    simpa using (φ.exists_le.choose_spec.subset (Set.subset_univ Yᶜ)).mul (v := 0) (r h) (.of_forall fun _ z (m : z ∉ Y) => by simp [m])
  have k : s.Fixes (· ∈ Yᶜ) := fun _ _ _ e => congrArg Not (h e)
  refine ⟨.symm ?_, l h⟩
  convert compl_compl Y ▸ l k using 1
  rw [sub_eq_iff_eq_add, ← LinearMap.add_apply, ← mul_fun_add (r k) (r h), Pi.add_def, Set.indicator_compl_add_self]; exact congr($(mul_fun_one (L := L)) φ).symm
theorem exists_restrict {s : Stage} (h : s.Fixes (· ∈ Y)) (φ : L.Fun) : ∃ ψ : L.Fun, (ψ - φ).IsBoundedByPow .univ Y 0 ∧ ψ.IsBoundedByPow .univ Yᶜ 0 := ⟨_, φ.mul_indicator h⟩
end

theorem Near.locally (h : φ.Near Y w) : φ.LocallyNear Y w := fun Ω l a => ⟨{Ω}, by simp, by simpa [a] using h.mono l (by simp)⟩

namespace LocallyNear
theorem patch (h : φ.LocallyNear Y w) (l : V ⊆ Y) (a : Affinoid V) : ∀ᶠ U in patches V, φ.Near U w :=
  let ⟨t, c, k⟩ := h V l a
  (eventually_patches (s := t) (V := (V ∩ ·)) (fun _ m => (c m).imp fun _ h => ⟨h.1, m, h.2⟩) fun U m => ⟨a.inter (k U m).1, fun _ => And.left⟩).mono
    fun _ ⟨_, U, m, l⟩ => (k U m).2.mono (fun _ m => (l m).2) (by simp)
theorem of_patch (h : ∀ V ⊆ Y, Affinoid V → ∀ᶠ U in patches V, U ⊆ Y → φ.Near U w) : φ.LocallyNear Y w := fun V l a =>
  (a.exists_patches (h V l a)).imp fun _ h => ⟨h.1, fun U m => let ⟨a, b, c⟩ := h.2 U m; ⟨a, c (b.trans l)⟩⟩

theorem mono (h : φ.LocallyNear Y v) (l : V ⊆ Y) (k : ∀ z ∈ V, v z ≤ w z) : φ.LocallyNear V w :=
  of_patch fun _ m a => (h.patch (m.trans l) a).mono fun _ h l => h.mono le_rfl fun z m => k z (l m)
theorem add (h : φ.LocallyNear Y w) (k : ψ.LocallyNear Y w) : (φ + ψ).LocallyNear Y w := of_patch fun _ l a => ((h.patch l a).and (k.patch l a)).mono fun _ h _ => h.1.add h.2
theorem sum {s : Finset ι} {φ : ι → L.Fun} (h : ∀ i ∈ s, (φ i).LocallyNear Y w) : (∑ i ∈ s, φ i).LocallyNear Y w :=
  sum_induction _ (LocallyNear · Y w) (fun _ _ => add) Near.zero.locally h
theorem congr (h : φ.LocallyNear Y w) (k : (ψ - φ).IsBoundedByPow .univ Y w) : ψ.LocallyNear Y w := by simpa using k.near.locally.add h
theorem only (h : φ.LocallyNear Y w) (m : MeasurableSet Z) : (L.only Z φ).LocallyNear Y w := of_patch fun _ l a => (h.patch l a).mono fun _ h _ => h.only m
theorem integral (h : φ.LocallyNear Y w) (k : ‖x‖ ≤ 1) : (op x • φ).LocallyNear Y w :=
  of_patch fun _ l a => (h.patch l a).mono fun _ h _ => (h.smul x).mono le_rfl fun _ _ => mul_le_of_le_one_left' k
theorem act (h : φ.LocallyNear Y w) (γ) : (L.act γ φ).LocallyNear (L.toSL γ • Y) fun z => w ((L.toSL γ)⁻¹ • z) := fun Ω l a => by
  classical
  obtain ⟨t, c, k⟩ := h _ (Set.subset_smul_set_iff.1 l) (a.smul _)
  exact ⟨t.image (L.toSL γ • ·), fun z m => let ⟨_, x, y⟩ := c (Set.smul_mem_smul_set m); ⟨_, mem_image_of_mem _ x, Set.mem_smul_set_iff_inv_smul_mem.2 y⟩,
    forall_mem_image.2 fun V m => ⟨(k V m).1.smul _, (k V m).2.act γ⟩⟩

theorem cover {s : Finset ι} {V : ι → Set (Pt n)} (c : ∀ z ∈ Y, ∃ i ∈ s, z ∈ V i ∧ Special (V i) ∧ φ.LocallyNear (Y ∩ V i) w) : φ.LocallyNear Y w := fun Ω l a => by
  classical
  refine cover_bind (t := {U ∈ s.image V | Special U ∧ φ.LocallyNear (Y ∩ U) w})
    (fun z m => let ⟨_, x, y, h⟩ := c z (l m); ⟨_, mem_filter.2 ⟨mem_image_of_mem _ x, h⟩, y⟩) fun U m => ?_
  obtain ⟨-, p, h⟩ := mem_filter.1 m
  obtain ⟨t, c, k⟩ := p Ω a
  exact cover_bind c fun W m => (h W ((k W m).2.trans (Set.inter_subset_inter_left _ l)) (k W m).1).imp fun _ h => ⟨fun _ m => h.1 m.2, h.2⟩

theorem near {r R : ℝ≥0} (h : φ.LocallyNear Y fun _ => r) (a : Affinoid Y) (l : r < R) : φ.Near Y fun _ => R := by
  obtain ⟨⟨t, c, k⟩, q, o, l⟩ := And.intro (h Y le_rfl a) (exists_between l)
  obtain ⟨s, _, y, f, C, H⟩ := (L.eventually_level.and <| a.fixes.and <| (t.eventually_all.2 fun V m => (k V m).1.fixes).and <|
    a.glue (V := fun V : t => V) (fun V => (k V V.2).1) (by simpa [Set.subset_def] using c)).exists
  let Λ (V : Set (Pt n)) (i : σ) : Submodule s.1.int (Pt n → Cl) :=
    { carrier := {f | ∃ g, s.Analytic V g ∧ ∀ z ∈ V, ‖f z - g z‖₊ ≤ q ^ σ.N i}
      zero_mem' := ⟨_, .const (zero_mem _), by simp⟩
      add_mem' := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, a.add b, fun z m => by simpa [add_sub_add_comm] using nn_add_le (h z m) (k z m)⟩
      smul_mem' := fun c f ⟨g, a, h⟩ => ⟨_, (Stage.Analytic.const c.2.1).mul a, fun z m => show ‖c * f z - c * g z‖₊ ≤ _ by
        rw [← mul_sub, nnnorm_mul]; exact mul_le_of_le_one_of_le c.2.2 (h z m)⟩ }
  have M (V) (m : V ∈ t) : φ ∈ L.span s (Λ V ·) := by
    obtain ⟨χ, A, B⟩ := (k V m).2
    rw [← sub_add_cancel φ χ]
    refine add_mem (span_mono (fun _ => .of_forall fun i f h _ _ => ?_) (B.mem_span (f V m) (fun _ _ _ e => by classical simp only [Set.indicator_apply, f V m e]) (tsub_pos_of_lt o)))
      (span_mono (A := fun _ => {f | s.Analytic V f}) (B := (Λ V ·)) (fun _ => .of_forall fun i f h _ _ => ⟨f, h, by simp⟩) (A.mem_span (f V m)))
    exact ⟨_, .const (zero_mem _), by simpa [add_tsub_cancel_of_le o.le] using h⟩
  replace M : φ ∈ L.span s fun i => (t.inf (Λ · i) : Submodule ..) := by
    clear H f c k
    induction t using Finset.cons_induction with
    | empty => exact mem_span_univ φ ‹_›
    | cons V t _ I =>
      rw [forall_mem_cons] at M; simp only [inf_cons, inf_comm (Λ V _)]
      exact mem_span_inf (I M.2) M.1 ⟨q, o.pos, .of_forall fun _ f _ h => ⟨_, .const (zero_mem _), by simp [h]⟩⟩
  have N : ∀ᶠ i in σ.𝒰, C * q ^ σ.N i ≤ R ^ σ.N i := σ.tendsto_N.eventually (p := fun N => C * q ^ N ≤ R ^ N) <|
    (((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one l.pos).2 l)).const_mul C).eventually_le_const (u := 1) (by simp)).mono fun N h => by
      rwa [div_pow, ← mul_div_assoc, div_le_one (pow_pos l.pos _)] at h
  obtain ⟨χ, A, ψ, B, rfl⟩ := AddSubgroup.mem_sup.1 <| span_le_sup (B := fun _ => {f | s.Analytic Y f}) (A' := fun i => {f | ∀ z ∈ Y, ‖f z‖₊ ≤ R ^ σ.N i})
    (fun D => ⟨max D R, N.mono fun i N f m _ b => by
      obtain ⟨g, A, B⟩ := H f _ (pow_pos o.pos (σ.N i)) fun V => Exists.imp (fun g h => ⟨h.1.subset fun _ => And.right, fun z m => h.2 z m.2⟩) (inf_le (f := (Λ · i)) V.2 m)
      refine ⟨Y.indicator g, A.congr fun _ m => by simp [m], A.indicator_mem y, fun z => ?_, fun z m => by simpa [m] using (B z m).trans N⟩
      by_cases m : z ∈ Y; swap; · simp [m]
      rw [Set.indicator_of_mem m]; exact (nn_le_iff (by grw [B z m, N, ← le_max_right D R])).1 (by grw [b, ← le_max_left D R])⟩) M
  exact ⟨χ, ⟨s, A⟩, by simpa using le_of_mem_span B⟩
end LocallyNear

end Fun
end SteinbergForms.Leaf.Setting
