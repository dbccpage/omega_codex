import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.LocallyNearlyAnalytic
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.CompactMonodromyBumps
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Finset
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise MatrixGroups Topology
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {φ χ : L.Fun} {Ω : Set (Pt n)} {u v ρ ρ' : Pt n → ℝ≥0}

theorem _root_.SteinbergForms.Leaf.Vertical.comp_smul (h : Vertical v) (γ : SL(n, ℚ_[ℓ])) : Vertical fun z => v (γ • z) := fun Y y => by
  classical
  obtain ⟨s, a, b, A, B, c, p, h⟩ := h _ (y.smul γ)
  obtain ⟨t, T⟩ := s.exists_comp γ.1 1
  have {w} : s.Nef (γ • Y) w → t.Nef Y fun z => w (γ • z) := fun ⟨t, a, e⟩ => ⟨t.image fun f z => f (γ • z), forall_mem_image.2 fun f m => by
    simpa [← Shtuka.sl_smul] using T _ f (a f m), fun z m => by simp [e _ (Set.smul_mem_smul_set m), Function.comp_def]⟩
  exact ⟨t, _, _, this A, this B, c, p, fun z m => h _ (Set.smul_mem_smul_set m)⟩

omit [NeZero n] in
variable (L) in
theorem exists_choice : ∃ Z : Finset Γ → Γ → Set G, (∀ P γ, MeasurableSet (Z P γ) ∧ Z P γ ⊆ L.toG γ • L.window) ∧
    (∀ P g, (∃ γ ∈ P, g ∈ L.toG γ • L.window) → ∃ γ ∈ P, g ∈ Z P γ) ∧
    ∀ P Q γ δ η g, L.toG η * g ∈ Z P γ → g ∈ Z Q δ → η * δ ∈ P → η⁻¹ * γ ∈ Q → γ = η * δ := by
  classical
  have := L.topGroup; have := L.t2; have := L.second; have := L.borel
  obtain ⟨e, m, i⟩ : ∃ e : G → ℝ, Measurable e ∧ Function.Injective e :=
    let ⟨_, m, i⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated G
    let ⟨_, h⟩ := exists_measurableEmbedding_real (ℕ → Bool); ⟨_, h.measurable.comp m, h.injective.comp i⟩
  refine ⟨fun P γ => {g | (L.toG γ)⁻¹ * g ∈ L.window ∧ ∀ δ ∈ P, (L.toG δ)⁻¹ * g ∈ L.window → e ((L.toG γ)⁻¹ * g) ≤ e ((L.toG δ)⁻¹ * g)},
    fun P γ => ⟨measurableSet_setOfPred.2 ?_, fun _ h => Set.mem_smul_set_iff_inv_smul_mem.2 h.1⟩, fun P g h => ?_, fun P Q γ δ η g a b x y => L.injective ?_⟩
  · have := L.countableLattice; have := L.isOpen_window.measurableSet.mem
    exact (this.comp (by fun_prop)).and (.forall fun _ => measurable_const.imp ((this.comp (by fun_prop)).imp (.le' (by fun_prop) (by fun_prop))))
  · simpa [and_assoc] using exists_min_image {γ ∈ P | (L.toG γ)⁻¹ * g ∈ L.window} (fun γ => e ((L.toG γ)⁻¹ * g))
      (by simpa [Finset.Nonempty, Set.mem_smul_set_iff_inv_smul_mem] using h)
  · refine inv_injective (mul_right_cancel (i ((a.2 _ x (by simpa [mul_assoc] using b.1)).antisymm ?_)))
    simpa [mul_assoc] using b.2 _ y (by simpa [mul_assoc] using a.1)

omit [NeZero n] in
theorem Fun.exists_join {ι : Type} {s : Finset ι} {V : ι → Set (Pt n)} (f : ∀ i ∈ s, ∃ t : Stage, t.Fixes (· ∈ V i)) (d : ∀ i j, ∀ z ∈ V i, z ∈ V j → i = j)
    (φ : ι → L.Fun) : ∃ ψ : L.Fun, ∀ i ∈ s, (ψ - φ i).IsBoundedByPow .univ (V i) 0 := by
  classical
  choose! ψ a b using fun i m => (φ i).exists_restrict (f i m).choose_spec
  refine ⟨∑ i ∈ s, ψ i, fun i m => ?_⟩
  rw [← sum_erase_add _ _ m, add_sub_assoc]
  exact (IsBoundedByPow.sum fun j k => (b j (mem_of_mem_erase k)).subset fun z x y => ne_of_mem_erase k (d j i z y x)).add (a i m)

theorem exists_step (sp : Special Ω) (bd : Bounded Ω) (hu : IsBump u) (hv : Vertical v) (part : ∀ z, v z = 1 ∨ v z = u z) (sub : {z | 1 < v z} ⊆ Ω)
    (cov : ∀ g z, 1 < u z → ∃ γ, g ∈ L.toG γ • L.window ∧ z ∈ L.toSL γ • {z | 1 < v z}) (same : ∀ z, u z = 1 → ρ' z = ρ z)
    (inv : ∀ γ : SL(n, ℚ_[ℓ]), ∀ z ∈ Ω, z ∈ γ • Ω → ρ (γ⁻¹ • z) = ρ z ∧ ρ' (γ⁻¹ • z) = ρ' z) (I : φ.Invariant Ω ρ) (A : φ.LocallyNear Ω ρ)
    (C : (χ - φ).IsBoundedByPow .univ Ω ρ) (B : χ.LocallyNear {z ∈ Ω | u z ≤ v z} ρ') : ∃ ψ : L.Fun, (ψ - φ).IsBoundedByPow .univ Ω ρ ∧ ψ.Invariant Ω ρ' ∧ ψ.LocallyNear Ω ρ' := by
  classical
  obtain ⟨⟨t, T⟩, Z, M, E, U⟩ := And.intro (L.exists_moves (bd.subset sub) bd) L.exists_choice
  obtain ⟨p, P⟩ : ∃ p : Pt n → Finset Γ, ∀ z γ, γ ∈ p z ↔ γ ∈ t ∧ 1 < v ((L.toSL γ)⁻¹ • z) := ⟨fun _ => t.filter _, fun _ _ => mem_filter⟩
  have pt (z) : p z ∈ t.powerset := mem_powerset.2 fun γ m => ((P ..).1 m).1
  have vu (γ : SL(n, ℚ_[ℓ])) (z) : v (γ • z) = 1 ∨ v (γ • z) = u z := hu.inv γ z ▸ part _
  have u1 (z) : 1 ≤ u z := hu.one_le z
  have pΩ {z γ} (m : γ ∈ p z) : z ∈ L.toSL γ • Ω := Set.mem_smul_set_iff_inv_smul_mem.2 (sub ((P ..).1 m).2)
  have T' {γ g z} (a : g ∈ L.window) (b : z ∈ Ω) (c : g ∈ L.toG γ • L.window) (d : 1 < v ((L.toSL γ)⁻¹ • z)) : γ ∈ p z :=
    (P ..).2 ⟨T γ g a z b c (Set.mem_smul_set_iff_inv_smul_mem.2 d), d⟩
  replace E {g z} (a : g ∈ L.window) (b : z ∈ Ω) (o : 1 < u z) := E (p z) g <| (cov g z o).imp fun γ h => ⟨T' a b h.1 (Set.mem_smul_set_iff_inv_smul_mem.1 h.2), h.1⟩
  have p0 {z} (b : z ∈ Ω) : p z = ∅ ↔ u z = 1 := ⟨fun e => (u1 z).eq_of_not_lt' fun o => by simpa [e] using E L.nonempty_window.some_mem b o,
    fun e => eq_empty_of_forall_notMem fun γ m => ((P ..).1 m).2.ne' (by simpa [e] using vu (L.toSL γ)⁻¹ z)⟩
  let S (P : Finset Γ) := ∑ γ ∈ P, L.only (Z P γ) (L.act γ χ)
  have s {P γ} (m : γ ∈ P) : (S P - L.act γ χ).IsBoundedByPow (Z P γ) .univ 0 := (Fun.le_only (Z := .univ) (M P γ).1).1 (by
    have this (δ) := LinearMap.congr_fun (L.only_inter (M P γ).1 (M P δ).1).symm
    simp only [Module.End.mul_apply] at this; simp only [S, map_sub, map_sum, this]
    rw [sum_eq_single_of_mem γ m fun δ k n => Fun.IsBoundedByPow.eq_zero <| (Fun.le_only ((M ..).1.inter (M ..).1)).2 <| Fun.IsBoundedByPow.empty_left.of_zero (fun g h => n <| by
      simpa using U P P δ γ 1 g (by simpa using h.2.2) h.2.1 (by simpa) (by simpa)) le_rfl]
    simpa using Fun.IsBoundedByPow.zero) |>.of_zero (by simp) le_rfl
  have near {z} (b : z ∈ Ω) (o : 1 < u z) : (S (p z) - φ).IsBoundedByPow .univ (Ω ∩ ⋂ γ ∈ p z, L.toSL γ • Ω) ρ := .cover_left fun g _ a => (E a b o).imp fun γ ⟨m, k⟩ => ⟨m, k, by
    have l : Ω ∩ ⋂ γ ∈ p z, L.toSL γ • Ω ⊆ Ω ∩ L.toSL γ • Ω := Set.inter_subset_inter_right _ (Set.iInter₂_subset γ m)
    exact ((s m).of_zero le_rfl le_top).tri <| (map_sub (L.act γ) .. ▸ (C.act γ).mono (by simp) (fun _ m => (l m).2) fun z m => (inv _ z m.1 (l m).2).1.le).tri
      ((I γ).mono (fun _ m => (M ..).2 m.1) l (by simp))⟩
  obtain ⟨ψ, J⟩ := Fun.exists_join (s := t.powerset) (V := fun P => {z ∈ Ω | p z = P}) (fun Q _ => by
    obtain ⟨s, a, b⟩ := ((sp.fixes bd).and (t.eventually_all.2 fun γ _ => (sp.inter ((hv.comp_smul (L.toSL γ)⁻¹).special .one)).fixes (bd.subset fun _ => And.left))).exists
    refine ⟨s, fun _ y z e => propext ((and_congr_right fun m => ?_).trans (and_congr_left' (a e).to_iff))⟩
    rw [show p z = p y from Finset.ext fun γ => by rw [P, P]; exact and_congr_right fun k => by simpa [m, (a e).to_iff.1 m] using congrArg Not (b γ k e)])
    (fun _ _ _ a b => a.2.symm.trans b.2) fun P => if P = ∅ then φ else S P
  have J0 : (ψ - φ).IsBoundedByPow .univ {z ∈ Ω | u z = 1} 0 := by simpa using (J ∅ (by simp)).subset (V := {z ∈ Ω | u z = 1}) fun z m => ⟨m.1, (p0 m.1).2 m.2⟩
  replace J {z} (b : z ∈ Ω) (o : 1 < u z) : (ψ - S (p z)).IsBoundedByPow .univ {y ∈ Ω | p y = p z} 0 := by simpa [p0 b, o.ne'] using J _ (pt z)
  have D : (ψ - φ).IsBoundedByPow .univ Ω ρ := .cover (V := fun P => {z ∈ Ω | p z = P}) fun z b => ⟨_, pt z, ⟨b, rfl⟩, by
    obtain o | o := (u1 z).eq_or_lt'; · exact J0.of_zero le_rfl fun y m => ⟨m.1, (p0 m.1).1 (m.2.trans ((p0 b).2 o))⟩
    exact ((J b o).of_zero le_rfl le_rfl).tri ((near b o).subset fun y m => ⟨m.1, Set.mem_iInter₂.2 fun _ k => pΩ (m.2 ▸ k)⟩)⟩
  refine ⟨ψ, D, fun η => ?_, ?_⟩
  · refine .cover (s := t.powerset ×ˢ t.powerset) (V := fun P => {z ∈ Ω | p z = P.1} ∩ L.toSL η • {z ∈ Ω | p z = P.2}) ?_
    rintro _ ⟨b, z, c, rfl⟩; refine ⟨(_, _), mk_mem_product (pt (L.toSL η • z)) (pt z), ⟨⟨b, rfl⟩, z, ⟨c, rfl⟩, rfl⟩, ?_⟩
    obtain o | o := (u1 z).eq_or_lt'
    · have l {y} (m : y ∈ L.toSL η • {y ∈ Ω | p y = p z}) : y ∈ L.toSL η • Ω := Set.smul_set_mono (fun _ => And.left) m
      have := ((map_sub (L.act η) .. ▸ (D.act η).mono (by simp) Set.inter_subset_right fun z m => (inv _ z m.1 m.2).1.le).tri (I η)).tri
        (D.symm.mono le_top Set.inter_subset_left (by simp))
      exact this.mono (by simp) (fun y m => ⟨m.1.1, l m.2⟩) fun y m => (same y ((p0 m.1.1).1 (m.1.2.trans ((p0 b).2 ((hu.inv ..).trans o))))).ge
    have o' := o.trans_eq (hu.inv (L.toSL η) z).symm
    refine .cover_left (s := p (L.toSL η • z) ×ˢ p z) (V := fun γ => Z (p (L.toSL η • z)) γ.1 ∩ L.toG η • (Z (p z) γ.2 ∩ L.window)) ?_
    rintro _ ⟨g, y, rfl⟩ x
    obtain ⟨⟨γ, i, X⟩, δ, j, Y⟩ := And.intro (E x b o') (E y c o)
    refine ⟨(γ, δ), mk_mem_product i j, ⟨X, g, ⟨Y, y⟩, rfl⟩, ?_⟩
    obtain rfl := U _ _ _ _ _ _ X Y (T' x b (by simpa only [map_mul, mul_smul] using Set.smul_mem_smul_set ((M ..).2 Y)) (by simpa [mul_smul] using ((P ..).1 j).2))
      (T' y c (by simpa [mul_smul, Set.mem_inv_smul_set_iff] using (M ..).2 X) (by simpa [mul_smul] using ((P ..).1 i).2))
    have K {z γ} (b : z ∈ Ω) (o : 1 < u z) (m : γ ∈ p z) : (ψ - L.act γ χ).IsBoundedByPow (Z (p z) γ) {y ∈ Ω | p y = p z} 0 := ((J b o).of_zero le_top le_rfl).tri ((s m).subset le_top)
    refine ((map_sub (L.act η) .. ▸ Fun.IsBoundedByPow.of_zero ((K c o j).act η) (Set.inter_subset_right.trans (Set.smul_set_mono Set.inter_subset_left)) Set.inter_subset_right).tri ?_).tri
      ((K b o' i).symm.of_zero Set.inter_subset_left Set.inter_subset_left)
    have := L.topGroup; have := L.borel
    have W := (L.isOpen_window.smul (L.toG η)).measurableSet
    refine ((Fun.le_only (Z := .univ) W).1 ?_).of_zero (fun _ m => ⟨trivial, Set.smul_set_mono Set.inter_subset_right m.2⟩) le_rfl
    rw [map_sub]; simp only [← Module.End.mul_apply, act_mul, ← mul_assoc, ← only_inter W W]; simpa using Fun.IsBoundedByPow.zero
  refine .cover (s := t.powerset) (V := fun P => (⋂ γ ∈ P, L.toSL γ • Ω) ∩ (if P = ∅ then {z | u z ≤ 1} else .univ) ∩
    ⋂ γ ∈ t, if γ ∈ P then {z | u z ≤ v ((L.toSL γ)⁻¹ • z)} else {z | v ((L.toSL γ)⁻¹ • z) ≤ 1}) fun z b => ⟨_, pt z, ?_, ?_, ?_⟩
  · refine ⟨⟨Set.mem_iInter₂.2 fun _ => pΩ, by simp +contextual [p0 b]⟩, Set.mem_iInter₂.2 fun γ m => ?_⟩
    simp only [P, m, true_and]; split_ifs with h; exacts [((vu ..).resolve_left h.ne').ge, not_lt.1 h]
  · exact ((Special.biInter fun _ _ => sp.smul _).inter (by split; exacts [hu.1.special .one, .univ])).inter <|
      .biInter fun _ _ => by split; exacts [hu.1.special (hv.comp_smul _), (hv.comp_smul _).special .one]
  obtain o | o := (u1 z).eq_or_lt'
  · exact (A.congr D).mono Set.inter_subset_left fun y m => (same y ((u1 y).antisymm' (by simpa [p0 b, o] using m.2.1.2))).ge
  refine .congr (φ := S (p z)) (.sum fun γ m => .only ((B.act γ).mono (fun y k => Set.mem_smul_set_iff_inv_smul_mem.2
    ⟨Set.mem_smul_set_iff_inv_smul_mem.1 (Set.mem_iInter₂.1 k.2.1.1 γ m), by simpa [m, hu.inv] using Set.mem_iInter₂.1 k.2.2 γ ((P ..).1 m).1⟩)
    fun y k => (inv _ y k.1 (Set.mem_iInter₂.1 k.2.1.1 γ m)).2.le) (M ..).1) ?_
  refine (((J b o).of_zero le_rfl le_rfl).union (((D.subset Set.inter_subset_left).tri (near b o).symm).mono (V := _ ∩ {y | u y = 1}) le_top Set.inter_subset_left
    fun y m => (same y m.2).ge)).subset fun y m => (u1 y).lt_or_eq'.imp (fun l => ⟨m.1, Finset.ext fun γ => ?_⟩) fun e => ⟨⟨m.1, m.2.1.1⟩, e⟩
  by_cases k : γ ∈ t; swap; · simp [P, k]
  have := Set.mem_iInter₂.1 m.2.2 γ k
  split_ifs at this with h; exacts [iff_of_true ((P ..).2 ⟨k, l.trans_le this⟩) h, iff_of_false (fun a => ((P ..).1 a).2.not_ge this) h]

end SteinbergForms.Leaf.Setting
