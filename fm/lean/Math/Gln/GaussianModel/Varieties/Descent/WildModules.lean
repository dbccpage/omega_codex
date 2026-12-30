import Gln.GaussianModel.Varieties.Descent.Spins
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open GaussianFoundations (Site)
variable {F F' R α : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {γ' : Germs F' R}
  {K : Smoother R S} {v w : Window R S γ.n} (A : Arm γ K v) {H : Set Site} {g h : Sym} {X : Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)}
local notation "𝕌" => UltraPower R γ.filter

variable (γ) in
def Extension.all : Extension γ γ.all := ⟨.id _, id, rfl, fun _ => rfl⟩
variable (γ) in
def Extension.refl : Extension γ γ := ⟨.id _, id, rfl, fun _ => rfl⟩

namespace Arm
def plain (E : Extension γ γ') (sub : v.sites ⊆ H) (g : Sym) : Slot A E :=
  ⟨g, g '' H, E.copy g, ⟨map_one (E.copy g), fun _ _ => map_mul (E.copy g) ..⟩, fun _ => rfl, fun _ l => Set.image_union .. ▸ E.lies_copy g (l.mono (Set.union_subset_union_left _ sub))⟩

variable (w) (φ : α → UltraPower R γ.filter)

abbrev goal (V : Problem S α Unit) := meet (w.mark γ.filter) φ V ⊓ A.tail w K.centre
abbrev goal₂ (h : Sym) (W : Problem (S.prod S) α Unit) := meet (mark₂ (w.mark γ.filter) (h • w.mark γ.filter ·)) φ W ⊓ (A.tail w K.centre ⊓ h • A.tail w K.centre)

variable (H X) in
structure Fits : Prop where
  subset : v.sites ⊆ H
  disjoint : Disjoint H (.range A.frame)
  finite : Module.Finite 𝕌 X
  lies : Lies H X
  keeps : A.ring ≤ keeping X
  exact (a : ℤ) : 1 ≤ a → a + S.width < K.high → (v.var γ.filter).Exact X a
end Arm

theorem along_meet {N N' : Type} [OpField N] [OpField N'] (j : N →+* N') (mark : S.Mark → Submodule N N) [∀ c, Module.Finite N (mark c)] (φ : α → N) (V) :
    along j (meet mark φ V) = meet (along j <| mark ·) (j <| φ ·) V := (along_iInf ..).trans (iInf_congr fun _ => along_pre)

variable {A} [Nonempty S.ι]

theorem Arm.Ends.lies_tail (e : A.Ends w) : Lies (zone A.frame {0, 2, 3, 4}) (A.tail w K.centre) := by
  obtain ⟨f, g, c, eq⟩ := e.exists_core
  rw [eq _ (by grind only [Smoother.high, Smoother.centre, Set.mem_Icc])]
  exact (lies_inf (lies_inf (lies_span (e.lies (c.link.2.1 (.inr ⟨_, rfl⟩)))) (lies_span (e.lies (c.link.2.2 (.inr ⟨_, rfl⟩)))))
    (lies_iInf fun r => lies_pre lies_bot (e.lies (c.link.right r)))).mono zone_mono

theorem Arm.Ends.lies_mark (e : A.Ends w) (c) {z} (l : {3} ⊆ z := by decide) : Lies (zone A.frame z) (w.mark γ.filter c) := ((w.lies_mark _).apply c).mono (e.sites ▸ zone_mono l)

namespace Arm.Ends
variable [RamanujanBound.IsHard (lin R)] [AlgClosed R] (e : A.Ends w) {M : Set S.Mark} (r : w.Rational (w.a · + (K.centre : ℤ)) M) (uses : ∀ j, dual j ∈ M)
include e r uses

theorem goal_good {V : Problem S F Unit} (c : V.Countable) (l : V.LiesOn (zone A.frame {4})) (mem : ∀ c ∈ V, c.1 ∈ M) : letI Y := A.goal w γ.emb V
    IsRat γ.emb.toOpHom Y ∧ Lies (zone A.frame {0, 2, 3, 4}) Y ∧ Y ≤ (A.m.var _).deg K.centre := by
  refine ⟨?_, lies_inf (lies_meet c (e.lies_mark ·) fun c m a => (l c m a).mono zone_mono) e.lies_tail, fun _ m => m.2.1.1⟩
  have := (isRat_meet r.1 ((w.lies_deg _).apply _) l (e.sites ▸ zone_disjoint) fun c m => r.2 _ (mem c m)).inf (e.isRat_tail r uses)
  rwa [inf_assoc, ← w.deg_eq (e.len ▸ K.centre_mem), inf_of_le_right (b := A.goal w γ.emb V) fun _ m => m.2.1.2] at this

theorem goal₂_good (d : Disjoint (.range A.frame) (h '' .range A.frame)) {W : Problem (S.prod S) F Unit} (c : W.Countable) (l : W.LiesOn (zone A.frame {4} ∪ h '' zone A.frame {4}))
    (mem : ∀ c ∈ W, (c.1 <| .inl ·) ∈ M ∧ (c.1 <| .inr ·) ∈ M) : letI Y := A.goal₂ w γ.emb h W
    IsRat γ.emb.toOpHom Y ∧ Lies (zone A.frame {0, 2, 3, 4} ∪ h '' zone A.frame {0, 2, 3, 4}) Y ∧ Y ≤ (A.m.var _).deg K.centre ⊓ h • (A.m.var _).deg K.centre := by
  have le : A.tail w K.centre ≤ (A.m.var _).deg K.centre := fun _ m => m.1.1
  refine ⟨?_, lies_inf (lies_meet c (fun _ => lies_sup (.mono (e.lies_mark _) Set.subset_union_left) (.mono (.image (e.lies_mark _) h) Set.subset_union_right))
    fun c m a => (l c m a).mono (Set.union_subset_union zone_mono (Set.image_mono zone_mono))) (lies_inf (e.lies_tail.mono Set.subset_union_left)
      ((e.lies_tail.image h).mono Set.subset_union_right)), fun _ m => ⟨le m.2.1, mem_copy.2 (le (mem_copy.1 m.2.2))⟩⟩
  have := (A.plain (.refl γ) subset_rfl 1).isRat_pair (A.plain (.refl γ) subset_rfl h) e r
    (fun Y k => (Ideal.map_id Y).symm.subst k) (by simpa [plain] using d) uses (liesOn_smul l 1 (by simp [plain])) mem
  rw [meet_map] at this
  have f g Y : along ((Extension.refl γ).copy g) Y = g • Y := rfl
  simpa only [goal₂, meet, mark₂, Slot.marks, f, plain, one_smul] using this
end Arm.Ends

namespace Arm.Fits
variable (f : A.Fits H X)
include f

abbrev slot := A.plain (.all γ) f.subset

theorem compatible : Compatible fun _ : Unit => f.slot 1 :=
  ⟨Subsingleton.pairwise, Subsingleton.pairwise, fun _ _ => Set.disjoint_image_of_injective (Equiv.injective _) f.disjoint⟩

theorem good (g) : (f.slot g).Good (g • X) := have := f.finite
  ⟨inferInstanceAs (Module.Finite _ (along ((Extension.all γ).copy g) X)), (f.lies.image g).mono (Set.disjoint_image_of_injective g.injective f.disjoint).subset_compl_right,
    fun m => keeps_along ((Extension.all γ).copy g) (f.keeps m),
    fun a x y => (f.exact a x y).along v.valid (fun j => f.keeps (le_sup_left (α := Subring _) (v.ops_subset (.inl ⟨j, rfl⟩)))) ((Extension.all γ).copy g)⟩

omit [Nonempty S.ι] in
theorem main_eq : (f.slot g).main = g • ((v.var γ.filter).deg K.centre ⊓ kernel A.g) := by simp only [kernel, copy_inf, copy_span, copy_iInf, copy_pre, copy_bot]; rfl

theorem head_eq {Y} (l : Y ≤ (A.m.var γ.filter).deg K.centre) : X ⊓ ((v.var γ.filter).deg K.centre ⊓ kernel A.g ⊓ Y) = X ⊓ A.head ⊓ Y := by
  obtain ⟨a, b⟩ := A.smooths.between (A.v_L ▸ K.centre_mem) (A.m_L ▸ K.centre_mem)
  have left : IsModule (fun _ : Unit => v.var γ.filter) X H :=
    ⟨⟨fun _ => v.valid, Subsingleton.pairwise⟩, f.finite, f.lies, fun _ o m => ⟨(v.lies_ops o m).mono f.subset, f.keeps (A.first_le (A.smooths.link.2.1 m))⟩⟩
  have right : IsModule (fun _ : Unit => A.m.var γ.filter) ⊤ Hᶜ := ⟨⟨fun _ => A.m.valid, Subsingleton.pairwise⟩, inferInstance, lies_top,
    fun _ o m => ⟨(A.m.lies_ops o m).mono (A.m_sites ▸ zone_subset.trans f.disjoint.subset_compl_left), fun _ => id⟩⟩
  have := Joined.le_img (e := id) ⟨left, right, fun _ => A.smooths.link, Subsingleton.pairwise, by simp, fun _ => ⟨A.first_le.trans f.keeps, fun _ _ _ => id⟩⟩
    (left.regular (lo := 1) (hi := fun _ => K.high) fun _ a x y => f.exact a x (by simp at y; omega))
    (right.regular (lo := 1) (hi := fun _ => K.high) fun _ _ (a : 1 ≤ _) b => A.m.exact_top A.free (by simp [A.m_a]) (by omega) (by simp [A.m_L, Smoother.len] at b ⊢; omega))
    () (x := fun _ => K.centre) (y := fun _ => K.centre) (by simp [Pi.le_def]; grind only [Smoother.high, Smoother.centre]) (by simp [Pi.le_def]; grind only [Smoother.high, Smoother.centre])
  simp only [inf_top_eq, degs, iInf_const] at this
  refine le_antisymm (fun x m => ⟨⟨m.1, m.2.1.1, ?_⟩, m.2.2⟩) fun x m => ⟨m.1.1, ⟨m.1.2.1, a ⟨⟨m.1.2.1, l m.2⟩, m.1.2.2⟩⟩, m.2⟩
  rw [← (A.m.valid.projects _).mul (l m.2.2), ← (v.valid.projects _).mul m.2.1.1, mul_assoc]
  exact this.trans (c := pre _ _) (iSup_le fun k => img_le.2 fun y _ => mem_pre.2 (mul_assoc y .. ▸ Ideal.mul_mem_left _ y (b k).2)) ⟨⟨m.1, m.2.1.2⟩, m.2.1.1, l m.2.2⟩

theorem success_eq : g • X ⊓ (f.slot g).success w = g • (X ⊓ A.head) ⊓ g • A.tail w K.centre := by
  rw [← copy_inf, ← f.head_eq (inf_le_left.trans inf_le_left), copy_inf, copy_inf, ← f.main_eq]; rfl

variable [RamanujanBound.IsHard (lin R)] [AlgClosed R] {Z : RamanujanBound.Variety Qbar} [Embedded Z S] {a₀ b : ℕ}

variable (Z) in
theorem exists_class : ∃ x, HasClass γ.all Z (K.a + K.centre) dual ((f.slot 1).data ((1 : Sym) • X)) x := by
  have := (f.good 1).finite
  simpa only [inf_top_eq] using f.compatible.exists_class Z (f.good 1) (Y := ⊤) (o := 1) ⟨trivial, by simp⟩ (lying _ _).one_mem (one_mem _) fun j =>
    ⟨_, inferInstanceAs (Module.Finite (UltraPower R γ.all.filter) ((f.slot 1).data _ j)), Ideal.map_id _⟩

variable (e : A.Ends w) (deg : (w.a · + (K.centre : ℤ)) = fun _ => (b : ℝ)) {x : Λ Z γ.all} (c : HasClass γ.all Z (K.a + K.centre) dual ((f.slot 1).data ((1 : Sym) • X)) x)
include e deg c

theorem dim {V t} (k : Meets V a₀ b Z t) (le : K.a + K.centre ≤ a₀) (l : Problem.LiesOn V (zone A.frame {4})) : w.C * rdim 𝕌 ↥(X ⊓ A.head ⊓ A.goal w id V) = Λ.dot x t := by
  have := (f.good 1).finite
  rw [← f.compatible.dim e deg (f.good 1).lies (c.mono le) k l]
  refine congrArg (fun X : Submodule 𝕌 𝕌 => _ * rdim 𝕌 X) ((inf_left_comm ..).trans (.trans (congrArg₂ _ ?_ ?_) (inf_left_comm ..)))
  · rw [meet_map]; exact iInf_congr fun _ => congrArg₂ pre (one_smul Sym _).symm (one_smul Sym _).symm
  · rw [f.success_eq, one_smul, one_smul]

theorem dim₂ {W t} (k : Meets W a₀ b (Z.prod Z) t) (l : Problem.LiesOn W (zone A.frame {4} ∪ h '' zone A.frame {4})) (d : Disjoint (H ∪ .range A.frame) (h '' (H ∪ .range A.frame)))
    (box : ∀ {m m' x x'}, m ⫫ m' → HasClass γ.all Z (K.a + K.centre) dual m x → HasClass γ.all Z (K.a + K.centre) dual m' x' → HasClass γ.all (Z.prod Z) a₀ dual₂ (Sum.elim m m') (Λ.box x x')) :
    w.C ^ 2 * rdim 𝕌 ↥(X ⊓ A.head ⊓ h • (X ⊓ A.head) ⊓ A.goal₂ w id h W) = Λ.dot (Λ.box x x) t := by
  have := (f.good · |>.finite)
  replace d : Disjoint (f.slot 1).sites (f.slot h).sites := by simpa only [Slot.sites, plain, Set.image_union, Equiv.Perm.coe_one, Set.image_id] using d
  have ring g {a} (m : a ∈ A.ring) := (f.slot g).lies subset_rfl (A.ring_lies m)
  have two : Compatible (f.slot <| ![1, h] ·) := by
    have p : Pairwise fun i j => Disjoint (f.slot (![1, h] i)).sites (f.slot (![1, h] j)).sites := by
      intro i j n; fin_cases i <;> fin_cases j; exacts [absurd rfl n, d, d.symm, absurd rfl n]
    refine ⟨fun _ _ n _ a _ b => commute_lies (ring _ a) (ring _ b) (p n), fun _ _ n => (p n).mono le_sup_right le_sup_right, fun i j => ?_⟩
    obtain rfl | n := eq_or_ne i j
    exacts [Set.disjoint_image_of_injective (Equiv.injective _) f.disjoint, (p n).mono le_sup_left le_sup_right]
  have lies g := (f.slot g).lies_data ((f.lies.image g).mono Set.subset_union_left) (Set.union_subset_union_right _ (Set.image_mono zone_subset))
  have copy : h • Slot.data (E := .all γ) ((1 : Sym) • X) (f.slot 1) = Slot.data (E := .all γ) (h • X) (f.slot h) := funext fun j => by
    cases j <;> simp only [Pi.smul_apply, Slot.data, Slot.head, f.main_eq, ← Slot.along_deg _ A.m_sites, Extension.along_copy, show ∀ g, (f.slot g).g = g from fun _ => rfl, one_smul, copy_inf]
  have eq := two.dim₂ e deg (X := (![1, h] · • X)) (fun i => (f.lies.image _).mono (two.home_subset_compl_frames i)) (box ((lies 1).apart (lies h) d) c (copy ▸ c.smul h)) k
    (liesOn_smul l 1 (by rintro _ ⟨s, m | m, rfl⟩; exacts [Set.mem_iUnion_of_mem 0 ⟨s, m, rfl⟩, Set.mem_iUnion_of_mem 1 m]))
  refine .trans (congrArg (fun X : Submodule 𝕌 𝕌 => _ * rdim 𝕌 X) ((inf_left_comm ..).trans (.trans (congrArg₂ _ ?_ ?_) (inf_left_comm ..)))) eq
  · rw [meet_map]; exact iInf_congr fun _ => congrArg₂ pre (congrArg (· ⊔ _) (one_smul Sym _).symm) (one_smul Sym _).symm
  · exact (inf_inf_inf_comm ..).trans (.trans (congrArg₂ _ ((f.success_eq (g := 1)).trans (by rw [one_smul, one_smul])).symm f.success_eq.symm) (inf_inf_inf_comm ..))
end Arm.Fits
end GaussianVarieties.Descent
