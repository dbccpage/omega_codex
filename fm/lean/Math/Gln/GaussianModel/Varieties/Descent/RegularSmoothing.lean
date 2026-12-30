import Gln.GaussianModel.Varieties.Descent.SingleSpinFrame
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open GaussianFoundations (Site)
open Fintype (card)

section
variable {N N' σ ι ν κ α : Type} [OpField N] [OpField N'] [Fintype σ] [LinearOrder σ] {X Y Z : Submodule N N}

theorem homology_along (j : N →+* N') (y : σ → N) (X Y : ℕ → Submodule N N) [∀ k, Module.Finite N (X k)] [∀ k, Module.Finite N (Y k)] :
    homology (fun i => act (j (y i))) (along j <| X ·) (along j <| Y ·) = homology (act <| y ·) X Y := by
  choose p a using fun k => exists_projects (X k)
  choose q b using fun k => (⟨_, (exists_projects (Y k)).choose_spec.eq_pre⟩ : ∃ q, Y k = pre ⊥ q)
  obtain rfl := funext fun k => (a k).span
  obtain rfl := funext b
  simp only [along_span, along_pre, along_bot, homology_eq, ← map_kosMat, ← map_mul, Neumann.norm_map]
  rw [← mrank_map (A := .of fun T U : Finset σ => p T.card * kosMat y T U * q U.card) j]; simp only [Matrix.map, Matrix.of_apply]

theorem Var.exact_iff {v : Var σ N} (w : v.Valid) [Module.Finite N X] (k : ∀ j, v.x j ∈ keeping X) (a) :
    v.Exact X a ↔ homology (act <| v.x ·) (fun k => X ⊓ v.deg (a + k)) ⊥ ≤ 0 :=
  acyclic_iff_homology v.x (D := fun k => X ⊓ v.deg (a + k)) (fun i j => (w.2 j).2 i) fun j _ x m => ⟨k j x m.1, by simpa [add_assoc] using (w.2 j).mem m.2⟩

theorem Var.Exact.along {v : Var σ N} {a} (h : v.Exact X a) (w : v.Valid) [Module.Finite N X] (k : ∀ j, v.x j ∈ keeping X) (j : N →+* N') : (v.map j).Exact (along j X) a := by
  have e := homology_along j v.x (fun k => X ⊓ v.deg (a + k)) fun _ => ⊥
  have f (k : ℕ) : Formula.along j (X ⊓ v.deg (a + k)) = Formula.along j X ⊓ (v.map j).deg (a + k) := along_inf.trans (congrArg _ along_span)
  rw [funext f, along_bot] at e
  have l := (exact_iff w k a).1 h
  rw [exact_iff (X := Formula.along j X) (w.map j) fun i => keeps_along j (k i)]
  exact e.trans_le l

theorem lies_compl_iUnion [Finite ι] [MulAction Sym α] {x : α} {T : ι → Set Site} [Nonempty ι] (h : ∀ i, Lies (T i)ᶜ x) : Lies (⋃ i, T i)ᶜ x := by
  have := Fintype.ofFinite ι
  rw [Set.compl_iUnion, ← Set.iInf_eq_iInter, ← Finset.inf'_univ_eq_ciInf]
  exact Finset.inf'_induction (p := (Lies · x)) _ _ (fun _ a _ => a.inter) fun i _ => h i

theorem sup_inf_apart [Module.Finite N X] [Module.Finite N Y] [Module.Finite N Z] (a : Z ⫫ X) (b : Z ⫫ Y) : (X ⊔ Y) ⊓ Z = X ⊓ Z ⊔ Y ⊓ Z := by
  obtain ⟨o, p, d⟩ := exists_projects_apart (apart_prod.2 ⟨a, b⟩)
  replace a := keeps_apart (apart_prod.1 d).1.symm
  replace b := keeps_apart (apart_prod.1 d).2.symm
  rw [← p.img_eq a, ← p.img_eq b, ← p.img_eq (keeping_sup a b), img_sup]

theorem keeps_iInf {V : ι → Submodule N N} {o} (h : ∀ i, o ∈ keeping (V i)) : o ∈ keeping (⨅ i, V i) :=
  fun x m => (Submodule.mem_iInf _).2 fun i => h i x ((Submodule.mem_iInf _).1 m i)

theorem keeps_span {o e : N} (c : Commute o e) : o ∈ keeping (N ∙ e) := img_top (f := e) ▸ keeping_img (fun _ => id) c

theorem Joined.isModule [Fintype κ] [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν] {T T' C} {v : ι → Var σ N} {e : ν → ι} {q A} {f g : ν → κ → N}
    (h : Joined T C v e q A f g X Y) {x} (l : Lies T' (X ⊓ Y ⊓ (⨅ k, kernel (g k)) ⊓ degs v x)) (o : ∀ k, ∀ o ∈ (q k).ops, Lies T' o) :
    IsModule q (X ⊓ Y ⊓ (⨅ k, kernel (g k)) ⊓ degs v x) T' := by
  have := h.1.finite; have := h.2.finite
  refine ⟨h.2.1, inferInstance, l, fun k a m => ⟨o k a m, ?_⟩⟩
  have c {a b i} (m : a ∈ (q k).ops) (l : b ∈ (v i).ops) := commute_lies (h.2.ops k a m).1 (h.1.ops i b l).1 disjoint_compl_left
  refine keeping_inf (keeping_inf (keeping_inf (keeps_apart (h.1.lies.apart (h.2.ops k a m).1 disjoint_compl_right)) (h.2.ops k a m).2) (keeps_iInf fun l => ?_))
    (keeps_iInf fun i => keeps_span (c m (.inr ⟨_, rfl⟩)))
  obtain rfl | n := eq_or_ne k l
  exacts [((h.link k).symm fun i j => (c (.inl ⟨j, rfl⟩) (.inl ⟨i, rfl⟩)).symm).ops_keep m, (h.link l).keeps (h.commute n a ((h.link k).2.2 m))]
end

variable {F F' R ν ι : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {γ' : Germs F' R}
  {K : Smoother R S} {v : Window R S γ.n} (A : Arm γ K v) (E : Extension γ γ')
local notation "𝕌" => UltraPower R γ.filter
local notation "𝕍" => UltraPower R γ'.filter

structure Slot where
  g : Sym
  home : Set Site
  β : 𝕌 →+ 𝕍
  hom : HomOn A.ring β
  spect {x} : Lies (.range A.frame) x → β x = E.copy g x
  lies {T x} : T ⊆ .range A.frame → Lies (v.sites ∪ T) x → Lies (home ∪ g '' T) (β x)

variable {A E}

namespace Slot
variable (s : Slot A E) {z : Finset ℕ}
abbrev var (w : Window R S γ.n) := (w.var γ.filter).map s.β
abbrev main := (s.var v).deg K.centre ⊓ kernel (s.β <| A.g ·)
abbrev success (w : Window R S γ.n) (t : ℤ := K.centre) := s.main ⊓ along (E.copy s.g) (A.tail w t)

theorem lies_zone {x} (l : Lies (zone A.frame z) x) : Lies (s.g '' zone A.frame z) (s.β x) := s.spect (l.mono zone_subset) ▸ E.lies_copy _ l
variable [Nonempty S.ι]
theorem lies_home_of_mem_ops {x} (m : x ∈ (v.var γ.filter).ops) : Lies s.home (s.β x) := by simpa using s.lies (Set.empty_subset _) (by simpa using v.lies_ops x m)

theorem var_eq {w : Window R S γ.n} (e : w.sites = zone A.frame z) : s.var w = (w.var _).map (E.copy s.g) := by
  ext j; exacts [s.spect ((w.lies_ops _ (.inl ⟨j, rfl⟩)).mono (e ▸ zone_subset)), s.spect ((w.lies_ops _ (.inr ⟨j, rfl⟩)).mono (e ▸ zone_subset))]

structure Good (X : Submodule 𝕍 𝕍) : Prop where
  finite : Module.Finite 𝕍 X
  lies : Lies (s.g '' .range A.frame)ᶜ X
  keeps {x} : x ∈ A.ring → s.β x ∈ keeping X
  exact (a : ℤ) : 1 ≤ a → a + S.width < K.high → (s.var v).Exact X a
end Slot

variable (s : ν → Slot A E)

abbrev frames := ⋃ k, (s k).g '' .range A.frame
abbrev zones (z : Finset ℕ) := ⋃ k, (s k).g '' zone A.frame z

structure Compatible : Prop where
  commute : Pairwise fun k l => ∀ a ∈ A.ring, ∀ b ∈ A.ring, Commute ((s k).β a) ((s l).β b)
  disjoint : Pairwise fun k l => Disjoint ((s k).g '' .range A.frame) ((s l).g '' .range A.frame)
  home (k l) : Disjoint (s k).home ((s l).g '' .range A.frame)

variable {s} {z z' : Finset ℕ} {T : Set Site} {p q w : ν → Window R S γ.n} {X Y : Submodule (UltraPower R γ'.filter) (UltraPower R γ'.filter)}

theorem zones_subset : zones s z ⊆ frames s := Set.iUnion_mono fun _ => Set.image_mono zone_subset
theorem lies_zones (k) {x} (l : Lies (zone A.frame z) x) : Lies (zones s z) ((s k).β x) := ((s k).lies_zone l).mono (Set.subset_iUnion (fun k => (s k).g '' _) k)

namespace Compatible
variable (h : Compatible s)
include h

theorem zones_disjoint (d : Disjoint z z' := by decide) : Disjoint (zones s z) (zones s z') := Set.disjoint_iUnion_left.2 fun k => Set.disjoint_iUnion_right.2 fun l => by
  obtain rfl | n := eq_or_ne k l
  exacts [Set.disjoint_image_of_injective (Equiv.injective _) (zone_disjoint d), (h.disjoint n).mono (Set.image_mono zone_subset) (Set.image_mono zone_subset)]

theorem home_subset_compl_frames (k) : (s k).home ⊆ (frames s)ᶜ := (Set.disjoint_iUnion_right.2 (h.home k)).subset_compl_right

variable [Nonempty S.ι] [Fintype ν] [DecidableEq ν]

theorem first_off (k) {x} (m : x ∈ v.pairRing A.first.sites _ A.m) (d : Disjoint {0, 1} z := by decide) : Lies (zones s z)ᶜ ((s k).β x) :=
  ((s k).lies zone_subset (A.first_lies m)).mono (Set.union_subset ((h.home_subset_compl_frames k).trans (Set.compl_subset_compl.2 zones_subset))
    ((Set.subset_iUnion (fun k => (s k).g '' _) k).trans (h.zones_disjoint d).subset_compl_right))

theorem isModule [Module.Finite 𝕍 X] (l : Lies T X) (o : ∀ k, ∀ o ∈ ((p k).var γ.filter).ops, o ∈ A.ring ∧ Lies T ((s k).β o) ∧ (s k).β o ∈ keeping X) :
    IsModule (fun k => (s k).var (p k)) X T := by
  refine ⟨⟨fun k => (s k).hom.valid (p k).valid (o k · · |>.1), fun k l n => ?_⟩, ‹_›, l, fun k => ?_⟩ <;> simp only [Var.hasDeg_zero, Var.ops_map, Set.forall_mem_image]
  exacts [fun _ a _ b => h.commute n _ (o k _ b).1 _ (o l _ a).1, fun _ m => (o k _ m).2]

theorem free (e : ∀ k, (p k).sites = zone A.frame z ∧ (∀ i, K.a ≤ (p k).a i) ∧ (p k).L = K.len) (l : zones s z ⊆ T) :
    IsModule (fun k => (s k).var (p k)) ⊤ T ∧ Regular (fun k => (s k).var (p k)) ⊤ 1 fun _ => K.high := by
  have m := h.isModule (p := p) lies_top fun k o m => have o := (e k).1 ▸ (p k).lies_ops o m; ⟨A.mem_ring o, (lies_zones k o).mono l, fun _ => id⟩
  refine ⟨m, m.regular fun k a (x : 1 ≤ a) y => ?_⟩
  simpa only [(s k).var_eq (e k).1, along_top] using ((p k).exact_top (s := a) A.free (e k).2.1 (by omega) (by simp at y; grind [Smoother.len, (e k).2.2])).along
    (p k).valid (fun _ _ => id) (E.copy (s k).g)

theorem spins [Nonempty ν] (g : ∀ k, (s k).Good X) : IsModule (fun k => (s k).var v) X (frames s)ᶜ ∧ Regular (fun k => (s k).var v) X 1 fun _ => K.high :=
  have := (g (Classical.arbitrary ν)).finite
  have m := h.isModule (p := fun _ => v) (lies_compl_iUnion (g · |>.lies)) fun k _ m => have r := le_sup_left (α := Subring _) (v.ops_subset m)
    ⟨r, ((s k).lies_home_of_mem_ops m).mono (h.home_subset_compl_frames k), (g k).keeps r⟩
  ⟨m, m.regular fun k a x y => (g k).exact a x (by simp at y; omega)⟩

theorem joined [DecidableEq ι] {D κ} [Fintype κ] {f g : ν → κ → 𝕌} (c : ∀ k, Core _ K.C (p k) D (q k) (f k) (g k)) (le : ∀ k, (p k).pairRing D _ (q k) ≤ A.ring) {x : ι → Var _ 𝕍} {e}
    (eq : ∀ k, x (e k) = (s k).var (p k)) (left : IsModule x X T) (right : IsModule (fun k => (s k).var (q k)) Y Tᶜ)
    (other : ∀ i ∉ Set.range e, ∀ k, ∀ a ∈ (x i).ops, ∀ b ∈ A.ring, Commute a ((s k).β b))
    (keeps : ∀ k, ∀ a ∈ (p k).pairRing D _ (q k), (s k).β a ∈ keeping X ∧ (s k).β a ∈ keeping Y) :
    Joined T K.C x e (fun k => (s k).var (q k)) (fun k => .closure ((s k).β '' (p k).pairRing D γ.filter (q k))) (fun k r => (s k).β (f k r)) (fun k r => (s k).β (g k r)) X Y := by
  have com {k a} (c : ∀ b ∈ A.ring, Commute a ((s k).β b)) b (m : b ∈ Subring.closure ((s k).β '' (p k).pairRing D γ.filter (q k))) : Commute a b :=
    (Subring.closure_le (t := .centralizer {a})).2 (Set.image_subset_iff.2 fun b m => forall_eq.2 (c b (le k m))) m a rfl
  refine ⟨left, right, fun k => eq k ▸ (c k).link.map ((s k).hom.mono (le k)), fun k l n a m => com fun b l => (com (h.commute n.symm b l) a m).symm, fun i k n a m => com ?_,
    fun k => ⟨Subring.closure_le.2 (Set.image_subset_iff.2 (keeps k · · |>.1)), Subring.closure_le.2 (Set.image_subset_iff.2 (keeps k · · |>.2))⟩⟩
  obtain ⟨l, rfl⟩ | o := em (i ∈ Set.range e)
  · obtain ⟨a, m', rfl⟩ := (Var.ops_map ..).subset (eq l ▸ m)
    exact h.commute (ne_of_apply_ne e n) a (le l ((c l).link.2.1 m'))
  · exact other i o k a m

variable [Nonempty ν] (two : card ν ≤ 2) (ends : ∀ k, A.Ends (w k))
include two ends

omit h two [Fintype ν] [DecidableEq ν] [Nonempty ν] in
theorem _root_.GaussianVarieties.Descent.exists_cores : ∃ f g : ν → Option (Fin K.size) → 𝕌, ∀ k, Core γ.filter K.C A.m A.second.sites (w k) (f k) (g k) ∧
    ∀ t ∈ Set.Icc (1 + 2 * K.C : ℤ) (K.high - 2 * K.C), A.tail (w k) t = (A.m.var γ.filter).deg K.centre ⊓ ((w k).var _).deg t ⊓ kernel (g k) ∧ ∀ s : Slot A E,
      along (E.copy s.g) (A.tail (w k) t) = (s.var A.m).deg K.centre ⊓ (s.var (w k)).deg t ⊓ kernel (s.β <| g k ·) := by
  choose f g c e using (ends · |>.exists_core)
  exact ⟨f, g, fun k => ⟨c k, fun t m => ⟨e k t m, fun s => by
    simp only [e k t m, kernel, along_inf, along_span, along_iInf, along_pre, along_bot, s.var_eq A.m_sites, s.var_eq (ends k).sites,
      s.spect (((c k).lies _).mono ((ends k).subset.trans zone_subset))]; rfl⟩⟩⟩

theorem regular (good : ∀ k, (s k).Good X) : ∃ Z, (∃ T, IsModule (fun k => (s k).var (w k)) Z T) ∧
    Regular (fun k => (s k).var (w k)) Z (fun _ => 1 + 2 * K.C) (fun _ => K.high - 2 * K.C) ∧
    ∀ t : ν → ℤ, (∀ k, t k ∈ Set.Icc (1 + 2 * K.C : ℤ) (K.high - 2 * K.C)) → Z ⊓ degs (fun k => (s k).var (w k)) t = X ⊓ ⨅ k, (s k).success (w k) (t k) := by
  obtain ⟨f, g, c⟩ := exists_cores (E := E) ends
  have := (good (Classical.arbitrary ν)).finite
  obtain ⟨mX, rX⟩ := h.spins good
  obtain ⟨mm, rm⟩ := h.free (p := fun _ => A.m) (T := (frames s)ᶜᶜ) (fun _ => ⟨A.m_sites, by simp [A.m_a], A.m_L⟩) (by rw [compl_compl]; exact zones_subset)
  obtain ⟨mw, rw⟩ := h.free (p := w) (fun k => ⟨(ends k).1, (ends k).2, (ends k).3⟩) (compl_compl _).superset
  have one := h.joined (e := id) (fun _ => A.smooths.1) (fun _ => A.first_le) (fun _ => rfl) mX mm (by simp) fun k _ m => ⟨(good k).keeps (A.first_le m), fun _ => id⟩
  have off := Set.compl_subset_compl.2 (zones_subset (s := s) (z := {3}))
  have mod := one.isModule (x := fun _ => K.centre) (lies_inf (lies_inf (lies_inf (mX.lies.mono off) lies_top)
    (lies_iInf fun k => lies_iInf fun r => lies_pre lies_bot (h.first_off k (A.smooths.link.right r)))) (lies_iInf fun k => lies_span ((mX.ops k _ (.inr ⟨_, rfl⟩)).1.mono off)))
    fun k => by rw [Var.ops_map]; exact Set.forall_mem_image.2 fun o m => (lies_zones k (A.m_sites ▸ A.m.lies_ops o m)).mono (Disjoint.subset_compl_right h.zones_disjoint)
  have next := h.joined (e := id) (c · |>.1) (ends · |>.le) (fun _ => rfl) mod mw (by simp) fun k x m => ⟨keeping_inf (keeping_inf (keeping_inf ((good k).keeps ((ends k).le m)) fun _ => id)
    (keeps_iInf fun l => by
      obtain rfl | n := eq_or_ne k l; · exact (ends k).second_keeps (c k).1 (s k).hom m
      exact fun y z => mem_kernel.2 fun r => by rw [(h.commute n x ((ends k).le m) _ (A.first_le (A.smooths.link.right r))).right_comm, mem_kernel.1 z, zero_mul]))
    (keeps_iInf fun l => keeps_span (commute_lies ((lies_zones k ((ends k).lies m)).mono zones_subset) (mX.ops l _ (.inr ⟨_, rfl⟩)).1 disjoint_compl_right)), fun _ => id⟩
  have r := ((one.regular rX rm two (d := fun _ => K.C) (fun _ => by simp) fun _ => le_rfl).2 (fun _ => K.centre) (by simp [Pi.le_def]; grind [Smoother.high, Smoother.centre])).1
  replace r := ((next.regular r rw two (d := fun _ => K.C) (fun _ => by simp) fun _ => le_rfl).2 (fun _ => K.centre) (by simp [Pi.le_def]; grind [Smoother.high, Smoother.centre])).1
  refine ⟨_, ⟨.univ, next.isModule (lies_inf (lies_inf (lies_inf (mod.lies.mono (Set.subset_univ _)) lies_top) (lies_iInf fun _ => lies_iInf fun _ => lies_pre lies_bot (Nominal.lies _)))
    (lies_iInf fun _ => lies_span (Nominal.lies _))) fun _ _ _ => Nominal.lies _⟩, r, fun t m => ?_⟩
  simp only [Slot.success, fun k => ((c k).2 _ (m k)).2, Slot.main, iInf_inf_eq, degs, inf_top_eq]; ac_rfl
end Compatible
end GaussianVarieties.Descent
