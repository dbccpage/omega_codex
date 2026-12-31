import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.ReesAlgebra
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.AmpleLevels

noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes RamanujanBound.Free Finset FormsAsCovers.Tests
open FormsAsCovers.Hall.Angles.Ordinary (Levels pow_mem_of_noZero)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 𝔸' : Axes 𝒜 r}
  {g : G}

theorem good_of_koszul (h : ∀ (n : ℕ) (c : Finset (Fin (r + 1)) → B), (∀ T, c T ∈ 𝒜 (g + (n + #T) • 𝔸.h)) → Koszul.d 𝔸.cen c = 0 →
    ∃ b : _ → B, (∀ T, b T ∈ 𝒜 (g + (n + #T) • 𝔸.h)) ∧ Koszul.d 𝔸.cen b = c) : 𝔸.Good (selfMod 𝒜) g := by
  obtain ⟨V, F, w, e⟩ : ∃ (V : _) (F : (affine 𝔸).Elements (fun n : ℤ => g + n • 𝔸.h) (selfMod 𝒜) V) (w : V →+ B), ∀ n m, w (F.of n m) = m.1 :=
    ⟨_, rayElements 𝔸 (selfMod 𝒜) g (𝟭 _), GrMod.desc _ _ fun _ => AddSubgroupClass.subtype _, fun _ _ => GrMod.desc_of ..⟩
  have d := map_koszul w (x := (coords 0 r).val) (y := 𝔸.cen) fun i => F.induction (fun (n : ℤ) m => by
    have k : (coords 0 r).val i ∈ (Sp 0 r).deg (n + 1 - n : ℤ) := (add_sub_cancel_left n 1).symm ▸ (coords 0 r).mem i
    rw [← F.of_act (a := n) (b := (n + 1 : ℤ)) k, e, e, affine_coords]
    exact selfMod_act (by simpa [add_smul] using 𝔸.mem i) m) fun _ _ a b => by simp only [smul_add, map_add, a, b]
  have bij (n : ℕ) (T : Finset (Fin (r + 1))) : Set.BijOn w (V.deg (n + ∑ _ ∈ T, 1 : ℤ)) (𝒜 (g + (n + #T) • 𝔸.h)) := by
    rw [show (n + #T) • 𝔸.h = (n + ∑ _ ∈ T, 1 : ℤ) • 𝔸.h by simp [add_smul]]
    refine ⟨fun _ m => ?_, fun _ a _ b q => ?_, fun x m => ⟨_, F.of_mem _ ⟨x, m⟩, e ..⟩⟩
    · obtain ⟨x, rfl⟩ := F.mem_deg.1 m; exact Set.mem_of_eq_of_mem (e ..) x.2
    · obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (F.mem_deg.1 a) (F.mem_deg.1 b)
      exact congrArg _ (Subtype.ext (by rwa [e, e] at q))
  suffices ∀ n : ℕ, 𝔸.Good (selfMod 𝒜) (g + n • 𝔸.h) by simpa using this 0
  refine (good_iff_koszul F).2 fun n _ c m z => ?_
  obtain ⟨b, k, q⟩ := h n (w ∘ c) (fun T => (bij n T).1 (m.mem T)) (funext fun T => (d c T).symm.trans ((congrArg w (congrFun z T)).trans w.map_zero))
  choose b' k' q' using fun T => (bij n T).2.2 (k T)
  obtain rfl : w ∘ b' = b := funext q'
  exact ⟨b', funext fun T => (bij n T).2.1 (sum_mem fun i m => zsmul_mem (V.smul_mem' ((coords 0 _).mem i) (k' _)
    (show (1 + (n + ∑ _ ∈ T.erase i, 1) : ℤ) = _ by rw [sum_erase_eq_sub m]; ring)) _) (m.mem T) ((d b' T).trans (congrFun q T))⟩

theorem good_of_noZero (h : 𝔸.NoZero (.range 𝔸'.x)) (h' : 𝔸'.NoZero (.range 𝔸.x)) {R : Type} [Ring R] {M : GrMod 𝒜 (ModuleCat.{0} R)} (k : 𝔸.Good M g) :
    𝔸'.Good M g :=
  let f : AxesMap 𝔸' 𝔸 := ⟨.id G, .id B, fun _ _ => id, 𝔸'.central, h⟩
  have e : f.res R ≅ 𝟭 _ := NatIso.ofComponents (fun M => Hom.isoMk' (fun a => .refl (M.obj a)) fun _ _ _ m => M.restrict_act _ _ f.mem m) fun _ => rfl
  Saturated.of_iso ((AxesMap.Affine.saturated_iff (f := f) (a := g) h').2 k) ((NatIso.mapHomologicalComplex e _).app _)

variable [Module ℝ G]

variable (𝔸) in
structure Rich extends Ample 𝔸 where
  good {g : G} : g ∈ nef → 𝔸.Good (selfMod 𝒜) g
  spans {g : G} : g ∈ nef → ∃ s : Fin (r + 1) → Form 𝒜, (∀ i, (s i).g = g) ∧ ∀ᶠ a : ℝ in .atTop, ∀ x ∈ 𝒜 (a • 𝔸.h), x ∈ Ideal.span (.range fun i => (s i).x)
  irrelevant : ∀ a > (0 : ℝ), ∀ x ∈ 𝒜 (a • 𝔸.h), ∃ n : ℕ, x ^ n ∈ Ideal.span (.range 𝔸.x)

namespace Rich
variable (A : Rich 𝔸) {c : ℝ} (p : 0 < c)

def levels : Levels 𝔸 := .ofAmple A.toAmple (fun _ p => A.good (A.nef.smul_mem p.le A.mem)) A.irrelevant

abbrev divisible := A.levels.divisible

@[simp] theorem deg_eq (a : ℚ) : A.divisible.deg a = (a : ℝ) • 𝔸.h := rfl

include A in
theorem regular : RegularFrom 𝔸 0 := fun n _ => A.good (nsmul_mem A.mem n)

theorem exists_nef (p : 0 < c) (g : G) : ∃ m : ℕ, g + m • c • 𝔸.h ∈ A.nef := by
  obtain ⟨a, h⟩ := A.absorbs (-g)
  obtain ⟨m, l⟩ := exists_nat_gt (a / c)
  exact ⟨m, by convert add_mem h (A.nef.smul_mem (sub_nonneg.2 ((div_lt_iff₀ p).1 l).le) A.mem) using 1; module⟩

include A in
theorem fine [NeZero r] : FineAxes 𝔸 :=
  ⟨NeZero.ne r, fun g => (A.exists_nef one_pos g).imp fun _ m i => by
    obtain ⟨s, d, no⟩ := A.sections m
    obtain ⟨n, k⟩ := no i
    refine ⟨n, Ideal.span_mono (Set.range_subset_iff.2 fun j => ?_) k⟩
    exact And.intro (by simpa [d] using (s j).mem) (s j).central,
    .of_forall fun n => A.regular n n.zero_le⟩

theorem exists_coords (A : Rich 𝔸) (p : 0 < c) : ∃ s : Fin (r + 1) → Form 𝒜, (∀ i, (s i).x ∈ 𝒜 (c • 𝔸.h)) ∧
    ∀ᶠ a : ℝ in .atTop, ∀ x ∈ 𝒜 (a • 𝔸.h), x ∈ Ideal.span (.range fun i => (s i).x) :=
  let ⟨s, d, h⟩ := A.spans (g := c • 𝔸.h) (A.nef.smul_mem p.le A.mem); ⟨s, fun i => d i ▸ (s i).mem, h⟩

def coords : Fin (r + 1) → Form 𝒜 := (A.exists_coords p).choose

theorem coords_mem (i) : (A.coords p i).x ∈ 𝒜 (c • 𝔸.h) :=
  (A.exists_coords p).choose_spec.1 i

@[simps h] def axes : Axes 𝒜 r where
  h := c • 𝔸.h
  x i := (A.coords p i).x
  mem := A.coords_mem p
  central i := (A.coords p i).central
  strong g i := by
    obtain ⟨m, l⟩ := A.exists_nef p g
    obtain ⟨t, d, no⟩ := A.sections l
    obtain ⟨n, k⟩ := pow_mem_of_noZero (A.coords p i).central (A.irrelevant c p _ (A.coords_mem p i)) no
    refine ⟨n, Ideal.span_mono (Set.range_subset_iff.2 fun j => Set.mem_iUnion.2 ⟨(m : ℤ), ?_⟩) k⟩
    rw [natCast_zsmul, ← d j]; exact (t j).mem

theorem irrelevant' {a : ℝ} (q : 0 < a) {x} (m : x ∈ 𝒜 (a • 𝔸.h)) : ∃ n : ℕ, x ^ n ∈ Ideal.span (.range (A.axes p).x) :=
  ((tendsto_natCast_atTop_atTop.atTop_mul_const q).eventually (A.exists_coords p).choose_spec.2).exists.imp fun n h =>
    h _ (by simpa only [mul_smul, Nat.cast_smul_eq_nsmul] using SetLike.pow_mem_graded n m)

theorem noZero : 𝔸.NoZero (.range (A.axes p).x) := fun i => A.irrelevant' p one_pos (by simpa using 𝔸.mem i)

theorem finer (i) : ∃ n : ℕ, (A.axes p).x i ^ n ∈ Ideal.span (.range 𝔸.x) := A.irrelevant c p _ (A.coords_mem p i)

def scale : Rich (A.axes p) where
  nef := A.nef
  mem := A.nef.smul_mem p.le A.mem
  absorbs g := let ⟨m, h⟩ := A.exists_nef p (-g); ⟨m, by convert h using 1; rw [axes_h]; module⟩
  sections m := (A.sections m).imp fun _ h => ⟨h.1, fun i => pow_mem_of_noZero ((A.axes p).central i) (A.finer p i) h.2⟩
  good m := good_of_noZero (A.noZero p) (A.finer p) (A.good m)
  spans m := (A.spans m).imp fun _ h => ⟨h.1, by simpa only [axes_h, smul_smul, id] using (Filter.tendsto_id.atTop_mul_const p).eventually h.2⟩
  irrelevant a q x m := by
    rw [axes_h, smul_smul] at m
    exact A.irrelevant' p (mul_pos q p) m

end Rich

variable {P Λ : Type} [Ring Λ] {Y : Space P} {d : ℕ} (F : Filtration Y d Λ) (H : Y.Convex)

def _root_.FormsAsCovers.Tests.Filtration.rich : Rich (F.axes H) where
  toAmple := (F.cox H).toAmple
  good {g} m := good_of_koszul fun n => by
    simp only [add_smul, ← add_assoc]
    exact (F.exists_params (g' := Y.polar H) H.2).choose_spec.2.2 (g + n • Y.polar H) (Y.Convex.add_mem m (nsmul_mem H.2 n))
  spans {g} h := by
    obtain ⟨c, -, k⟩ := ((d + 1) • g).2
    refine ⟨fun i => .of _ ((F.exists_params (g' := g) h).choose_spec.1 i), fun _ => rfl, (Filter.eventually_ge_atTop c).mono fun a l x m => ?_⟩
    exact mem_span_of_koszul (N := fun j => F.deg H (a • Y.polar H - (d + 1) • g + j • g)) (by rwa [sub_add_cancel]) <|
      (F.exists_params (g' := g) h).choose_spec.2.2 _ (by convert add_mem k (Y.Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; change a • H.1 - _ = _; module)
  irrelevant a p x m := by
    obtain ⟨n, l⟩ := exists_nat_gt ((d + 1) / a)
    refine ⟨n, mem_span_of_koszul (N := fun j => F.deg H (n • a • Y.polar H - (d + 1) • Y.polar H + j • Y.polar H))
      (by rw [sub_add_cancel]; exact SetLike.pow_mem_graded n m) <| (F.exists_params (g' := Y.polar H) H.2).choose_spec.2.2 _ ?_⟩
    convert Y.Convex.smul_mem (sub_nonneg.2 ((div_lt_iff₀ p).1 l).le) H.2 using 1
    change n • a • H.1 - (d + 1) • H.1 = _; module

instance [NeZero d] : FineAxes (F.axes H) := (F.rich H).fine

instance [NeZero r] (A : Rich 𝔸) {c : ℝ} (p : 0 < c) : FineAxes (A.axes p) := (A.scale p).fine

end FormsAsCovers.Language
