import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AcyclicComplex

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Finset Function Grand
open Rate.Roof (free exists_desc good_free)
open Summit.Model (IsExactAt koszul koszul_koszul good_iff_exact)
open Hall.Angles.Ordinary (cohomologyLength_Q_obj_eq)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {M N : GrMod 𝒜 (ModuleCat.{0} R)} {g h a b : G}

namespace Resolve

theorem exact_kernel (f : M ⟶ N) (a) : Exact ((kernel.ι f).app a) (f.app a) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ((GrMod.exact_iff _).1 (ShortComplex.exact_kernel f) a)

theorem injective_kernel (f : M ⟶ N) (a) : Injective ((kernel.ι f).app a) := (ModuleCat.mono_iff_injective _).1 ((GrMod.eval 𝒜 _ a).map_mono (kernel.ι f))

theorem isExactAt_kernel (f : M ⟶ N) (m : IsExactAt 𝔸 M a) (n : IsExactAt 𝔸 N a) (onto : ∀ i ≤ r + 1, Surjective (f.app (a + i • 𝔸.h))) :
    IsExactAt 𝔸 (kernel f) a := fun v => ⟨fun z => by
  let φ {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) := LinearMap.piMap fun T : Finset (Fin (r + 1)) => (f.app (a + #T • 𝔸.h)).hom
  have comm {M N} (f : M ⟶ N) (v) : koszul 𝔸 N _ (φ f v) = φ f (koszul 𝔸 M _ v) := funext fun T => by
    change _ = f.app _ (koszul 𝔸 M (a + #· • 𝔸.h) v T)
    simp only [Summit.Model.block_apply, map_sum]; exact sum_congr rfl fun U _ => congr($(f.comm ..) (v U)).symm
  obtain ⟨w, e⟩ := (m (φ (kernel.ι f) v)).1 (by rw [comm, z, map_zero])
  obtain ⟨x, k⟩ := (n (φ f w)).1 (by rw [comm, e]; exact funext fun T => (exact_kernel f _).apply_apply_eq_zero _)
  obtain ⟨y, rfl⟩ : ∃ y, φ f y = x := Surjective.piMap (fun T : Finset (Fin (r + 1)) => onto #T (card_finset_fin_le T)) x
  have : φ f (w - koszul 𝔸 M _ y) = 0 := by rw [map_sub, ← comm, k, sub_self]
  choose u q using fun T => (exact_kernel f _ _).1 (congrFun this T)
  have : φ (kernel.ι f) (koszul 𝔸 _ _ u) = φ (kernel.ι f) v := by rw [← comm, show φ (kernel.ι f) u = w - koszul 𝔸 M _ y from funext q, map_sub, koszul_koszul, e, sub_zero]
  exact ⟨u, funext fun T => injective_kernel f _ (congrFun this T)⟩, fun ⟨_, e⟩ => e ▸ koszul_koszul _⟩

def cover (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) : free 𝒜 (M.obj a) a ⟶ M := (exists_desc (𝟙 _)).choose

theorem onto_cover : Surjective ((cover M a).app a) := fun v =>
  ⟨_, ((exists_desc (𝟙 (M.obj a))).choose_spec a v ⟨1, by simpa using SetLike.one_mem_graded 𝒜⟩).trans congr($(M.act_one a) v)⟩

variable (M) (c : ℕ → G)

def syzygy : ℕ → GrMod 𝒜 (ModuleCat.{0} R)
  | 0 => M
  | k + 1 => kernel (cover (syzygy k) (c k))

def chain : ChainComplex (GrMod 𝒜 (ModuleCat.{0} R)) ℕ :=
  .of (fun k => free 𝒜 ((syzygy M c k).obj (c k)) (c k)) (fun k => cover (syzygy M c (k + 1)) _ ≫ kernel.ι (cover (syzygy M c k) (c k))) fun _ => by
    rw [Category.assoc, kernel.condition_assoc, zero_comp, comp_zero]

variable {M c}

theorem chain_d (k) : (chain M c).d (k + 1) k = cover (syzygy M c (k + 1)) _ ≫ kernel.ι (cover (syzygy M c k) (c k)) := by simp [chain]

theorem exact_chain {k} (onto : Surjective ((cover (syzygy M c (k + 1)) (c (k + 1))).app a)) :
    Exact (((chain M c).d (k + 1) k).app a) ((cover (syzygy M c k) (c k)).app a) := by
  rw [chain_d]
  exact fun v => (exact_kernel _ a v).trans onto.exists

variable [Module ℝ G] {A : Rich 𝔸} {x y z : ℝ}

variable (A) in
def window (h : G) (x : ℝ) : Set G := {a | x • h + a ∈ A.nef ∧ (2 : ℝ) • h - a ∈ A.nef}

variable (A M) in
def ExactOn (Δ : Set G) : Prop := ∀ ⦃g⦄, IsAmple A g → ∃ 𝔸' : Axes 𝒜 r, 𝔸'.h = g ∧ 𝔸.NoZero (.range 𝔸'.x) ∧ ∀ ⦃a⦄, a ∈ Δ → a + (r + 1) • g ∈ Δ → IsExactAt 𝔸' M a

theorem ExactOn.onto (e : ExactOn M A (window A h x)) (am : IsAmple A h) (l : y < x) (k : z < y) (m : b ∈ window A h z) : Surjective ((cover M (-y • h)).app b) := by
  have p : IsAmple A (y • h + b) := by convert (am.smul (sub_pos.2 k)).add m.1 using 1; module
  obtain ⟨n, pos, -, big⟩ := (tendsto_natCast_atTop_atTop.eventually ((Filter.eventually_gt_atTop 0).and ((am.smul (sub_pos.2 l)).eventually (r • (y • h + b))))).exists
  obtain ⟨𝔸', d, -, e⟩ := e (p.smul (inv_pos.2 pos))
  have q : 𝔸'.h ∈ A.nef := d ▸ (p.smul (inv_pos.2 pos)).nef
  have low : (x - y) • h - r • 𝔸'.h ∈ A.nef := by convert A.nef.smul_mem (inv_pos.2 pos).le big using 1; rw [d]; match_scalars <;> field_simp
  rw [← d] at e
  obtain rfl : -y • h + n • 𝔸'.h = b := by rw [d]; match_scalars <;> field_simp; ring
  suffices ∀ i ≤ n, Surjective ((cover M (-y • h)).app (-y • h + i • 𝔸'.h)) from this n le_rfl
  intro i u
  induction i with
  | zero => rw [zero_smul, add_zero]; exact onto_cover
  | succ i ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le u
    refine (e (a := -y • h + i • 𝔸'.h - r • 𝔸'.h) ⟨?_, ?_⟩ ⟨?_, ?_⟩).onto (b := -y • h + i • 𝔸'.h) (by module) (by module) ((cover M _).app _).hom.range.toAddSubgroup fun s w => ?_
    · convert add_mem low (nsmul_mem q i) using 1; module
    · convert add_mem m.2 (nsmul_mem q (j + r + 1)) using 1; module
    · convert add_mem low (nsmul_mem q (i + r + 1)) using 1; module
    · convert add_mem m.2 (nsmul_mem q j) using 1; module
    · obtain ⟨v, rfl⟩ := ih (by omega) w
      exact ⟨_, congr($((cover M _).comm _ _ (𝔸'.x s)) v)⟩

variable [Algebra ℚ R]

theorem good_cover (V : ModuleCat.{0} R) (l : b - a ∈ A.nef) : 𝔸.Good (free 𝒜 V a) b := good_free V fun n => A.good (add_mem l (nsmul_mem A.mem n))

theorem window_mono (n : h ∈ A.nef) (l : y ≤ x) : window A h y ⊆ window A h x := fun _ m =>
  ⟨by convert add_mem m.1 (A.nef.smul_mem (sub_nonneg.2 l) n) using 1; module, m.2⟩

theorem ExactOn.kernel (e : ExactOn M A (window A h x)) (am : IsAmple A h) (l : y < x) (k : z < y) : ExactOn (kernel (cover M (-y • h))) A (window A h z) := fun g p => by
  obtain ⟨𝔸', rfl, no, m⟩ := e p
  have sub := window_mono am.nef (k.trans l).le
  refine ⟨𝔸', rfl, no, fun a u v => isExactAt_kernel _ ?_ (m (sub u) (sub v)) fun i s => e.onto am l k ⟨add_assoc (z • h) .. ▸ add_mem u.1 (nsmul_mem p.nef i), ?_⟩⟩
  · refine (show a + 0 • 𝔸'.h = a by simp) ▸ good_iff_exact.1 (fun n => good_of_noZero no (p.same no).2 (good_cover (A := A) _ ?_)) 0
    convert add_mem (window_mono am.nef k.le u).1 (nsmul_mem p.nef n) using 1; module
  · convert add_mem v.2 (A.nef.smul_mem (sub_nonneg.2 ((Nat.cast_le (α := ℝ)).2 s)) p.nef) using 1; module

end Resolve

variable [Module ℝ G] {A : Rich 𝔸}

theorem IsExact.mono (e : IsExact A h M) (l : h - g ∈ A.nef) : IsExact A g M := fun _ p => (e p).imp fun _ k => ⟨k.1, k.2.1, fun _ u v => k.2.2 (u.mono l) (v.mono l)⟩

theorem IsExact.of_good (good : ∀ a, h + a ∈ A.nef → 𝔸.Good M a) : IsExact A h M := fun _ p => ⟨p.axes, rfl, Same.left, fun a d _ =>
  (show a + 0 • p.axes.h = a by simp) ▸ good_iff_exact.1 (fun n => good_of_noZero (𝔸 := 𝔸) Same.left Same.right (good _ (add_assoc h .. ▸ add_mem d.1 (nsmul_mem p.nef n)))) 0⟩

variable [BigLength R]

theorem isFin_of_range {X : 𝔸.Large R} (am : IsAmple A h) (fin : ∀ a, Dom A h a → finiteSupportSum (X.hl a) < ⊤) : isFin _ X := by
  have p := am.smul (x := (r + 1 : ℝ)⁻¹) (by positivity)
  have : isFin _ ((Same.large 𝔸 R p.axes).obj X) := (Tests.Mods.esize_le _).trans_lt <| ENNReal.sum_lt_top.2 fun n l => by
    rw [funext (Same.homologyLength_large_obj X _), IsAmple.axes_h]
    refine fin _ (Dom.of_abs am.nef (x := n / (r + 1)) (y := 1) ?_).congr
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; exact mod_cast (mem_range.1 l).le
  exact GradedComplexes.isFin_of_homologyLength_lt_top fun _ _ => funext (Same.homologyLength_large_obj (𝔸' := p.axes) X _) ▸ esum_cohomologyLength_lt_top this _

omit [Module ℝ G] in
theorem homologyLength_of_saturated {K : GradedComplex 𝒜 R} (s : 𝔸.Saturated K a) (j) : ((𝔸.Q R).obj K).hl a j = elen ((K.homology j).obj a) :=
  (cohomologyLength_of_saturated₂ s j).trans (objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app K))

open Resolve ComplexShape in
theorem IsExact.rounding [Algebra ℚ R] (e : IsExact A ((2 : ℝ) • h) M) (am : IsAmple A h) (fin : ∀ a, Dom A h a → elen (M.obj a) ≠ ⊤) :
    Nonempty (Rounding 𝔸 {a | Dom A h a} M) := by
  obtain ⟨x, anti, mem, -⟩ := exists_seq_strictAnti_tendsto' (one_lt_two (α := ℝ))
  let c (k : ℕ) := -x (2 * k + 1) • h
  have ex k : ExactOn (syzygy M c k) A (window A h (x (2 * k))) := by
    induction k with
    | zero => exact fun g p => (e p).imp fun _ k => ⟨k.1, k.2.1, fun _ u v => k.2.2 (window_mono am.nef (mem _).2.le u) (window_mono am.nef (mem _).2.le v)⟩
    | succ k ih => exact ih.kernel am (anti (by omega)) (anti (by omega))
  have win {a} (d : Dom A h a) (k) : a ∈ window A h (x k) := window_mono am.nef (mem k).1.le ⟨by simpa using d.1, by convert add_mem d.2 am.nef using 1; module⟩
  have onto {a} (d : Dom A h a) (k) : Surjective ((cover (syzygy M c k) (c k)).app a) := (ex k).onto am (anti (by omega)) (anti (by omega)) (win d (2 * k + 2))
  let C := chain M c
  let K := C.extend embeddingDownNat
  have zero (j : ℤ) (l : j > 0) : IsZero (K.X j) := C.isZero_extend_X _ _ fun i (e : -(i : ℤ) = j) => by omega
  have sat {a} (d : Dom A h a) : 𝔸.Saturated K a := saturated_of_good (n := 0) (fun j => by
    obtain l | l := lt_or_ge 0 j
    · exact good_of_inverts (𝔸.form 0) (Same.refl.1 0) (fun u v _ => (GrMod.isZero_iff.1 (zero j l) u).isIso (GrMod.isZero_iff.1 (zero j l) v) _) a
    obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat l
    exact (good_cover (A := A) (a := c k) _ (by convert (win d (2 * k + 1)).1 using 1; simp only [c]; module)).of_iso (Functor.mapIso _ (C.extendXIso embeddingDownNat (i := k) rfl).symm)) zero
  have acyclic {a} (d : Dom A h a) (j) (n : j ≠ 0) : IsZero ((K.homology j).obj a) := by
    obtain l | l := n.symm.lt_or_gt
    · exact GrMod.isZero_iff.1 (HomologicalComplex.ExactAt.of_isZero (zero j l)).isZero_homology a
    obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero l
    refine IsZero.of_iso (((C.sc' (k + 1 + 1) (k + 1) k).map (GrMod.eval 𝒜 _ a)).exact_iff_isZero_homology.1 ((ShortComplex.moduleCat_exact_iff _).2 fun v z => ?_))
      ((GrMod.eval 𝒜 _ a).mapIso (C.extendHomologyIso embeddingDownNat (j := k + 1) rfl ≪≫ C.homologyIsoSc' _ _ _ (by simp) (by simp)) ≪≫ (ShortComplex.mapHomologyIso ..).symm)
    exact (exact_chain (onto d _) v).1 (injective_kernel (cover (syzygy M c k) (c k)) a
      ((congr(($(chain_d (M := M) (c := c) k)).app a v).symm.trans z).trans (map_zero _).symm))
  let i := C.extendHomologyIso embeddingDownNat (j := 0) (j' := 0) rfl ≪≫ C.isoHomologyι₀
  obtain ⟨π, k⟩ : ∃ π : C.opcycles 0 ⟶ M, C.pOpcycles 0 ≫ π = cover M (c 0) := ⟨_, C.p_descOpcycles _ 1 (by simp) (by
    rw [show C.d 1 0 = _ from chain_d 0]; exact (Category.assoc ..).trans ((_ ≫= kernel.condition _).trans comp_zero))⟩
  have iso {a} (d : Dom A h a) : IsIso ((i.hom ≫ π).app a) := by
    refine IsIso.comp_isIso' ((GrMod.eval 𝒜 _ a).map_isIso i.hom) ((ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero _).2 fun v z => ?_, fun v => ?_⟩)
    · obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 ((GrMod.eval 𝒜 _ a).map_epi (C.pOpcycles 0)) v
      obtain ⟨w, rfl⟩ := (exact_chain (k := 0) (onto d _) v).1 (congr(($k).app a v).symm.trans z)
      exact congr(($(C.d_pOpcycles 1 0)).app a w)
    · obtain ⟨v, rfl⟩ := onto d 0 v
      exact ⟨_, congr(($k).app a v)⟩
  refine ⟨K, isFin_of_range am fun a d => ?_, @sat, @acyclic, i.hom ≫ π, @iso⟩
  have z j (n : j ≠ 0) := (homologyLength_of_saturated (sat d) j).trans (elength_zero (acyclic d j n))
  rw [finiteSupportSum, ite_eq_left ⟨0, fun j l => z j (abs_pos.1 l)⟩, tsum_eq_single 0 z, homologyLength_of_saturated (sat d), objectLength_congr (@asIso _ _ _ _ _ (iso d))]
  exact (fin a d).lt_top

end FormsAsCovers.Summit.Transport
