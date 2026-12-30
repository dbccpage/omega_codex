import Gln.GaussianModel.AllRanks.Complexes.RegularityCriteria
import Gln.GaussianModel.AllRanks.Families.InverseImage

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand Finset Function Submodule
open RamanujanBound.Free (Sp coords)
open scoped ENNReal

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r)
  {R : Type} [Ring R] (M : GrMod 𝒜 (ModuleCat.{0} R)) {K F N : GrMod 𝒜 (ModuleCat.{0} R)} {a b c d g : G}

abbrev KoszulIndex (r : ℕ) := Finset (Fin (r + 1))

def kos (a b : G) : (KoszulIndex r → M.obj a) →ₗ[R] KoszulIndex r → M.obj b := .pi fun T => ∑ i ∈ T, Koszul.sign i T • (M.act a b (𝔸.x i)).hom ∘ₗ .proj (T.erase i)

theorem kos_apply (v T) : kos 𝔸 M a b v T = ∑ i ∈ T, Koszul.sign i T • M.act a b (𝔸.x i) (v (T.erase i)) := by simp [kos]

variable (r) in
abbrev onKoszulIndex (f : F ⟶ N) (a : G) := (f.app a).hom.compLeft (KoszulIndex r)

variable {𝔸 M}

theorem kos_onKoszulIndex (f : F ⟶ N) (v) : kos 𝔸 N a b (onKoszulIndex r f a v) = onKoszulIndex r f b (kos 𝔸 F a b v) := by
  have (y : B) (m) : f.app b (F.act a b y m) = N.act a b y (f.app a m) := congr($(f.comm a b y) m)
  ext; simp [kos_apply, this]

theorem exists_parts {k : Type} [CommRing k] {X : RamanujanBound.Variety k} (V : X.Mod) : ∃ P : X.G → V →+ V, (∀ n m, P n m ∈ V.deg n) ∧ (∀ n, ∀ m ∈ V.deg n, P n m = m) ∧
    ∀ n e, ∀ y ∈ X.deg e, ∀ m, P (n + e) (y • m) = y • P n m := by
  refine ⟨fun n => .mk' (fun m => DirectSum.decompose V.deg m n) (by simp), fun _ _ => SetLike.coe_mem _, fun _ _ => DirectSum.decompose_of_mem_same _,
    fun n e y h m => ?_⟩
  induction m using DirectSum.Decomposition.inductionOn V.deg with
  | zero => simp
  | add _ _ p q => simp only [smul_add, map_add, p, q]
  | @homogeneous k m =>
    have mem : y • m.1 ∈ V.deg (k + e) := V.mem_of_eq (SetLike.GradedSMul.smul_mem h m.2) (add_comm e k)
    change (DirectSum.decompose V.deg (y • m.1) (n + e)).1 = y • (DirectSum.decompose V.deg m.1 n).1
    by_cases l : k = n
    · subst l; rw [DirectSum.decompose_of_mem_same _ mem, DirectSum.decompose_of_mem_same _ m.2]
    · rw [DirectSum.decompose_of_mem_ne _ mem ((add_left_injective e).ne l), DirectSum.decompose_of_mem_ne _ m.2 l, smul_zero]

theorem kos_exact (h : ∀ n : ℕ, 𝔸.Good M (g + n • 𝔸.h)) {n : ℤ} (l : r ≤ n) (ea : g + n • 𝔸.h = a) (eb : a + 𝔸.h = b) (ec : b + 𝔸.h = c) :
    Function.Exact (kos 𝔸 M a b) (kos 𝔸 M b c) := by
  obtain rfl : g + (n + 1 + 1) • 𝔸.h = c := by subst_vars; module
  obtain rfl : g + (n + 1) • 𝔸.h = b := by subst ea eb; module
  subst ea
  obtain ⟨V, ⟨E⟩⟩ : ∃ V, Nonempty ((GradedComplexes.affine 𝔸).Elements (fun n : ℤ => g + n • 𝔸.h) M V) := ⟨_, ⟨GradedComplexes.rayElements 𝔸 M g (𝟭 _)⟩⟩
  have link (n : ℤ) (v T) : E.of (n + 1 : ℤ) (kos 𝔸 M _ _ v T) = Koszul.d (coords 0 r).val (fun T => E.of n (v T)) T := by
    rw [kos_apply, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← E.of_act (a := n) (b := (n + 1 : ℤ)) ((Sp 0 r).O.mem_of_eq ((coords 0 r).mem i) (add_sub_cancel_left n 1).symm), GradedComplexes.affine_coords]; simp
  obtain ⟨P, mem, same, part⟩ := exists_parts V
  refine fun v => ⟨fun z => ?_, ?_⟩
  · have ex (p : ℕ) (k : p ≤ r + 1) : ∃ u, Koszul.d (coords 0 r).val u = fun T => if #T = p then E.of (n + 1 : ℤ) (v T) else 0 := by
      refine (GradedComplexes.good_iff_koszul E).1 h (n + 1 - p).toNat p _ ⟨fun T => ?_, fun _ e => ite_eq_right e⟩ (funext fun T => ?_)
      · split
        exacts [V.mem_of_eq (E.mem_deg.2 ⟨_, rfl⟩) (show n + 1 = _ + ∑ _ ∈ T, (1 : ℤ) by simp; omega), zero_mem _]
      have card {i} (m : i ∈ T) := card_erase_add_one m
      by_cases e : p + 1 = #T
      · refine .trans (sum_congr rfl fun i m => ?_) ((link (n + 1) v T).symm.trans (by simp [z]))
        dsimp only; rw [ite_eq_left (by have := card m; omega)]; rfl
      · refine sum_eq_zero fun i m => ?_
        dsimp only; rw [ite_eq_right (by have := card m; omega)]; simp
    choose! u e using ex
    choose w k using fun m : V => E.mem_deg.1 (mem n m)
    refine ⟨fun T => w (u (#T + 1) T), funext fun T => E.injective (n + 1 : ℤ) ?_⟩
    have := (congrFun (e #T (by simpa using T.card_le_univ)) T).trans (ite_eq_left rfl)
    rw [link, ← same (n + 1 : ℤ) _ (E.mem_deg.2 ⟨v T, rfl⟩), ← this]
    refine .trans (sum_congr rfl fun i m => ?_) (map_sum (P (n + 1 : ℤ)) _ T).symm
    dsimp only; rw [k, card_erase_add_one m, ← part n _ _ ((coords 0 r).mem i)]
    first | exact (map_zsmul (P _) ..).symm | exact (map_zsmul_unit (P _) ..).symm
  · rintro ⟨u, rfl⟩
    refine funext fun T => E.injective (n + 1 + 1 : ℤ) ?_
    simp [link]

variable [BigLength R]

variable (𝔸 M) in
def defect (a b c : G) : ℝ≥0∞ := ParametrisedFamilies.gauge R (kos 𝔸 M b c).ker (kos 𝔸 M a b).range

def colength (f : F ⟶ N) (a : G) : ℝ≥0∞ := ParametrisedFamilies.gauge R ⊤ (f.app a).hom.range

theorem colength_onKoszulIndex (f : F ⟶ N) : ParametrisedFamilies.gauge R ⊤ (onKoszulIndex r f a).range = 2 ^ (r + 1) * colength f a := by
  rw [LinearMap.range_compLeft, ← pi_top .univ, QuaternionForms.Gauge.pi]; simp [colength]

theorem gauge_ker_le (f : F ⟶ N) :
    ParametrisedFamilies.gauge R (kos 𝔸 N b c).ker ((onKoszulIndex r f a).range.map (kos 𝔸 N a b)) ≤ defect 𝔸 N a b c + 2 ^ (r + 1) * colength f a := by
  rw [← colength_onKoszulIndex]
  exact ((ParametrisedFamilies.gauge R).triangle ..).trans (add_le_add le_rfl (by rw [(kos 𝔸 N a b).range_eq_map]; exact (ParametrisedFamilies.gauge R).map_le ..))

theorem colength_le (f : F ⟶ N) : colength f b ≤ defect 𝔸 N a b c + 2 ^ (r + 1) * colength f a := by
  refine le_trans ((ParametrisedFamilies.gauge R).mono (fun m _ => ?_) ?_) (((ParametrisedFamilies.gauge R).map_le (.proj univ) _ _).trans (gauge_ker_le f))
  · refine ⟨Pi.single univ m, funext fun T => (kos_apply ..).trans (sum_eq_zero fun i _ => ?_), by simp⟩
    rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_univ i) (notMem_erase i T)).symm]; simp
  · rintro _ ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, (congrFun (kos_onKoszulIndex f v) univ).symm⟩

theorem defect_kernel_le {i : K ⟶ F} {f : F ⟶ N} (e : ∀ a, Function.Exact (i.app a) (f.app a)) (inj : Injective (i.app c))
    (h : Function.Exact (kos 𝔸 F a b) (kos 𝔸 F b c)) (k : Function.Exact (kos 𝔸 F b c) (kos 𝔸 F c d)) :
    defect 𝔸 K b c d ≤ defect 𝔸 N a b c + 2 ^ (r + 1) * colength f a := by
  rw [defect, ← (ParametrisedFamilies.gauge R).map_eq (f := onKoszulIndex r i c) inj.comp_left]
  refine le_trans ((ParametrisedFamilies.gauge R).mono ?_ ?_) (((ParametrisedFamilies.gauge R).map_le (kos 𝔸 F b c) _ _).trans (((ParametrisedFamilies.gauge R).comap_le (onKoszulIndex r f b) _ _).trans (gauge_ker_le f)))
  · rintro _ ⟨v, z : _ = _, rfl⟩
    obtain ⟨u, w⟩ := (k (onKoszulIndex r i c v)).1 (by rw [kos_onKoszulIndex, z, map_zero])
    exact ⟨u, (kos_onKoszulIndex f u).trans (w ▸ funext fun _ => (e c).apply_apply_eq_zero _), w⟩
  · rintro _ ⟨u, ⟨_, ⟨w, rfl⟩, q⟩, rfl⟩
    choose v p using fun T => (e b ((u - kos 𝔸 F a b w) T)).1 (congrFun (show onKoszulIndex r f b (u - _) = 0 by rw [map_sub, ← kos_onKoszulIndex, q, sub_self]) T)
    exact ⟨_, ⟨v, rfl⟩, by rw [← kos_onKoszulIndex, show onKoszulIndex r i b v = _ from funext p, map_sub, h.apply_apply_eq_zero, sub_zero]⟩

variable (𝔸) in
theorem exists_defect {A : Type*} [Category A] [Abelian A] (M : GrMod 𝒜 A) (a b c : G) : ∃ H : A, ∀ {R : Type} [Ring R] [BigLength R]
    (E : A ⥤ ModuleCat.{0} R) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E], defect 𝔸 (M.map E) a b c = elen (E.obj H) := by
  have := Abelian.hasFiniteBiproducts (C := A)
  let D (a b) : (⨁ fun _ : KoszulIndex r => M.obj a) ⟶ ⨁ fun _ : KoszulIndex r => M.obj b :=
    biproduct.lift fun T => ∑ i ∈ T, Koszul.sign i T • biproduct.π _ (T.erase i) ≫ M.act a b (𝔸.x i)
  refine ⟨Limits.image (kernel.ι (D b c) ≫ cokernel.π (D a b)), fun {R} _ _ E _ _ _ => ?_⟩
  let s (a) : E.obj (⨁ fun _ : KoszulIndex r => M.obj a) ≃ₗ[R] KoszulIndex r → (M.map E).obj a := ((E.mapBiproduct fun _ : KoszulIndex r => M.obj a) ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv
  have val (a v T) : s a v T = E.map (biproduct.π _ T) v := by
    rw [← biproduct.lift_π (fun T => E.map (biproduct.π (fun _ : KoszulIndex r => M.obj a) T)) T, ← Iso.hom_inv_id_assoc (ModuleCat.biproductIsoPi _) (biproduct.π _ T),
      ModuleCat.biproductIsoPi_inv_comp_π]; rfl
  have comm (a b v) : kos 𝔸 (M.map E) a b (s a v) = s b (E.map (D a b) v) := funext fun T => by
    rw [val, ← ModuleCat.comp_apply, ← E.map_comp]; rw [kos_apply]; simp only [val]; simp [D]
  have k := ((ShortComplex.exact_kernel (D b c)).map E).moduleCat_range_eq_ker
  have l := ((ShortComplex.exact_cokernel (D a b)).map E).moduleCat_range_eq_ker
  dsimp at k l
  rw [← imageLength_of_epi (E.map (factorThruImage _)), ← imageLength_comp_mono _ (E.map (image.ι _)), ← E.map_comp, image.fac, E.map_comp, erank, ModuleCat.hom_comp,
    LinearMap.range_comp, ParametrisedFamilies.moduleLength_map, ← l, k, ← ker_mkQ (E.map (D a b)).hom.range, ← ParametrisedFamilies.moduleLength_map]
  refine ((ParametrisedFamilies.gauge R).comap_eq (f := (s b).toLinearMap) (s b).surjective _ _).symm.trans (congrArg₂ (ParametrisedFamilies.gauge R).of ?_ ?_)
  · ext v; change kos 𝔸 (M.map E) b c (s b v) = 0 ↔ _; rw [comm]; exact (s c).map_eq_zero_iff
  · ext v; exact (s a).surjective.exists.trans (exists_congr fun _ => by rw [comm]; exact (s b).injective.eq_iff)

end FormsAsCovers.Sheaf
