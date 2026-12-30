import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Corank
import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace RamanujanBound.Enlarge
open CategoryTheory Limits Filter Topology
open scoped ENNReal Classical ModuleCat.Algebra

abbrev 𝒰 : Filter ℕ := hyperfilter ℕ
variable {K : Type} [Field K]

def germMap {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (φ : ℕ → M →ₗ[K] N) : Germ 𝒰 M →ₗ[K] Germ 𝒰 N where
  toFun := Germ.map' (fun x i => φ i (x i)) fun _ _ h => h.mono fun i => congrArg (φ i)
  map_add' x y := Germ.inductionOn₂ x y fun _ _ => congrArg Germ.ofFun (funext fun i => (φ i).map_add ..)
  map_smul' _ x := x.inductionOn fun _ => congrArg Germ.ofFun (funext fun i => (φ i).map_smul ..)

variable (K) {B : Type*} [Category.{0} B] [Abelian B] [Linear K B] {ι : Type} (P : ι → B) {X Y Z : B} {a b c : ℕ → ι}

abbrev Maps (a b : ℕ → ι) := ∀ i, P (a i) ⟶ P (b i)
abbrev V (Z : B) := Germ 𝒰 (∀ a, P a ⟶ Z)

def freeAct (Z : B) : FreeAlgebra K (Σ a b, Maps P a b) →ₐ[K] Module.End K (V P Z) := FreeAlgebra.lift K fun f =>
  germMap fun i => LinearMap.single K (fun a => P a ⟶ Z) (f.1 i) ∘ₗ Linear.leftComp K Z (f.2.2 i) ∘ₗ LinearMap.proj (f.2.1 i)

def Alg := RingQuot fun x y => ∀ Z, freeAct K P Z x = freeAct K P Z y
instance : Ring (Alg K P) := inferInstanceAs (Ring (RingQuot _))
instance : Algebra K (Alg K P) := inferInstanceAs (Algebra K (RingQuot _))

def Alg.mk : FreeAlgebra K (Σ a b, Maps P a b) →ₐ[K] Alg K P := RingQuot.mkAlgHom K _
def act (Z : B) : Alg K P →ₐ[K] Module.End K (V P Z) := RingQuot.liftAlgHom K ⟨freeAct K P Z, fun _ _ h => h Z⟩
instance : Module (Alg K P) (V P Z) := .compHom _ (act K P Z).toRingHom

variable {P}

theorem mk_smul (r) (v : V P Z) : Alg.mk K P r • v = freeAct K P Z r v := congr($(RingQuot.liftAlgHom_mkAlgHom_apply K (freeAct K P Z) _ r) v)

theorem Alg.ext {r s : Alg K P} (h : ∀ Z (v : ℕ → ∀ a, P a ⟶ Z), r • (v : V P Z) = s • (v : V P Z)) : r = s := by
  obtain ⟨r, rfl⟩ : ∃ x, Alg.mk K P x = r := RingQuot.mkAlgHom_surjective K _ r
  obtain ⟨s, rfl⟩ : ∃ x, Alg.mk K P x = s := RingQuot.mkAlgHom_surjective K _ s
  exact RingQuot.mkAlgHom_rel K fun Z => LinearMap.ext fun v => v.inductionOn fun v => by simpa only [mk_smul] using h Z v

def ρ (f : Maps P a b) : Alg K P := Alg.mk K P (FreeAlgebra.ι K ⟨a, b, f⟩)

theorem ρ_smul (f : Maps P a b) (v : ℕ → ∀ a, P a ⟶ Z) :
    ρ K f • (v : V P Z) = Germ.ofFun (β := ∀ a, P a ⟶ Z) fun i => Pi.single (a i) (f i ≫ v i (b i)) := by
  rw [ρ, mk_smul, freeAct, FreeAlgebra.lift_ι_apply]; rfl

theorem ρ_mul (f : Maps P a b) (g : Maps P b c) : ρ K f * ρ K g = ρ K fun i => f i ≫ g i := Alg.ext K (by simp [mul_smul, ρ_smul])
theorem ρ_zero : ρ K (fun _ => 0 : Maps P a b) = 0 := Alg.ext K fun _ _ => by simp [ρ_smul]; rfl

theorem ρ_add (f g : Maps P a b) : ρ K (fun i => f i + g i) = ρ K f + ρ K g :=
  Alg.ext K fun _ _ => by simp [add_smul, ρ_smul, Pi.single_add]; rfl

theorem ρ_congr {f g : Maps P a b} (h : ∀ᶠ i in 𝒰, f i = g i) : ρ K f = ρ K g :=
  Alg.ext K fun _ _ => by rw [ρ_smul, ρ_smul]; exact Germ.coe_eq.2 (h.mono fun i e => by simp only [e])

theorem germMap_smul (g : X ⟶ Y) (r : Alg K P) (v : V P X) :
    letI φ := germMap fun _ => LinearMap.piMap fun a => Linear.rightComp K (P a) g
    φ (r • v) = r • φ v := by
  obtain ⟨r, rfl⟩ : ∃ x, Alg.mk K P x = r := RingQuot.mkAlgHom_surjective K _ r
  simp only [mk_smul]
  induction r using FreeAlgebra.induction generalizing v with
  | grade0 => simp
  | grade1 f =>
    simp only [freeAct, FreeAlgebra.lift_ι_apply]
    refine v.inductionOn fun v => congrArg Germ.ofFun (funext₂ fun i a => ?_)
    rcases eq_or_ne a (f.1 i) with rfl | h <;> simp [*]
  | mul _ _ a b => simp [a, b]
  | add _ _ a b => simp [a, b]

variable (P) in
@[reducible] def homs : B ⥤ ModuleCat.{0} (Alg K P) where
  obj Z := .of _ (V P Z)
  map g := ModuleCat.ofHom ⟨(germMap fun _ => LinearMap.piMap fun a => Linear.rightComp K (P a) g).toAddHom, germMap_smul K g⟩
  map_id _ := by ext v; exact v.inductionOn fun v => congrArg Germ.ofFun (funext₂ fun _ _ => Category.comp_id _)
  map_comp _ _ := by ext v; exact v.inductionOn fun v => congrArg Germ.ofFun (funext₂ fun _ _ => (Category.assoc ..).symm)

instance : (homs K P).Additive := ⟨by
  intros; ext v; exact Germ.inductionOn v fun v => congrArg Germ.ofFun (funext₂ fun _ _ => Preadditive.comp_add ..)⟩

instance : (homs K P).Linear K := ⟨fun {X Y} f k => by
  ext v
  refine .trans ?_ congr($((act K P Y).commutes k) ((homs K P).map f v)).symm
  exact Germ.inductionOn v fun v => congrArg Germ.ofFun (funext₂ fun _ _ => Linear.comp_smul ..)⟩

theorem homs_exact (S : ShortComplex B) (h : ∀ a (x : P a ⟶ S.X₂), x ≫ S.g = 0 → ∃ y, y ≫ S.f = x) : (S.map (homs K P)).Exact := by
  choose! y h using h
  refine (ShortComplex.moduleCat_exact_iff _).2 fun v => Germ.inductionOn v fun v z => ⟨Germ.ofFun fun i a => y a (v i a), Germ.coe_eq.2 ?_⟩
  exact (Germ.coe_eq.1 z).mono fun i z => funext fun a => h a _ (congrFun z a)

variable [ELength B] {M N L : Type} [AddCommGroup M] [Module (Alg K P) M] [AddCommGroup N] [Module (Alg K P) N] [AddCommGroup L]
  [Module (Alg K P) L]

def limCor (f : Maps P a b) : ℝ≥0∞ := ((hyperfilter ℕ).map fun i => cor (f i)).lim
theorem tendsto_cor (f : Maps P a b) : Tendsto (fun i => cor (f i)) 𝒰 (𝓝 (limCor f)) := ((hyperfilter ℕ).map fun i => cor (f i)).le_nhds_lim

variable (P) in
structure Killer (b : ℕ → ι) (x : M) where
  a : ℕ → ι
  f : Maps P a b
  kills : ρ K f • x = 0

variable (P) in
def order (b : ℕ → ι) (x : M) : ℝ≥0∞ := ⨅ k : Killer K P b x, limCor k.f

variable (P M) in
def total : ℝ≥0∞ := ⨆ p : (ℕ → ι) × M, order K P p.1 p.2

variable {K}
theorem order_le {x : M} (f : Maps P a b) (h : ρ K f • x = 0) : order K P b x ≤ limCor f := iInf_le_of_le ⟨a, f, h⟩ le_rfl
theorem le_total (b : ℕ → ι) (x : M) : order K P b x ≤ total K P M := le_iSup_of_le (b, x) le_rfl

theorem total_le_add {f : L →ₗ[Alg K P] M} {g : M →ₗ[Alg K P] N} (e : Function.Exact f g) : total K P M ≤ total K P L + total K P N := by
  refine iSup_le fun ⟨b, x⟩ => le_trans ?_ (add_le_add le_rfl (le_total b (g x)))
  refine le_of_le_of_eq (le_iInf fun ⟨a, u, hu⟩ => ?_) ENNReal.add_iInf.symm
  obtain ⟨y, hy⟩ := (e (ρ K u • x)).1 (by simpa using hu)
  refine le_trans (le_of_le_of_eq (le_iInf fun ⟨c, v, hv⟩ => ?_) ENNReal.iInf_add.symm) (add_le_add (le_total a y) le_rfl)
  exact (order_le (fun i => v i ≫ u i) (by rw [← ρ_mul, mul_smul, ← hy, ← map_smul, hv, map_zero])).trans
    (le_of_tendsto_of_tendsto' (tendsto_cor _) ((tendsto_cor v).add (tendsto_cor u)) fun _ => cor_comp_le ..)

theorem add_le_total [Nonempty ι] (h : Closed P) {f : L →ₗ[Alg K P] M} {g : M →ₗ[Alg K P] N} (e : ∀ y, g (f y) = 0) (inj : Function.Injective f)
    (s : Function.Surjective g) : total K P L + total K P N ≤ total K P M := by
  refine ENNReal.iSup_add_iSup_le fun ⟨a, y⟩ ⟨b, z⟩ => ?_
  obtain ⟨x, rfl⟩ := s z
  choose c q hq using fun i => h (a i) (b i) _ (𝟙 _) inferInstance
  refine le_trans (le_iInf fun ⟨d, k, hk⟩ => ?_) (le_total c ((ρ K fun i => q i ≫ biprod.fst) • f y + (ρ K fun i => q i ≫ biprod.snd) • x))
  simp only [smul_add, smul_smul, ρ_mul] at hk
  choose t u v w l using fun i => h.pullback (k i ≫ q i) biprod.inl (biprod.snd ≫ cokernel.π (k i ≫ q i ≫ biprod.snd))
    (by simpa only [Category.assoc] using cokernel.condition (k i ≫ q i ≫ biprod.snd)) (by simp)
  refine (add_le_add (order_le v (inj ?_)) (order_le (fun i => k i ≫ q i ≫ biprod.snd) (by simpa [e] using congr(g $hk)))).trans
    (le_of_tendsto_of_tendsto' ((tendsto_cor _).add (tendsto_cor _)) (tendsto_cor k) fun i =>
      (l i).trans ((cor_comp_le ..).trans (by rw [hq, add_zero])))
  simpa [smul_smul, ρ_mul, reassoc_of% w, ρ_zero] using congr(ρ K u • $hk)

theorem total_pi_le (h : Closed P) (M : ℕ → ModuleCat.{0} (Alg K P)) : total K P (∀ n, M n) ≤ ∑' n, total K P (M n) := by
  refine iSup_le fun ⟨b, x⟩ => ENNReal.le_of_forall_pos_le_add fun ε hε fin => ?_
  obtain ⟨δ, p, hδ⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  choose k hk using fun n => iInf_lt_iff.1 ((le_total b (x n)).trans_lt (ENNReal.lt_add_right (ENNReal.ne_top_of_tsum_ne_top fin.ne n) (p n).ne'))
  choose c g l u w using fun i => h.finset (fun n => (k n).f i) {n ∈ .range i | cor ((k n).f i) ≤ total K P (M n) + δ n}
  refine (order_le g (funext fun n => ?_)).trans (le_of_tendsto' (tendsto_cor g) fun i => (l i).trans ?_)
  · have : ρ K (fun i => u i n ≫ (k n).f i) = ρ K g := ρ_congr K (by
      filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop n), (tendsto_cor _).eventually_le_const (hk n)] with i a b
      exact w i n (by simp [a, b]))
    simp [← this, ← ρ_mul, mul_smul, (k n).kills]
  · refine (Finset.sum_le_sum fun n m => (Finset.mem_filter.1 m).2).trans ((ENNReal.sum_le_tsum _).trans ?_)
    rw [ENNReal.tsum_add]; gcongr

theorem total_homs (h : Closed P) (z : Covers P Z) : total K P (V P Z) = ℓ Z := by
  refine le_antisymm (iSup_le fun ⟨b, v⟩ => ?_) ?_
  · induction v using Germ.inductionOn with | _ x
    choose c u v w l using fun i => h.pullback' (0 : P (b i) ⟶ Z) (x i (b i))
    exact (order_le v (by simp [ρ_smul, ← w]; rfl)).trans (le_of_tendsto' (tendsto_cor v) fun i => (l i).trans (cor_le _))
  · obtain ⟨b, g, hg⟩ := z
    refine le_trans (le_iInf fun ⟨a, f, k⟩ => ?_) (le_total (fun _ => b) (Germ.ofFun fun _ => Pi.single b g : V P Z))
    rw [ρ_smul] at k
    refine ge_of_tendsto (tendsto_cor f) ((Germ.coe_eq.1 k).mono fun i e => ?_)
    exact (le_cor (f i ≫ g) (𝟙 Z) (by simpa using e)).trans ((cor_comp_le ..).trans (by rw [hg, add_zero]))

end RamanujanBound.Enlarge
