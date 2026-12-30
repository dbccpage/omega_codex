import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits Finset RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational FormsAsCovers.Rate.Fast
open CochainComplex (mappingCone)
open LinearMap (piMap)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Gauged R] {ι κ : Type} [Fintype κ] {M N L : ι → GrMod 𝒜 (ModuleCat.{0} R)} {e e' : G → ℝ≥0∞}
  {n n' : G → G → B → ℝ≥0∞} {a b c : G} {s t σ q : B}
local notation "ℓ" => Gauged.gauge (R := R)

theorem defect_mul (T : Rel M) (m : s ∈ 𝒜 (b - a)) : defect T a c (t * s) ≤ defect T a b s + defect T b c t := by
  simpa only [defect, ← GrMod.act_comp _ m, ModuleCat.hom_comp] using mapsToDefect_comp_le ℓ (T b)

theorem defect_sum (T : Rel M) (s : κ → B) : defect T a b (∑ k, s k) ≤ ∑ k, defect T a b (s k) :=
  (mapDefect_sum_le ℓ univ fun k i => ((M i).act a b (s k)).hom).trans' (congrArg (mapsToDefect ℓ · _ _) (funext fun _ => by simp [ModuleCat.hom_sum])).le

theorem tot_mul (m : s ∈ 𝒜 (b - a)) : tot M a c (t * s) = tot M b c t ∘ₗ tot M a b s := LinearMap.ext fun v => funext fun i => (act_act m t (v i)).symm
@[simp] theorem tot_one : tot M a a 1 = .id := LinearMap.ext fun v => funext fun i => by simp [tot]
@[simp] theorem ratio_one (T : Rel M) : ratio T a a b 1 s = defect T a b s := by rw [ratio, tot_one]; exact (mapsToDefect_eq_comap ℓ).symm

theorem ratio_twist (T : Rel M) (g) : ratio (M := (M · |>.twist g)) (T <| · + g) c a b σ q = ratio T (c + g) (a + g) (b + g) σ q := rfl

theorem Sites.mem_sub (𝒮 : Sites 𝒜) (c : 𝒮.consts) (a : G) : c.1 ∈ 𝒜 (a - a) := (sub_self a).symm ▸ 𝒮.zero c

theorem Sites.Keeps.conj {𝒮 : Sites 𝒜} {T : Rel M} (k : 𝒮.Keeps T) (m : s ∈ 𝒜 (b - a)) (c d : 𝒮.consts) : defect T a b (c * s * d) ≤ defect T a b s := by
  have z a (c : 𝒮.consts) : defect T a a c = 0 := mapsToDefect_eq_zero ℓ (k a c)
  grw [defect_mul T (𝒮.mem_sub d a), defect_mul T m, z, z]; simp

theorem Sites.Keeps.product {𝒮 : Sites 𝒜} {T : Rel M} (k : 𝒮.Keeps T) {J : Type} [Fintype J] {u : J → B} {v : κ → B} {w : J × κ → B} {x} (p : ∀ j, u j ∈ 𝒜 (b - a) ∧ defect T a b (u j) ≤ x)
    (q : ∀ j, v j ∈ 𝒜 (c - b) ∧ defect T b c (v j) ≤ 0) (e : ∀ j, w j = v j.2 * u j.1) (z : J × κ → 𝒮.consts) : defect T a c (∑ j, z j * w j) ≤ Fintype.card J * x := by
  simp only [Fintype.sum_prod_type, e, ← mul_assoc, ← sum_mul]
  refine (defect_sum ..).trans ((sum_le_sum fun j _ => (defect_mul T (p j).1).trans (add_le_add (p j).2 ((defect_sum ..).trans (sum_nonpos fun i _ => ?_)))).trans (by simp))
  simpa using (k.conj (q i).1 (z (j, i)) 1).trans (q i).2

theorem Sites.Keeps.even {𝒮 : Sites 𝒜} {T : Rel M} (k : 𝒮.Keeps T) (m : σ ∈ 𝒜 (a - c)) (n : q ∈ 𝒜 (b - c)) (l : ℕ) :
    ratio T c a b (𝒮.map^[l] σ) (𝒮.map^[l] q) ≤ ratio T c a b σ q := by
  induction l generalizing σ q with
  | zero => rfl
  | succ l ih =>
    obtain ⟨θ, e⟩ := 𝒮.even ![σ, q] (Fin.forall_fin_two.2 ⟨⟨_, m⟩, _, n⟩)
    have fix a : (T a).comap (tot M a a θ.1.1) = T a := (k a θ).antisymm' <| (Submodule.comap_mono (k a θ⁻¹.1)).trans <| by
      rw [← Submodule.comap_comp, ← tot_mul (𝒮.mem_sub ..), ← Subring.coe_mul]; simp
    refine (ih (𝒮.mem m) (𝒮.mem n)).trans ?_
    rw [← show _ * σ * _ = 𝒮.map σ from e 0, ← show _ * q * _ = 𝒮.map q from e 1]
    simp only [ratio, tot_mul (𝒮.mem_sub _ c), tot_mul m, tot_mul n, Submodule.comap_comp, fix]
    exact QuaternionForms.Gauge.comap_le ..

theorem isoDefect_closure_le {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] (T : Submodule R (∀ i, V i)) (i) : projectionDefect ℓ i (QuaternionForms.Gauge.closure ℓ T) ≤ projectionDefect ℓ i T :=
  add_le_add (QuaternionForms.Gauge.anti_right _ (Submodule.map_mono (QuaternionForms.Gauge.le_closure ..))) ((QuaternionForms.Gauge.triangle _ _ (T ⊓ (LinearMap.proj i).ker) _).trans (by
    grw [QuaternionForms.Gauge.inf_inf]; simp))

theorem ratio_closure (T : Rel M) : ratio (M := M) (QuaternionForms.Gauge.closure ℓ <| T ·) c a b σ q = ratio T c a b σ q := by simp [ratio, ← QuaternionForms.Gauge.closure_comap]

theorem Sites.keeps_closure (𝒮 : Sites 𝒜) {T : Rel M} (h : ∀ a (c : 𝒮.consts), defect T a a c = 0) : 𝒮.Keeps (M := M) (QuaternionForms.Gauge.closure ℓ <| T ·) := fun a c => by
  rw [← QuaternionForms.Gauge.closure_comap, QuaternionForms.Gauge.le_closure_iff, QuaternionForms.Gauge.closure_left]; exact (mapsToDefect_eq_comap ℓ).symm.trans (h a c)

def along (f : ∀ i, M i ⟶ N i) (a : G) : (∀ i, (M i).obj a) →ₗ[R] ∀ i, (N i).obj a := piMap fun i => ((f i).app a).hom
def Rel.map (f : ∀ i, M i ⟶ N i) (T : Rel M) : Rel N := fun a => (T a).map (along f a)
def Rel.comap (f : ∀ i, M i ⟶ N i) (T : Rel N) : Rel M := fun a => (T a).comap (along f a)

theorem along_tot (f : ∀ i, M i ⟶ N i) (v) : along f b (tot M a b s v) = tot N a b s (along f a v) := funext fun i => congr($((f i).comm a b s) (v i))

variable (M) in
def spill (c a : G) (σ : B) : ℝ≥0∞ := off ℓ (tot M c a σ)

def kernelCokernelLength (f : ∀ i, M i ⟶ N i) (c a : G) (σ : B) : ℝ≥0∞ :=
  ℓ ((along f a).range.comap (tot N c a σ)) (along f c).range + ℓ (along f a).ker ((along f c).ker.map (tot M c a σ))

@[simp] theorem spill_one : spill M a a 1 = 0 := by simp [spill, off]
@[simp] theorem kernelCokernelLength_one (f : ∀ i, M i ⟶ N i) : kernelCokernelLength f a a 1 = 0 := by simp [kernelCokernelLength]

section
open Submodule QuaternionForms

theorem ratio_comap (f : ∀ i, M i ⟶ N i) (T : Rel N) : ratio (T.comap f) c a b σ q ≤ ratio T c a b σ q :=
  (Gauge.comap_le ℓ (along f c) ..).trans' (Gauge.mono _ (fun _ => by simp [Rel.comap, along_tot]) fun _ => by simp [Rel.comap, along_tot])

theorem le_kernelCokernelLength (f : ∀ i, M i ⟶ N i) (X) : ℓ ((map (along f a) X).comap (tot N c a σ)) ((X.comap (tot M c a σ)).map (along f c)) ≤ kernelCokernelLength f c a σ := by
  refine (Gauge.triangle _ _ ((((map (along f a) X).comap (tot N c a σ)).comap (along f c)).map (along f c)) _).trans (add_le_add ?_ ?_)
  · rw [map_comap_eq, Gauge.inf_self]; exact Gauge.mono_left _ (comap_mono LinearMap.map_le_range)
  rw [Gauge.map_map]
  refine (((Gauge.comap_le ℓ (tot M c a σ) ..).trans (Gauge.sup_sup _ X (along f a).ker X ((along f c).ker.map (tot M c a σ)))).trans (by simp)).trans' (Gauge.mono _ (fun v m => ?_) fun v m => ?_)
  · rw [← comap_map_eq]; exact (along_tot f v).symm.subst (motive := (· ∈ X.map (along f a))) m
  obtain ⟨x, p, _, ⟨y, q, rfl⟩, e⟩ := mem_sup.1 m
  exact mem_sup.2 ⟨v - y, by simpa [← e], y, q, sub_add_cancel ..⟩

theorem ratio_map (f : ∀ i, M i ⟶ N i) (T : Rel M) : ratio (T.map f) c a b σ q ≤ ratio T c a b σ q + kernelCokernelLength f c a σ :=
  (Gauge.triangle ..).trans ((add_le_add (le_kernelCokernelLength f (T a)) ((Gauge.map_le ℓ (along f c) _ ((T b).comap (tot M c b q))).trans'
    (Gauge.anti_right _ (Y := (T.map f b).comap (tot N c b q)) (map_le_iff_le_comap.2 fun v m => ⟨_, m, along_tot f v⟩)))).trans_eq (add_comm ..))

section
variable [Fintype ι] {V W : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] (f : ∀ i, V i →ₗ[R] W i)

theorem gauge_piMap : ℓ (piMap f).ker ⊥ = ∑ i, ℓ (f i).ker ⊥ ∧ ℓ ⊤ (piMap f).range = ∑ i, ℓ ⊤ (f i).range := by
  simp only [← Gauge.pi, pi_univ_bot, pi_top]
  constructor <;> congr 1 <;> ext <;> simp [funext_iff, Classical.skolem]

theorem off_pi : off ℓ (piMap f) = ∑ i, off ℓ (f i) := (congrArg₂ _ (gauge_piMap f).1 (gauge_piMap f).2).trans sum_add_distrib.symm
end

theorem kernelCokernelLength_le_off (f : ∀ i, M i ⟶ N i) : kernelCokernelLength f c a σ ≤ off ℓ (along f c) + off ℓ (along f a) :=
  add_le_add (le_add_left (Gauge.mono_left _ le_top)) (le_add_right (Gauge.anti_right _ bot_le))

theorem kernelCokernelLength_le₂ (f : ∀ i, M i ⟶ N i) : kernelCokernelLength f c a σ ≤ 2 * (spill M c a σ + spill N c a σ) := by
  rw [two_mul]
  refine add_le_add ((gauge_le_map ℓ (tot N c a σ) le_top le_top).trans (add_le_add (le_add_left ?_) (le_add_right (by simp))))
    ((Gauge.triangle _ _ (((along f a).ker.comap (tot M c a σ)).map (tot M c a σ)) _).trans (add_le_add (le_add_left ?_) (le_add_right ((Gauge.map_le ..).trans ?_))))
  · grw [map_comap_le, Gauge.range_left]; exact Gauge.anti_right _ fun _ ⟨v, e⟩ => ⟨_, ⟨v, rfl⟩, e ▸ (along_tot f v).symm⟩
  · rw [map_comap_eq, Gauge.inf_self]; exact Gauge.mono_left _ le_top
  · rw [← Gauge.map_bot]; exact Gauge.mono_left _ (map_le_iff_le_comap.2 fun v m => (along_tot f v).symm.trans m)

def AreExact (f : ∀ i, M i ⟶ N i) (g : ∀ i, N i ⟶ L i) : Prop := ∀ a, (along g a).ker = (along f a).range

theorem exact_app {T : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : T.Exact) (a) : Function.Exact (T.f.app a).hom (T.g.app a).hom :=
  LinearMap.exact_iff.2 ((GrMod.exact_iff _).1 h a).moduleCat_range_eq_ker.symm

theorem areExact {T : ι → ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : ∀ i, (T i).Exact) : AreExact (T · |>.f) (T · |>.g) := fun a => by
  ext v; simpa [along, funext_iff, Classical.skolem] using forall_congr' fun i => exact_app (h i) a (v i)

variable {f : ∀ i, M i ⟶ N i} {g : ∀ i, N i ⟶ L i}

theorem AreExact.ker_le (h : AreExact f g) : ℓ ((along f a).range.comap (tot N c a σ)) (along f c).range ≤ spill L c a σ := by
  rw [← h, ← h, ← Gauge.map_bot]; exact le_add_right (Gauge.mono_left _ (map_le_iff_le_comap.2 fun v m => (along_tot g v).symm.trans m))

theorem AreExact.coker_le (h : AreExact f g) : ℓ (along g a).ker ((along g c).ker.map (tot N c a σ)) ≤ spill M c a σ := by
  rw [h, h, Gauge.range_left]; exact le_add_left (Gauge.anti_right _ fun _ ⟨v, e⟩ => ⟨_, ⟨v, rfl⟩, e ▸ (along_tot f v).symm⟩)

theorem AreExact.spill_le (h : AreExact f g) : spill N c a σ ≤ kernelCokernelLength f c a σ + spill M c a σ + (spill L c a σ + kernelCokernelLength g c a σ) := by
  refine add_le_add ((Gauge.triangle ..).trans (add_le_add (by simpa using le_kernelCokernelLength f ⊥) (le_add_right (by simpa using Gauge.map_le ℓ (along f c) (tot M c a σ).ker ⊥)))) ?_
  refine (Gauge.triangle _ _ ((tot N c a σ).range ⊔ (along g a).ker) _).trans ((add_le_add ?_ ((Gauge.self_sup ..).trans_le (Gauge.anti_right _ LinearMap.map_le_range))).trans_eq (add_assoc ..))
  rw [← Gauge.map_map, Submodule.map_top]
  refine (Gauge.triangle _ _ (((along g a).range.comap (tot L c a σ)).map (tot L c a σ)) _).trans (add_le_add (le_add_left ?_) ((Gauge.map_le ℓ (tot L c a σ) ..).trans' (Gauge.anti_right _ ?_)))
  · rw [map_comap_eq, Gauge.inf_self]; exact Gauge.mono_left _ le_top
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, ⟨v, rfl⟩, along_tot g v⟩

variable {J : Type} [Fintype J] {P : J → ι → GrMod 𝒜 (ModuleCat.{0} R)} {u : ∀ k i, M i ⟶ P k i} {v : ∀ k i, P k i ⟶ M i} (total : ∀ i, ∑ k, u k i ≫ v k i = 𝟙 _)
include total

theorem gauge_total {X Y} {X' Y' : ∀ k, Submodule R (∀ i, (P k i).obj a)} (x : ∀ k, X ≤ comap (along (u k) a) (X' k)) (y : ∀ k, Y' k ≤ comap (along (v k) a) Y) : ℓ X Y ≤ ∑ k, ℓ (X' k) (Y' k) := by
  refine ((Gauge.iSup_le_sum ℓ (fun k => (X' k).map (along (v k) a)) Y).trans (sum_le_sum fun k _ => (Gauge.map_left ..).trans_le (Gauge.anti_right _ (y k)))).trans'
    (Gauge.mono_left _ fun w m => ?_)
  convert sum_mem (t := univ) fun k _ => mem_iSup_of_mem (p := fun k => (X' k).map (along (v k) a)) k (Submodule.mem_map_of_mem (x k m))
  exact funext fun i => by simpa [along, ModuleCat.hom_sum] using congr(($(((GrMod.eval _ _ a).map_sum ..).symm.trans (congrArg _ (total i)))).hom (w i)).symm

theorem spill_total : spill M c a σ ≤ ∑ k, spill (P k) c a σ :=
  (add_le_add (gauge_total total (X := (tot M c a σ).ker) (X' := fun k => (tot (P k) c a σ).ker) (fun k w (m : _ = _) => show _ = _ by rw [← along_tot, m, _root_.map_zero]) fun _ => bot_le)
    (gauge_total total (Y := (tot M c a σ).range) (Y' := fun k => (tot (P k) c a σ).range) (X' := fun _ => ⊤) (fun _ => le_top) fun k _ ⟨w, e⟩ => ⟨_, e ▸ (along_tot (v k) w).symm⟩)).trans sum_add_distrib.ge

theorem ratio_total {T : Rel M} {U : ∀ k, Rel (P k)} (x : ∀ k, T ≤ (U k).comap (u k)) (y : ∀ k, U k ≤ T.comap (v k)) : ratio T c a b σ q ≤ ∑ k, ratio (U k) c a b σ q :=
  gauge_total total (fun k w m => (along_tot (u k) w).subst (motive := (· ∈ U k a)) (x k a m)) fun k w m => (along_tot (v k) w).subst (motive := (· ∈ T b)) (y k b m)
end

theorem off_iso {V W : ModuleCat.{0} R} (f : V ⟶ W) [IsIso f] : off ℓ f.hom = 0 := by simp [off, ModuleCat.ker_eq_bot_of_mono, ModuleCat.range_eq_top_of_epi]

theorem off_eq {V W : ModuleCat.{0} R} (f : V ⟶ W) : off ℓ f.hom = elen (kernel f) + elen (cokernel f) := by
  rw [objectLength_congr (ModuleCat.kernelIsoKer f), objectLength_congr (ModuleCat.cokernelIsoRangeQuotient f), Gauged.eq, Gauged.eq]
  exact (congrArg₂ _ (QuaternionForms.Gauge.top_bot_subtype ..) (QuaternionForms.Gauge.top_bot_quotient ..)).symm

theorem spill_iso (e : ∀ i, M i ≅ N i) : spill M c a σ ≤ spill N c a σ := by
  simpa using spill_total (J := Unit) (u := fun _ i => (e i).hom) (v := fun _ i => (e i).inv) (c := c) (a := a) (σ := σ) (by simp)

variable (M N e n) in
def Across : Prop := ∀ T : Rel M, ∃ U : Rel N, (∀ i a, projectionDefect ℓ i (U a) ≤ projectionDefect ℓ i (T a) + e a) ∧ ∀ c a b σ q, ratio U c a b σ q ≤ ratio T c a b σ q + n c a σ

namespace Across

theorem trans (h : Across M N e n) (k : Across N L e' n') : Across M L (e + e') (n + n') := fun T =>
  let ⟨U, p, q⟩ := h T; (k U).imp fun _ k => ⟨fun i a => by grw [k.1, p, add_assoc]; rfl, by intros; grw [k.2, q, add_assoc]; rfl⟩

variable [Fintype ι]

theorem near (f : ∀ i, M i ⟶ N i) (h : ∀ a, 2 * ∑ i, off ℓ ((f i).app a).hom ≤ e a) (k : ∀ c a σ, kernelCokernelLength f c a σ ≤ n c a σ) : Across M N e n ∧ Across N M e 0 :=
  ⟨fun T => ⟨T.map f, fun i a => (projectionDefect_map_le ℓ).trans (add_le_add le_rfl ((h a).trans'
    (le_mul_of_one_le_of_le one_le_two (single_le_sum (f := fun i => off ℓ ((f i).app a).hom) (by simp) (mem_univ i))))), by intros; grw [ratio_map, k]⟩,
    fun T => ⟨T.comap f, fun _ a => (projectionDefect_comap_le ℓ).trans (add_le_add le_rfl (h a)), by simp [ratio_comap]⟩⟩

theorem null (h : ∀ i, ∃ f : M i ⟶ N i, ∀ a, off ℓ (f.app a).hom = 0) : Across M N 0 0 ∧ Across N M 0 0 := by
  choose f h using h
  exact near f (by simp [h]) fun _ _ _ => (kernelCokernelLength_le_off f).trans (by simp [along, off_pi, h])

theorem iso (e : ∀ i, M i ≅ N i) : Across M N 0 0 := (null fun i => ⟨(e i).hom, fun a => off_iso ((GrMod.eval _ _ a).map (e i).hom)⟩).1
end Across

variable {K K' : ι → GradedComplex 𝒜 R}

abbrev homs (K : ι → GradedComplex 𝒜 R) (j : ℤ) (i : ι) := (naive 𝒜 R j).obj ((HomotopyCategory.quotient _ _).obj (K i))

def homsIso (K : ι → GradedComplex 𝒜 R) (j i) : homs K j i ≅ (K i).homology j := (HomotopyCategory.homologyFunctorFactors _ (.up ℤ) j).app (K i)

def spills (K : ι → GradedComplex 𝒜 R) (c a : G) (σ : B) : ℝ≥0∞ := ⨆ j, spill (homs K j) c a σ

theorem le_spills (K : ι → GradedComplex 𝒜 R) (j) : spill (homs K j) c a σ ≤ spills K c a σ := le_iSup_of_le j le_rfl

theorem exists_long (φ : ∀ i, K i ⟶ K' i) : ∃ (f : ∀ j i, homs K j i ⟶ homs K' j i) (g : ∀ j i, _ ⟶ homs (mappingCone <| φ ·) j i) (d : ∀ j i, _ ⟶ homs K (j + 1) i),
    ∀ j, AreExact (f j) (g j) ∧ AreExact (g j) (d j) ∧ AreExact (d j) (f (j + 1)) :=
  have t i := HomotopyCategory.mappingCone_triangleh_distinguished (φ i)
  ⟨fun j i => ((naive 𝒜 R 0).shift j).map (mappingCone.triangleh (φ i)).mor₁, _, _, fun j => ⟨areExact fun i => (naive 𝒜 R 0).homologySequence_exact₂ _ (t i) j,
    areExact fun i => (naive 𝒜 R 0).homologySequence_exact₃ _ (t i) j _ rfl, areExact fun i => (naive 𝒜 R 0).homologySequence_exact₁ _ (t i) j _ rfl⟩⟩

theorem spills_cone (φ : ∀ i, K i ⟶ K' i) : spills (mappingCone <| φ ·) c a σ ≤ 3 * (spills K c a σ + spills K' c a σ) := iSup_le fun j => by
  obtain ⟨f, g, d, h⟩ := exists_long φ
  grw [(h j).2.1.spill_le, kernelCokernelLength, kernelCokernelLength, (h j).2.1.ker_le, (h j).1.coker_le, (h j).2.2.ker_le, (h j).2.1.coker_le, le_spills K j, le_spills K, le_spills K' j, le_spills K']
  exact le_of_eq (by ring)

theorem exists_near {φ} {u : ∀ i, K i ⟶ K' i} (h : ∀ i, CohomologyBoundedBy φ (mappingCone (u i))) [Fintype ι] (j) : ∃ f : ∀ i, homs K j i ⟶ homs K' j i,
    (∀ a, ∑ i, off ℓ ((f i).app a).hom ≤ 2 * (Fintype.card ι * φ a)) ∧ ∀ c a σ, kernelCokernelLength f c a σ ≤ 6 * (spills K c a σ + spills K' c a σ) := by
  obtain ⟨j, rfl⟩ : ∃ k, k + 1 = j := ⟨_, sub_add_cancel ..⟩
  obtain ⟨f, g, d, e⟩ := exists_long u
  refine ⟨f _, fun a => ?_, fun c a σ => ?_⟩
  · have k j : ℓ (⊤ : Submodule R (∀ i, (homs (mappingCone <| u ·) j i).obj a)) ⊥ ≤ Fintype.card ι * φ a := by
      rw [← Submodule.pi_top .univ, ← Submodule.pi_univ_bot, QuaternionForms.Gauge.pi]
      exact (sum_le_sum fun i _ => (Gauged.eq _).symm.trans_le ((elen_naive_eq_elen_homology ..).trans_le (h i j a))).trans (by simp)
    rw [← off_pi, ← along, off, (e j).2.2, ← (e _).1, two_mul]
    exact add_le_add ((QuaternionForms.Gauge.range_left ..).trans_le ((QuaternionForms.Gauge.anti_right _ bot_le).trans (k _))) ((QuaternionForms.Gauge.map_bot ..).ge.trans ((QuaternionForms.Gauge.mono_left _ le_top).trans (k _)))
  grw [kernelCokernelLength, (e _).1.ker_le, (e j).2.2.coker_le, le_spills _ j, le_spills, spills_cone]
  exact le_of_eq (by ring)

end FormsAsCovers.Summit.Robustness.Exact
