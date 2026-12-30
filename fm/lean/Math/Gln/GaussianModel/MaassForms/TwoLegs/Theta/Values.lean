import Gln.GaussianModel.MaassForms.TwoLegs.Theta.Sections
import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.AdeleMatrices
import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Basic
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Line Adelic NumberField.mixedEmbedding
open GaussianFoundations.Ideles (Idele Adele arch site)
open scoped Classical Pointwise

variable {ℓ : ℕ} [Fact ℓ.Prime] {τ : Scale} {F E : Type} [Field F] [NumberField F] [NormedField E] {L k : Lin} [World L] [Tensor k] {𝒱 : Ultrafilter ℕ}
  (Q : Quadratic ℓ E) (𝓦 : Wide τ F L) (hat : Point (FieldUltrapower 𝒱 L) k) (emb : SitedFieldEmbedding L k) (C : Curve k (Shift ℓ) (Plane ℓ))

structure Setting extends AutomorphicFormDictionary Q F where
  le : (𝒱 : Filter ℕ) ≤ atTop
  bridge : Bridge (FieldUltraproduct.ultra 𝒱 _) hat 𝓦.toMatrices z C
  const (α : Type) [Finite α] (X : L.Sub α) : hat (ulim 𝒱 fun _ => X) = emb X
  P₀ : Pattern L (Fin 2 → ℝ)
  δ : ℝ
  balanced : P₀.Balanced δ

variable {Q 𝓦 hat emb C}

theorem isStrip (D : AutomorphicFormDictionary Q F) : IsStrip D.integral := ⟨D.isOpen_integral, D.realAddr_mem, D.isCompact_integral⟩

theorem tendsto_pow (D : AutomorphicFormDictionary Q F) (c : Cl F) : Tendsto (fun m : ℕ => c * (D.π : Cl F) ^ m) atTop (fine F) := tendsto_comap_iff.2 <| by
  simpa [Function.comp_def] using tendsto_atTop_add_const_left _ (Ideles.pos c)
    (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos two_pos (Real.log_pos (one_lt_prime (ℓ := ℓ)))))

theorem tendsto_zpow (D : AutomorphicFormDictionary Q F) (x : Idele F) (j : ℤ) : Tendsto (fun m : ℕ => x * D.π ^ (m + j)) atTop (Ideles.fine F) := tendsto_comap_iff.2 <| by
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_comap_iff.1 (tendsto_pow D (x * (D.π : Cl F) ^ j)))).congr fun m => ?_
  simp only [Function.comp_apply, Ideles.inorm_eq_exp]; congr 2; simp; ring

namespace Setting
variable (S : Setting Q 𝓦 hat emb C) {v w : Plane ℓ} {s ε c : ℝ}

theorem exists_sites : ∃ (R : Set Site) (u : Dial L), R.Countable ∧ Disjoint R u.sites ∧ ∀ y, On R (S.P₀ y) := by
  choose R c o using fun Y : L.Sub Unit => exists_on Y
  have k := S.P₀.finite.countable.biUnion fun Y _ => c Y
  have : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨u, T, l, n, t, d, on⟩ := exists_neutral_label (L := L) (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) k
  exact ⟨_, ⟨u, l, n, T, t, on⟩, k, d, fun y => On.mono (o _) (Set.subset_biUnion_of_mem (u := R) ⟨y, rfl⟩)⟩

def R : Set Site := S.exists_sites.choose
def dial : Dial L := S.exists_sites.choose_spec.choose
theorem spec : S.R.Countable ∧ Disjoint S.R S.dial.sites ∧ ∀ y, On S.R (S.P₀ y) := S.exists_sites.choose_spec.choose_spec

def P : Pattern L (mixedSpace F) := S.P₀.comap S.real

theorem off (y) : On S.dial.sitesᶜ (S.P y) := On.compl (S.spec.2.2 _) S.spec.2.1.symm

def μ (v : Plane ℓ) : L.Sub Unit := if v ∈ S.integral then S.P₀ (re v) else ⊤

theorem marking : Marking S.μ (height S.integral) S.δ := (isStrip _).marking S.balanced

theorem mark_lift (v) : S.P.mark (S.lift v) = S.μ v := if_congr S.mem_integral.symm (congrArg S.P₀ (S.real_arch_lift v)) rfl

theorem on_μ (v) : On S.R (S.μ v) := S.mark_lift v ▸ S.P.class_mark (fun _ => S.spec.2.2 _) _

theorem areBoxes (t : Q.ideles) (j : ℤ) : AreBoxes S.num.toEquiv (fun v => S.μ (t.1 • v)) j fun m => S.P.line (S.idele t * S.π ^ (m + j)) (S.lift 0) :=
  fun m a => by
    simp only [← mark_lift, Pattern.line_toFun, Pattern.mark, LinearEquiv.coe_toEquiv, S.site_mem_integral, S.arch_site, zero_add, ite_and, S.mem_integral]

def V (v : Plane ℓ) : Cl F → ℝ → L.Sub Unit := S.P.box 𝓦.toMatrices S.dial (S.lift v)

def Θ (v : Plane ℓ) (c : Cl F) (s : ℝ) : k.Sub Unit := red hat fun m => S.V v (c * (S.π : Cl F) ^ m) s

variable (ℓ) in
def ball : Set (Plane ℓ) := (exists_compact_mem_nhds (0 : Plane ℓ)).choose

def B : Set (Plane ℓ) := {v | ∀ w, w - v ∈ ball ℓ → S.μ w = ⊤}

theorem far : S.B ∈ cocompact _ := by
  obtain ⟨D, -, h⟩ := S.marking.outer 1 one_pos
  exact mem_cocompact.2 ⟨_, (IsCompact.prod (hasCompactSupport_div D) (exists_compact_mem_nhds (0 : Plane ℓ)).choose_spec.1).image continuous_sub,
    fun v n w b => by_contra fun t => n ⟨(w, w - v), ⟨subset_tsupport _ (one_pos.trans_le (h w t)).ne', b⟩, sub_sub_cancel ..⟩⟩

theorem unmarked (b : v ∈ S.B) : S.P.mark (S.lift v) = ⊤ :=
  (S.mark_lift v).trans (b v (sub_self v ▸ mem_of_mem_nhds (exists_compact_mem_nhds _).choose_spec.2))

theorem small_mem {δ : ℝ} (p : 0 < δ) : ∀ᶠ v in 𝓝 0, ‖arch (S.lift v)‖ ≤ δ ∧ v ∈ S.integral :=
  .and ((Continuous.tendsto (f := fun v => ‖arch (S.lift v)‖) (by fun_prop) 0).eventually_le_const (by simpa)) (S.isOpen_integral.mem_nhds (zero_mem _))

theorem mem_small {x : Adele F} {δ} : x ∈ Ideles.small F 1 δ ↔ ‖arch x‖ ≤ δ ∧ x ∈ Ideles.integral F := by simp [Ideles.small, Ideles.multiples, Ideles.integral]

def Big (c : ℝ) : Prop := ∀ᶠ x in Ideles.fine F, ∀ z, ∀ s > 0,
  c * (s * #(S.P.line x z).support) ≤ count 𝓦.toMatrices (S.P.line x z) s (s * #(S.P.line x z).support / 2)

variable [ExactLines]

theorem on_V (b : v ∈ S.B) (p : 0 < s) (c) : On (S.R ∪ S.dial.sites) (S.V v c s) :=
  (ExactLines.out 𝓦).on_value _ p (by simpa [site] using S.unmarked b) (fun _ => S.P.class_mark S.off _) fun _ => S.P.class_mark (fun _ => S.spec.2.2 _) _

theorem V_unit (b : v ∈ S.B) (p : 0 < s) {u} (m : u ∈ unitsAt F ℓ) (c) : S.V v (c * u) s = S.V v c s :=
  S.P.box_unitsAt (ExactLines.out 𝓦) _ (S.unmarked b) p m (fun _ h => by rw [S.mem_place.1 h]; simp) c

theorem Θ_unit (b : v ∈ S.B) (p : 0 < s) {u} (m : u ∈ unitsAt F ℓ) (c) : S.Θ v (c * u) s = S.Θ v c s := by
  simp only [Θ, mul_right_comm c u, S.V_unit b p m]

variable [Boxes]

theorem exists_isTheta (c0 : 0 ≤ c) (big : S.Big c) (t : Q.ideles) : ∃ O, ∀ j : ℤ, ∀ s > 0,
    IsTheta C emb (fun v => S.μ (t.1 • v)) (height S.integral / modulus t.1) s c (S.R ∪ S.dial.sites) O {v | t.1 • v ∈ S.B}
      fun v => S.Θ (t.1 • v) (S.idele t * (S.π : Cl F) ^ j) s := by
  have H := ExactLines.out 𝓦
  choose! δ p near using Boxes.near 𝓦 S.dial S.P S.off
  refine ⟨fun ε => {v | t.1 • v ∈ ball ℓ ∧ ‖arch (S.lift (t.1 • v))‖ ≤ δ ε ∧ t.1 • v ∈ S.integral}, fun j s s0 => ?_⟩
  have cls (m : ℕ) : S.idele t * (S.π : Cl F) ^ j * (S.π : Cl F) ^ m = ↑(S.idele t * S.π ^ (m + j)) := by simp [add_comm _ j, zpow_add, mul_assoc]
  refine isTheta H S.num_apply S.le S.bridge (S.const Unit) (S.marking.pull t.1) (S.areBoxes t j) s0 (fun _ => S.on_μ _) S.spec.1
    (((tendsto_zpow _ _ j).eventually big).mono fun _ h => h _ s s0) S.dial S.spec.2.1 c0
    (fun ε e => (continuous_const_smul t.1).tendsto' 0 0 (smul_zero _) (inter_mem (exists_compact_mem_nhds _).choose_spec.2 (S.small_mem (p ε e))))
    ((Homeomorph.smul t.1).isClosedEmbedding.tendsto_cocompact S.far) (fun v b _ => S.on_V b s0 _) (fun v b => ?_) fun ε e v b => ?_
  · filter_upwards [(S.P.tendsto_card_support (tendsto_zpow S.toAutomorphicFormDictionary (S.idele t) j) fun _ => S.lift (t.1 • v)).eventually_const_lt S.P.mass_pos] with m n
    rw [cls, V, S.P.box_mk H _ (S.unmarked b) s0, H.rk_value _ s0 (by simpa only [Pattern.line_toFun, site, map_zero, mul_zero, add_zero] using S.unmarked b) fun _ => S.P.class_mark S.off _, Marked.mean,
      expect_congr rfl (g := fun _ => 1 / 2) fun a i => ?_, expect_const (nonempty_iff_ne_empty.2 fun z => by rw [z] at n; simp at n)]
    obtain ⟨x, y⟩ := S.P.mark_ne_top.1 (Marked.mem_support.1 i)
    exact (congrArg rk (ite_eq_left y)).trans (S.balanced.rk_eq _ (not_not.1 (mt (S.balanced.eq_top _) x)))
  filter_upwards [(tendsto_pow S.toAutomorphicFormDictionary (S.idele t * (S.π : Cl F) ^ j)).eventually (near ε e)] with m near a d ⟨close, small, int⟩
  have top := b _ (smul_sub t.1 _ v ▸ close)
  have free : S.P.mark (site (S.idele t * S.π ^ (m + j)) (S.lift 0) (S.num a)) = ⊤ := (S.areBoxes t j m a).trans ((ite_eq_left d).trans top)
  refine ⟨top, (excess_le_dist₂ ..).trans (le_of_eq_of_le ?_ (near _ _ (S.unmarked b) free ?_ s s0))⟩
  · rw [dist_comm, V, cls, S.P.box_mk H _ free s0]
    exact congrArg _ (Box.value_affine H _ s0 free one_ne_zero fun x => by simp [site, mul_add]).symm
  rw [smul_sub, sub_eq_neg_add] at small int
  rw [show site _ _ _ - _ = site (S.idele t * S.π ^ (m + j)) (S.lift (-(t.1 • v))) (S.num a) by simp only [site, map_zero, map_neg]; abel,
    mem_small, S.arch_site, S.site_mem_integral]
  exact ⟨small, d, int⟩

theorem exists_dense : ∃ I : Set S.B, I.Countable ∧ ∀ v : S.B, ∀ ε > 0, ∃ w : I, ∀ᶠ c in fine F, ∀ s > 0, dist (S.V v c s) (S.V w c s) ≤ ε := by
  obtain ⟨I, c, d⟩ := TopologicalSpace.exists_countable_dense S.B
  refine ⟨I, c, fun v ε e => ?_⟩
  obtain ⟨δ, p, near⟩ := Boxes.near 𝓦 S.dial S.P S.off ε e
  obtain ⟨w, i, h⟩ := d.inter_nhds_nonempty (Continuous.tendsto' (f := fun w : S.B => w.1 - v) (by fun_prop) v 0 (sub_self _) (S.small_mem p))
  exact ⟨⟨w, i⟩, near.mono fun c n => n _ _ (S.unmarked v.2) (S.unmarked w.2) (by rw [← map_sub, mem_small]; exact h)⟩

end Setting
end Maass.Legs.Theta
