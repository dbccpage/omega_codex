import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.AlgebraicFunctions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.DivisorForms
import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.RegularSequences
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.Defs
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.FormProperties
import Gln.GaussianModel.SteinbergForms.Variety.FunctionField
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.SmallDenominators
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower

noncomputable section
namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Lin.Sub Frac
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open HodgeMetricFramesVote (Approx)
open Filling.Divisor (poles)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {Γ P ι : Type} [Group Γ] {G : DimGroup} [MulAction G P] [Finite ι] {V : Variety K G P} (T : Y.Toric Γ) (v : V.Var)

instance productsUltrapower : Laurent.Products (FieldUltrapower 𝒰 K) := by
  have e : Families.supported (fun _ : ℕ => K) = ⊤ := by unfold Families.supported; congr; ext; exact iff_true_intro Families.supported_of_countable
  obtain ⟨Λ, _⟩ : ∃ Λ : UltraOn (L := fun _ => K) 𝒰 ⊤ (FieldUltrapower 𝒰 K), Λ.Termwise := e ▸ ⟨FieldUltraproduct.ultra _ _, inferInstance⟩
  exact Laurent.products_ultra Λ fun _ => IsRich.out

theorem Frac.move_S {g : ℕ → Γ × SL(n, ℚ_[ℓ])} {D E : Filling.Divisor n} {a : Frac Y 𝒰} (m : a ∈ S Y 𝒰 D)
    (h : ∀ i, ∃ C, ∀ᶠ y in Y.large, Y.weight y (D.mapDomain ((g i).2 • ·)) ≤ C + Y.weight y E) : move T g a ∈ S Y 𝒰 E := fun F p => by
  obtain ⟨_, ⟨c, hc, rfl⟩, w, f, hf, e⟩ := m F p
  obtain ⟨u, k, unit⟩ := exists_units Y 𝒰 (D := fun i => F - F.mapDomain ((g i).2 • ·)) (by simp)
  refine ⟨move T g (of 𝒰 c) * of 𝒰 u, ?_, (w.map _).mul unit, ?_⟩
  · rw [move_of, ← map_mul]; exact ⟨_, fun i => Y.mul_mem' (T.move_mem _ (hc i)) (k i), rfl⟩
  rw [← mul_assoc, ← map_mul, ← e, move_of, ← map_mul]
  refine of_mem_exact (.of_forall fun i => ?_)
  have m := Y.mul_mem (T.move_mem (g i) (hf i)) (k i)
  obtain ⟨⟨B, b⟩, C, h⟩ := And.intro (Y.bounded m) (h i)
  obtain ⟨x, hx, -, q⟩ := T.exists_integral (D := E + F) Set.countable_empty ⟨_, Y.mul_mem (Y.const_mem (Bop.power K (B + C))) m⟩
    (fun _ => by rw [Set.compl_empty]; exact on_univ _) (by
      filter_upwards [b, h] with y b h
      grw [Pi.mul_apply, norm_mul_le, b, Bop.norm_power, ← Real.rpow_add (one_pos.trans Bop.one_lt)]
      exact Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (by simp [Finsupp.mapDomain_add, Filling.Forms.weight] at h ⊢; linarith))
  exact ⟨_, Y.mul_mem' (Y.const_mem (Bop.power K (B + C))⁻¹.1) hx.mem (zero_add _), q.mono fun y q => by simp [q]⟩

structure Mapped where
  pt : Y.Pt → P
  good : Set (Weight Y.Pt)
  isMean {w} : w ∈ good → w.IsMean
  vertex_mem (b r) : (T.vertex b r).mean ∈ good
  map_mem {w} : w ∈ good → ∀ g, w.map (T.move g) ∈ good
  divisor : Filling.Divisor n
  chow : HodgeMetricFramesVote.Chow Y good v.toGround pt divisor
  act : Γ × SL(n, ℚ_[ℓ]) →* G
  onto : Function.Surjective act
  ae_move {w} : w ∈ good → ∀ g, ∀ᶠ y in w.ae, pt (T.move g y) = (act g)⁻¹ • pt y

namespace Mapped
variable {T v} (φ : Mapped T v) {X : K.Sub ι}

open Classical in
def emb (y : Y.Pt) : PartialFieldEmb v.field K := if h : v.Generic (φ.pt y) then (v.exists_emb h).choose else .refl _

theorem emb_const (y) (h : v.const X) : φ.emb y X = X := by
  unfold emb; split_ifs with g; exacts [(v.exists_emb g).choose_spec.1 h, rfl]

theorem emb_K {y F} (g : v.Generic (φ.pt y)) (m : F ∈ v.frames) (ψ) : φ.emb y (F.K v.pt ψ) = F.K (φ.pt y) ψ := by
  simp only [emb, g, ↓reduceDIte]; exact (v.exists_emb g).choose_spec.2 F m ψ

theorem generic (y) : v.Generic (φ.pt y) := φ.chow.isGeneric y

theorem ae_le : {Y.gauss.mean} ⊆ φ.good := Set.singleton_subset_iff.2 φ.chow.le

theorem tendsto (g) : Y.gauss.mean.map (T.move g) ∈ φ.good := φ.map_mem φ.chow.le g

theorem pt_move (g) : ∀ᶠ y in Y.gauss.mean.ae, φ.pt (T.move g y) = (φ.act g)⁻¹ • φ.pt y := φ.ae_move φ.chow.le g

theorem approx (h : v.field X) : Approx Y φ.good (φ.emb · X) := have := Fintype.ofFinite ι; .of_near (fun ε p => by
  obtain ⟨_, h, -⟩ := v.exists_values h (on_univ X)
  obtain ⟨k, F, ψ, R, m, c, d, -⟩ := v.exists_expr_values h p
  refine ⟨fun y => R.relImage (Frame.block F ψ (φ.pt y)), Approx.relImage (Approx.pi fun i => φ.chow.approx (m i).1 (m i).2) R,
    fun w k => have := φ.isMean k; w.le_const fun y => ?_⟩
  have g := φ.generic y
  have b := v.field_block (m · |>.1) ψ
  rw [← (φ.emb y).dist_eq (v.field_of_values h) (v.field.relImage (v.const_le c) b), PHom.map_relImage _ (v.const_le c) b, φ.emb_const y c] at d
  simpa [Frame.block, dist_comm, v.field_K, φ.emb_K g, m] using d.le) le_rfl

theorem emb_move (g) (h : v.field X) : ∀ᶠ y in Y.gauss.mean.ae, φ.emb (T.move g y) X = φ.emb y (v.act (φ.act g)⁻¹ X) := by
  filter_upwards [φ.pt_move g, φ.chow.generic] with y e k
  refine PartialFieldEmb.ext_adjoin (k := v.const) (φ.emb _) ((φ.emb y).comp (v.act (φ.act g)⁻¹) (by exact fun _ _ _ => v.act.mem _)) (fun X c => ?_) (fun ⟨⟨F, m⟩, ψ⟩ => ?_) h
  · exact (φ.emb_const _ c).trans ((congrArg (φ.emb y ·) (v.act_const _ c)).trans (φ.emb_const _ c)).symm
  · change φ.emb _ (F.K v.pt ψ) = φ.emb y (v.act _ (F.K v.pt ψ))
    rw [φ.emb_K (e ▸ k.smul _) m, e, v.act_K _ m, F.K_smul, F.K_smul, φ.emb_K k m]

@[simps] def dominant : Dominant Y v.field := ⟨φ.emb, fun h => .of_near (fun _ p => ⟨_, φ.approx h, by simp [p.le]⟩) φ.ae_le⟩

abbrev pull : Op (FieldUltrapower 𝒰 K) → Frac Y 𝒰 := φ.dominant.pull

theorem move_pull (g : ℕ → _) {X : ℕ → K.Sub _} {f : Op (FieldUltrapower 𝒰 K)} (h : ∀ i, v.field (X i)) (e : ulim 𝒰 X = f.graph) :
    ∃ f' : Op (FieldUltrapower 𝒰 K), f'.graph = ulim 𝒰 (fun i => v.act (φ.act (g i))⁻¹ (X i)) ∧ move T g (φ.pull f) = φ.pull f' := by
  have k {Z : ℕ → K.Sub Unit} {W} (h : ∀ i, v.field (Z i)) (c : v.const W) (e : ulim 𝒰 Z = ulim 𝒰 fun _ => W) :
      ulim 𝒰 (fun i => v.act (φ.act (g i))⁻¹ (Z i)) = ulim 𝒰 fun _ => W :=
    ultralimit_eq_iff.2 ((ultralimit_eq_iff.1 e).congr fun i => by rw [← (v.act (φ.act (g i))⁻¹).dist_eq (h i) (v.const_le c), v.act_const _ c])
  obtain ⟨f', e'⟩ := (Op.exists_graph (Γ := ulim 𝒰 fun i => v.act (φ.act (g i))⁻¹ (X i))).2
    ⟨by simpa [h, e] using k (Z := (X · |>.map .fst)) (fun i => v.field.map (h i)) v.const.top,
      by simpa [h, e] using k (Z := (X · |>.comap .inr)) (fun i => v.field.comap (h i)) v.const.bot⟩
  exact ⟨f', e', φ.dominant.move_pull T φ.chow.le (fun _ => φ.tendsto _) h (fun i => v.act.mem _ (h i)) e e'.symm (fun i => φ.approx (h i))
    fun i => φ.emb_move _ (h i)⟩

variable {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} (h : v.IsForms 𝒰 𝒜) {L L' : 𝒜.Line} {f : Op (FieldUltrapower 𝒰 K)} {a : Frac Y 𝒰}

theorem pull_apart {α : Type*} [MulAction Laurent.Sym α] {z : α} (m : f ∈ opsIn 𝒰 v.field) : φ.pull f ⫫ z ↔ f ⫫ z :=
  ⟨(·.of fun g e => φ.dominant.pull_inj (show v.field.upow 𝒰 (g • f).graph from Op.graph_smul (x := f) g ▸ SubField.perm_mem _ g m) m ((φ.dominant.pull_smul g m).trans e)),
    (·.of fun g e => by rw [← φ.dominant.pull_smul g m, e])⟩

def Hom (L L' : 𝒜.Line) : Submodule ℤ (Frac Y 𝒰) :=
  (((𝒜.Hom L L').comap (opsIn 𝒰 v.field).subtype.toAddMonoidHom).map (φ.dominant.hom 𝒰).toAddMonoidHom).toIntSubmodule

include h in
theorem mem_hom : a ∈ φ.Hom L L' ↔ ∃ f ∈ 𝒜.Hom L L', φ.pull f = a := ⟨fun ⟨f, m⟩ => ⟨f, m⟩, fun ⟨f, m⟩ => ⟨⟨f, h.field m.1⟩, m⟩⟩

abbrev data : Data (Frac Y 𝒰) where
  S Ψ := S Y 𝒰 (poles n Ψ)
  one_mem := by simpa using exact_le one_exact
  mul_mem' {Ψ Φ Θ _ _} a b l := S_mono (mul_S a b (map_add ..).symm) (by simp only [Divisor.poles_apply]; gcongr; exact l _)
  smul_mem := smul_S
  nonneg m ne := by simpa [Pi.le_def] using deg_nonneg m ne
  Line := 𝒜.Line
  IsLine := 𝒜.IsLine
  width L k := 𝒜.width L ((), k)
  Hom := φ.Hom
  apart_pi d := (Rows.apart_line.2 (lies_pi.2 fun k => Rows.apart_line.1 (d k).symm)).symm
  isLine_one := 𝒜.isLine_one
  isLine_mul l e d := Rows.isLine_mul l e d
  isLine_smul := 𝒜.isLine_smul
  width_mul L E := by rw [𝒜.width_mul]; rfl
  width_smul g L := by rw [𝒜.width_smul]
  comp := by
    simp only [φ.mem_hom h]
    rintro _ _ _ _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩
    exact ⟨_, 𝒜.comp_mem a b, φ.dominant.pull_mul (h.field a) (h.field b)⟩
  smul_hom := by
    simp only [φ.mem_hom h]
    rintro _ _ _ g ⟨f, a, rfl⟩
    exact ⟨_, 𝒜.smul_mem g a, φ.dominant.pull_smul g (h.field a)⟩
  twist' := by
    simp only [φ.mem_hom h]
    rintro _ _ _ _ ⟨f, a, rfl⟩ l d
    exact ⟨f, Rows.twist a l (by simpa [φ.pull_apart (h.field a)] using d) rfl rfl, rfl⟩
  exists_line' w := (𝒜.exists_line (w ·.2)).imp fun _ h => ⟨h.1, by rw [h.2]⟩
  exists_unit' l l' w := have ⟨f, m, u⟩ := 𝒜.exists_unit l l' (w ·.2); ⟨_, (φ.mem_hom h).2 ⟨f, m, rfl⟩, φ.dominant.isUnit_pull (h.field m) u⟩
  inv_hom := by
    simp only [φ.mem_hom h]
    rintro _ _ _ ⟨f, a, rfl⟩ u w
    obtain ⟨g, b, e⟩ := 𝒜.regular a (funext (congrFun w ·.2))
    refine ⟨g, b, u.mul_left_cancel (u.mul_right_cancel ?_)⟩
    rw [mul_inv u, one_mul, ← φ.dominant.pull_mul (h.field a) (h.field b), ← φ.dominant.pull_mul (h.field (𝒜.comp_mem a b)) (h.field a), e]

def line (g : ℕ → Γ × SL(n, ℚ_[ℓ])) : 𝒜.Line →* 𝒜.Line := h.translate.choose fun i => (φ.act (g i))⁻¹

@[simp] theorem one_line (L) : φ.line h 1 L = L := by simpa [line, ← Pi.one_def] using h.translate.choose_spec.1 L

theorem mul_line (g g' L) : φ.line h (g * g') L = φ.line h g (φ.line h g' L) := by simp [line, ← h.translate.choose_spec.2.1, Pi.mul_def]

theorem move_hom (g) (m : a ∈ φ.Hom L L') : move T g a ∈ φ.Hom (φ.line h g L) (φ.line h g L') := by
  rw [φ.mem_hom h] at m
  obtain ⟨f, m, rfl⟩ := m
  obtain ⟨X, -, k, e⟩ := h.field m
  obtain ⟨f', e', q⟩ := φ.move_pull g k e
  exact (φ.mem_hom h).2 ⟨f', (h.translate.choose_spec.2.2 _).2 _ _ f m f' ⟨X, k, e.symm, e'⟩, q.symm⟩

def toMove (g : ℕ → Γ × SL(n, ℚ_[ℓ])) (k : ∀ {Ψ a}, a ∈ S Y 𝒰 (poles n Ψ) → move T g a ∈ S Y 𝒰 (poles n Ψ)) : (φ.data h).Move where
  perm := 1
  ring := move T g
  line := φ.line h g
  injective := move_injective T g
  ring_smul := by simp [move_smul]
  line_smul s L := by simpa [line] using ((h.translate.choose_spec.2.2 _).1 L).2.2.2 s
  form := k
  isLine := ((h.translate.choose_spec.2.2 _).1 _).1
  width L := funext fun _ => congrFun ((h.translate.choose_spec.2.2 _).1 L).2.1 _
  hom_iff := ⟨fun m => ⟨_, by simpa [← mul_line] using φ.move_hom h g⁻¹ m, by simp [← mul_move]⟩, fun ⟨_, m, e⟩ => e ▸ φ.move_hom h g m⟩

def shift (g : ℕ → Γ) : (φ.data h).Move := φ.toMove h (g ·, 1) fun m => move_S T m fun _ => ⟨0, by simp [← Function.id_def]⟩

end Mapped
end SteinbergForms.Cover
