import Gln.GaussianModel.SteinbergForms.Deformation.Sections.FibreConfiguration
import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.MonomialCount
import Gln.GaussianModel.SteinbergForms.Deformation.Generic.TensorProduct

noncomputable section
namespace SteinbergForms.Deform
open Abelian Sections SteinbergRankThree.Half Theta Topology
open Filter hiding Germ
open GaussianFoundations (Lin Tensor)
open Maass (Scale)
open Fintype (card)
open scoped Classical

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [RankTwoForms.ValuedField K] [SteinbergRankThree.AdicField σ K] {α : Type} [Fintype α]

theorem Series.exists_isPlain (x : Series Ix α) {χ : Germ Ix Ix Cl} (int : χ.IsInt) {w : Ix → ℝ} (p : ∀ i, 0 < w i) {ν : α → ℝ} (o : ∃ a, 0 < ν a) (t) {u} (z : 0 < u) :
    ∃ q : Fibre σ (Option α), x.IsPlain q χ w ν t u := by
  obtain ⟨𝕜, l, pull⟩ := ((eventually_ge_atTop x.field).and int.eventually_pull).exists
  let Row (i : σ) := Σ a, Tube.low w (ν a * σ.N i)
  obtain ⟨v, s⟩ : ∃ v, Sized Row (card Ix) v := by
    have := Tube.vol_pos p
    refine ⟨∑ a, if 0 < ν a then Tube.vol w * ν a ^ card Ix else 0, Finset.sum_pos' (fun _ _ => by split <;> positivity)
      (o.imp fun a h => ⟨by simp, by rw [ite_eq_left h]; positivity⟩), ?_⟩
    simp only [Row, Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum, Finset.sum_div]
    refine tendsto_finsetSum _ fun a _ => ?_
    split_ifs with h
    · exact Tube.tendsto_card_low' p σ.tendsto_cast (tendsto_const_nhds.congr fun i => by simp [(σ.N_pos i).ne']) h
    refine tendsto_const_nhds.congr fun i => ?_
    rw [Finset.eq_empty_of_forall_notMem (s := Tube.low ..) fun d m => h (pos_of_mul_pos_left ((Tube.weight_nonneg p d).trans_lt ((Tube.mem_low p).1 m)) (by simp))]; simp
  let Φ (i) (b : Option α) (f : α → MvPowerSeries Ix Cl) (j : Row i) := if ∀ a ∈ b, a = j.1 then (χ.pull (f j.1)).coeff j.2 else 0
  have le (b i) : Submodule.span 𝕜.int (Φ i b '' x.set 0 (t * σ.N i)) ≤ 𝕜.cube _ 1 := Submodule.span_le.2 <| by
    rintro _ ⟨f, m, rfl⟩ j
    dsimp only [Φ]; split_ifs; swap; simp
    have k := x.mem _ _ f m j.1
    exact ⟨pull _ (fun d => l (k d).1) _, by simpa [← NNReal.coe_le_one] using int.gaussLe_pull le_rfl (f := f j.1) (B := 1) (fun d => by simpa using (k d).2) j.2⟩
  choose g e using fun b i => Coef.exists_columns (le b i) (one_mem _)
  refine ⟨⟨⟨Row, s.poly, s.nonempty, v / u, div_pos s.pos z⟩, g, Empty, Empty.elim, fun b => ⟨𝕜, .of_forall fun i j k => ?_⟩, Empty.rec _⟩,
    Empty.instIsEmpty, (s.tendsto.div_const u).congr fun _ => by ring, (eventually_ge_atTop 𝕜).mono fun 𝕜' h => .of_forall fun i =>
    ⟨.sigmaCongrRight fun _ => .subtypeEquivRight fun _ => Tube.mem_low p, fun b => ?_⟩⟩
  · simpa [Coef.mem_int, ← NNReal.coe_le_one] using le b i ((e b i).le (Submodule.subset_span ⟨k, rfl⟩)) j
  have k (s : Set (Row i → Cl)) : Submodule.span 𝕜'.int (Submodule.span 𝕜.int s : Set (Row i → Cl)) = .span 𝕜'.int s :=
    (Submodule.span_mono Submodule.subset_span).antisymm' (Submodule.span_le.2 fun _ m => by
      induction m using Submodule.span_induction with
      | mem _ m => exact Submodule.subset_span m
      | zero => exact zero_mem _
      | add _ _ _ _ a b => exact add_mem a b
      | smul r _ _ a => exact Submodule.smul_mem _ (⟨r, h r.2.1, r.2.2⟩ : 𝕜'.int) a)
  have := congrArg (fun U : Submodule 𝕜.int _ => Submodule.span 𝕜'.int (U : Set (Row i → Cl))) (e b i)
  simp only [Coef.columns, k] at this
  exact this.trans (by congr 2; ext; simp [Φ]; rfl)

theorem Fibre.Computes.near {p q : Fibre σ (Option α)} {c : Config K α} (h : p.Computes c) [IsEmpty p.Rel] [IsEmpty q.Rel] (n : ∀ θ ≥ 0, p.Near K q θ 0) :
    q.Computes c := fun Y => by
  have e {θ} (o : 0 ≤ θ) {Z : _ → K.Mod Unit} (l : ∀ a, Z a ≤ RankTwoForms.ValuedField.ball 0) : p.cost (RankTwoForms.ValuedField.ball θ) Z = q.cost (RankTwoForms.ValuedField.ball θ) Z :=
    le_antisymm (by simpa using (n θ o).1 le_rfl (by gcongr) l) (by simpa using (n θ o).2 le_rfl (by gcongr) l)
  have s : p.size = q.size := by simpa [Fibre.cost_colength_bot_of_isEmpty] using e zero_le_one (Z := fun _ => ⊥) (by simp)
  have k (Z : _ → K.Sub Unit) : p.corank Z = q.corank Z :=
    congrArg lim (map_congr ((eventually_ge_atTop 0).mono fun θ o => congrArg (· / θ) (e o fun _ => by simp)))
  simpa only [s, k] using h Y

theorem exists_trivial (R B) {r : Width} (pos : r.Pos) : ∃ X : Deformation (Option α) K R B r, (∀ g g', X.fibre g = X.fibre g') ∧
    ∀ g h z (c : Config K α), (∀ a, c.ker a = ⊤) → (X.fibre g h z).Computes c := by
  let p : Fibre σ (Option α) :=
    ⟨⟨fun _ => Unit, ⟨0, by simp⟩, .of_forall fun _ => ⟨()⟩, 1, one_pos⟩, fun _ _ => 0, Empty, fun _ _ => 0, fun _ => .zero, fun _ => .zero⟩
  have free : IsEmpty p.Rel := Empty.instIsEmpty
  have zero (U) : (⊥ : Coef).columns (0 : Matrix Unit Unit Cl) ≤ U := Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => zero_mem U)
  let X : Deformation (Option α) K R B r :=
    { fibre _ _ _ := p, free _ _ _ := free, size_le _ _ _ _ := Nat.one_le_cast.2 B.one_le, scalar _ _ _ := rfl
      invariant _ _ _ _ _ _ _ := .refl .., vertex _ _ _ _ _ _ _ _ _ _ := .refl ..
      frame j _ _ _ _ _ _ _ _ _ := (Fibre.Near.refl ..).mono (by have := pos j; positivity)
      slow _ _ _ _ _ _ _ _ _ _ _ := (Fibre.Near.refl ..).mono (by positivity)
      continuous _ _ _ _ _ _ _ _ _ _ := (Fibre.Near.refl ..).mono (by positivity)
      analytic _ _ _ _ θ _ ε o := by
        refine ⟨⟨p.toSpace, fun _ _ _ => 0, Empty, fun _ _ _ => 0, ⊥, by rintro (_ | _) _ _ _ <;> exact zero_mem _⟩, fun _ _ => (Fibre.ThetaConfigurationLe.refl p θ).mono o.le,
          0, 1, one_pos, fun z m => ⟨fun _ => 0, .zero, (p.le_of_rel (𝕜 := ⊥) _ (by rintro (_ | _) <;> exact .of_forall fun _ => zero _)).mono o.le, ⊥,
          .of_forall fun i => ⟨1, ⟨0, by simp; positivity, by ext; simp [Matrix.one_apply]⟩, fun d u v => ?_, fun _ _ _ => le_trans (le_of_eq ?_) (zero _), Empty.rec _⟩⟩⟩
        · obtain rfl : u = v := rfl
          rw [Matrix.map_apply, Matrix.one_apply_eq, MvPowerSeries.coeff_one]; split <;> simp
        · congr 1; ext; simp [expand, SteinbergRankThree.Half.taylor_const] }
  refine ⟨X, fun _ _ => rfl, fun _ _ _ c h Y => ?_⟩
  have (Z : _ → K.Sub Unit) : p.corank Z = 1 := by
    obtain ⟨R, e, o⟩ := p.exists_chart Z
    have (a : Option α) : SteinbergRankThree.ordMap K R (p.gen a) = 0 := congr($(SteinbergRankThree.ordOp_zero (K := K) R).val)
    rw [p.corank_eq e o]; simp [Fibre.spanned, this]; rfl
  simp only [X, this]
  exact ⟨by simp [h]; rfl, by simpa using (c.count_le_one Y).antisymm (c.count_top.ge.trans (c.count_comap_le (p := id) (q := id) fun b => .inl (h b)))⟩

end SteinbergForms.Deform
