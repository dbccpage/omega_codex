import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.FrobeniusLift
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.FormulaLimits
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.ReductionToOrdinary
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.DerivativeOnLine

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square Planes Cells
open Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable {R S T : Set Site}

namespace Cells

@[elab_as_elim] theorem closure_induction_sub {A : Type*} [Ring A] {s : Set A} {P : ∀ x ∈ Subring.closure s, Prop} (mem : ∀ x (m : x ∈ s), P x (Subring.subset_closure m))
    (one : P 1 (one_mem _)) (sub : ∀ {x y} a b, P x a → P y b → P (x - y) (sub_mem a b)) (mul : ∀ {x y} a b, P x a → P y b → P (x * y) (mul_mem a b)) {x} (m) : P x m := by
  have zero : P 0 (zero_mem _) := by simpa using sub _ _ one one
  have neg x a (h : P x a) : P (-x) (neg_mem a) := by simpa using sub _ _ zero h
  exact Subring.closure_induction mem zero one (fun _ _ _ _ a b => by simpa using sub _ _ a (neg _ _ b)) neg (fun _ _ => mul) m

variable {K : Lin} [Tensor K] {u : (K.Map Unit Unit)ˣ} {g : K.Map Unit Unit} {X : K.Sub Unit}

theorem conj_eq (h : (On S).HasMap u.1) (o : (On T).HasMap g) (d : Disjoint S T) : u.1 * g * u⁻¹.1 = g := by
  rw [Units.mul_inv_eq_iff_eq_mul]; simpa using (Gauss.commute_each h (On.mono o d.subset_compl_left)).eq

theorem image_unit (h : (On Rᶜ).HasMap u.1) (o : On R X) : u.1.image X = X := by
  simpa using Gauss.image_each h (Lin.Map.isUnit_iff.1 u.isUnit) (X := X) (by simpa)

omit [Tensor K] in
theorem preimage_unit (u : (K.Map Unit Unit)ˣ) (X) : u.1.preimage X = u⁻¹.1.image X := by rw [Lin.Map.image, graph_inv, relImage_relSymm]; rfl

theorem image_conj (h : (On Rᶜ).HasMap u.1) (o : On R X) (e : g.image X = X) : (u.1 * g * u⁻¹.1).image X = X := by
  simp only [Lin.Map.mul_eq_comp, Lin.Map.image_comp, image_unit (hasMap_inv h) o, e, image_unit h o]

theorem excess_conj_preimage_le {α : Type} {s : Finset α} {Y : α → K.Sub Unit} (g : α → K.Map Unit Unit) (h : (On Rᶜ).HasMap u.1) (x : On R X) (y : ∀ a ∈ s, On R (Y a)) :
    exc X (s.inf fun a => (u.1 * g a * u⁻¹.1).preimage (Y a)) ≤ exc X (s.inf fun a => (g a).preimage (Y a)) := by
  refine le_trans (excess_mono₃ (by rw [preimage_unit, inv_inv, image_unit h x]) (Finset.le_inf fun a m => ?_)) (u⁻¹.1.excess_preimage_le₄ ..)
  simp only [Lin.Map.mul_eq_comp, Lin.Map.preimage_comp]
  rw [preimage_unit u, image_unit (hasMap_inv h) (y a m)]
  exact Lin.Map.preimage_mono _ (Finset.inf_le m)

theorem UnitOn.exists_value [ValuedField K] (h : UnitOn S u) :
    ∃ v : (K.Res.Map Unit Unit)ˣ, HasValue red.toSpec u.1 v.1 ∧ HasValue red.toSpec u⁻¹.1 v⁻¹.1 ∧ (On S).HasMap v.1 := by
  obtain ⟨v, a⟩ := exists_hasValue h.2; obtain ⟨w, b⟩ := exists_hasValue h.3
  exact ⟨⟨v, w, (a.comp b).unique (by rw [← Lin.Map.mul_eq_comp, u.mul_inv]; exact .one), (b.comp a).unique (by rw [← Lin.Map.mul_eq_comp, u.inv_mul]; exact .one)⟩,
    a, b, show On S v.graph from a ▸ red.on h.1⟩

end Cells

namespace HugePrime
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  (Φ : HugePrime Q W) [Q.Saturated] [Q.Interpolation] [HasCopies L]

theorem integralOn_matrix {M} {p : RayPrime} (F : Frame W M) {a} (h : Adic.Admissible a) (int : ∀ i u v, p.abv (a i u v) ≤ 1) (c : S.Countable)
    (l : F.sites ⊆ S) : Φ.IntegralOn S p (Φ.baseUltrapowerEmb.onMap (Frobenius.act W F.chart a)) :=
  integralOn_baseUltrapowerEmb c (On.mono (Matrices.on_act _ _ h) l) fun x _ t => by simpa using Frobenius.one_le_rkAt F x.ord_pos h int t

omit [Q.Saturated] [Q.Interpolation] [HasCopies L] in
theorem exists_scaling (D : Series.Shape W) : ∃ d : Φ.Star.Map Unit Unit, d.graph = Φ.named (fun q => (D.scaling q.gen).graph) ∧ (On D.C.sites).HasMap d := by
  have adm (q : RayPrime) : Adic.Admissible fun i => Matrix.diagonal fun k : Fin (D.Mc i) => (q.gen : Fld) ^ k.1 := by
    simpa using (Φ.setting D).admissible_scaling 1 (0, q)
  have o i : (On D.C.sites).HasMap (D.scaling (Φ.p i).gen) := Matrices.on_act _ _ (adm _)
  obtain ⟨d, e, -⟩ := exists_tends Φ.limit _ (.of_on (Finset.countable_toSet _) o) (Φ.eventually_places.mono fun i k _ =>
    NoPole.le_testAt (fun _ t => by
      simpa using! Frobenius.one_le_rkAt D.C k.2 (adm (Φ.p i)) (fun _ u v => by by_cases h : u = v <;> simp [h, pow_le_one₀ (apply_nonneg (Φ.p i).abv _) ((Φ.p i).norm_int_le _)]) t) k.2)
  exact ⟨Φ.diag.onMap d, by rw [← Hom.map_graph, ← e.2], by simpa using! Φ.diag.on (e.on o)⟩

variable [Φ.Bounds] (models : ∀ s, Q.Models W s) (D : Series.Shape W)
include models

theorem exists_tame (r : R.Countable) (d : Disjoint R (Φ.setting D).lines) : ∃ (T : _) (w : ℕ → (Φ.K.Map Unit Unit)ˣ),
    T.Countable ∧ Disjoint R T ∧ (∀ n, UnitOn T (w n)) ∧ ∀ S ⊆ R, ∀ p : RayPrime, ∀ f ∈ Subring.closure {f | (Φ.setting D).Letter p S f}, ∀ k, ∃ g,
      Tends Φ.limit (fun i => f (k, Φ.p i)) g ∧ g.act (ball 0) ≤ ball 0 ∧ (On (S ∪ (Φ.setting D).lines)).HasMap g ∧
        Φ.Tame (R ∪ T) p fun n => w n * g * (w n)⁻¹.1 := by
  have c := (r.union D.P.chart.sites.countable_toSet).union (Φ.setting D).countable_lines
  have apart : Disjoint D.line _ := D.disjoint_second.mono_left fun _ m => .inl (.inr m)
  obtain ⟨T, w, t, e, u, left⟩ := Φ.exists_model models c D.scale_pos D.P (fun _ m => .inl (.inr m)) D.level D.Q D.Q_le fun _ m => .inr (.inl m)
  obtain ⟨T', w', t', e', u', right⟩ := Φ.exists_model models (c.union t) D.scale_pos D.P (fun _ m => .inl (.inl (.inr m))) D.level
    (fun q => (D.Q q).move D.second) (fun q => (Frame.sites_move ..).trans_subset (Set.image_mono (D.Q_le q))) fun _ m => .inl (.inr (.inr m))
  dsimp only [setting] at d e e'
  simp only [Set.disjoint_union_left, Set.disjoint_union_right] at d e e'
  have both := (apart.union_right e'.1.2.1).union_left (e.2.2.symm.union_right e'.2)
  refine ⟨_, fun n => w n * w' n, (D.finite.countable.union t).union ((D.finite.image D.second).countable.union t'),
    (d.1.union_right e.1.1).union_right (d.2.union_right e'.1.1.1), fun n => ((u n).mono Set.subset_union_left).mul ((u' n).mono Set.subset_union_right), fun S l p f m k => ?_⟩
  have conj n g : (w n * w' n).1 * g * (w n * w' n)⁻¹.1 = w n * (w' n * g * (w' n)⁻¹.1) * (w n)⁻¹.1 := by simp [mul_assoc]
  have one {S} : Φ.Tame S p fun n => (w n * w' n).1 * 1 * (w n * w' n)⁻¹.1 := by simpa only [mul_one, Units.mul_inv] using Tame.one
  have sub {S g g'} (a : Φ.Tame S p fun n => (w n * w' n).1 * g * (w n * w' n)⁻¹.1) (b : Φ.Tame S p fun n => (w n * w' n).1 * g' * (w n * w' n)⁻¹.1) :
      Φ.Tame S p fun n => (w n * w' n).1 * (g - g') * (w n * w' n)⁻¹.1 := by simpa only [mul_sub, sub_mul] using a.sub b
  induction m using closure_induction_sub with
  | one => exact ⟨1, .one, by simp, .one, one⟩
  | sub _ _ a b =>
    obtain ⟨g, a, i, o, t⟩ := a; obtain ⟨g', b, i', o', t'⟩ := b
    exact ⟨_, a.sub b, (act_sub_le ..).trans (sup_le i i'), o.sub o', sub t t'⟩
  | mul _ _ a b =>
    obtain ⟨g, a, i, o, t⟩ := a; obtain ⟨g', b, i', o', t'⟩ := b
    exact ⟨_, a.mul b, by grw [act_mul, i', i], o.comp o', by simpa only [mul_assoc, Units.inv_mul_cancel_left] using t.mul t'⟩
  | mem f m => ?_
  obtain ⟨F, le, h, int⟩ | ⟨int, z, z', le, proj⟩ | ⟨int, z, z', le, proj⟩ := m
  · have o := Φ.baseSubspaceEmb.on (On.mono (X := (Frobenius.act W F.chart _).graph) (Matrices.on_act _ F.chart h) le)
    rw [Hom.map_graph] at o
    refine ⟨_, ⟨inferInstance, Hom.map_graph Φ.baseSubspaceEmb.toHom⟩, act_baseSubspaceEmb _, On.inl o, ?_⟩
    simp only [conj, fun n => conj_eq (u' n).1 o (by sites), fun n => conj_eq (u n).1 o (by sites)]
    refine ⟨⟨_, ⟨inferInstance, ?_⟩, (Φ.integralOn_matrix F h int r (le.trans l)).mono Set.subset_union_left⟩, _, inferInstance, fun _ => ?_, rfl⟩
    · simp only [← Hom.map_graph]; rfl
    · rw [← Hom.map_graph]; exact Bounds.far (Φ := Φ) 0 (IsFn.const (P := ⊤) trivial le_top)
  · obtain ⟨g, a, i, o, t⟩ := left int z z' le fun i => proj (k, Φ.p i)
    refine ⟨g, a, i, On.inr (On.inl o), ?_⟩
    simp only [conj, fun n => conj_eq (u' n).1 (On.inl o) both.symm]
    exact t.mono fun _ m => Set.mem_union_right _ (.inl (.inr m))
  obtain ⟨g, a, i, o, t⟩ := right int z z' le fun i => proj (k, Φ.p i)
  refine ⟨g, a, i, On.inr (On.inr o), ?_⟩
  simp only [conj, fun n => conj_eq (g := (w' n).1 * g * (w' n)⁻¹.1) (u n).1 (((u' n).1.comp (On.inl o)).comp (hasMap_inv (u' n).1)) both]
  exact t.mono fun _ m => Set.mem_union_right _ (.inr (.inr m))

theorem nonempty_plain [Frobenius.HasDerivatives] : Nonempty (Series.Plain Φ D) := by
  obtain ⟨Δ⟩ := Frobenius.HasDerivatives.out (Φ.setting D)
  have apart := (Φ.setting D).apart; have off := Δ.apart
  simp only [List.pairwise_cons, List.forall_mem_cons] at apart
  obtain ⟨⟨-, -, a₁, -⟩, ⟨-, a₂, -⟩, -, ⟨a₃, -⟩, -⟩ := apart
  let R := (Φ.setting D).P.sites ∪ (Φ.setting D).C.sites ∪ (Φ.setting D).sources
  have fin : ((Φ.setting D).P.sites ∪ (Φ.setting D).C.sites).Finite := (Finset.finite_toSet _).union (Finset.finite_toSet _)
  have r : R.Countable := fin.countable.union (Φ.setting D).countable_sources
  obtain ⟨T, w, t, e, unit, tame⟩ := Φ.exists_tame models D (r.union Δ.countable)
    (((a₁.union_left a₂).union_left a₃.symm).union_left (Set.disjoint_union_right.1 off).1)
  have : Countable Fld := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let J := {j : Fld × RayPrime × Bool // j.2.1.abv j.1 ≤ 1}
  let U (j : J) := bif j.1.2.2 then (Δ.U j.1.1).1 else (Δ.U j.1.1)⁻¹.1
  choose Ψ mem value using show ∀ j, (Φ.setting D).Intrinsic j.1.2.1 Δ.sites (U j) from
    fun | ⟨(_, p, true), h⟩ => (Δ.intrinsic h).1 | ⟨(_, p, false), h⟩ => (Δ.intrinsic h).2
  choose g tends act on tame using fun j k => tame _ Set.subset_union_right _ _ (mem j k) k
  choose G limit integral using fun j => Φ.exists_tends_pow (g j) (act j)
  obtain ⟨u, S, x, s, unit, conj⟩ := exists_conj _ limit integral unit tame ((r.union Δ.countable).union t) t r (Set.disjoint_union_left.1 e).1
  obtain ⟨v, v₁, v₂, o⟩ := unit.exists_value
  obtain ⟨d, named, od⟩ := Φ.exists_scaling D
  have lifts (j : J) : ∃ Ψ V d S, Lin.Map.graph d = Φ.named (fun q => (D.scaling q.gen).graph) ∧ V * d = d * Ψ ∧
      ValuedField.red V.graph = (v.1 * U j * v⁻¹.1).graph ∧ finitary Ψ.graph ∧ On (D.Y.sites ∪ D.sources)ᶜ Ψ.graph ∧ S.Countable ∧ Φ.IntegralOn S j.1.2.1 Ψ := by
    obtain ⟨V, red, eq⟩ := exists_lift (d := (Φ.setting D).scaling 1) (g := fun i => Ψ j i.1 i) (d' := d) (g' := G j) (value j)
      (fun i => by rw [mul_assoc, (Φ.setting D).scaling_mul (neg_add_cancel 1), mul_one])
      (by rw [point_ultralimit, named]; simp only [Frobenius.Setting.scaling, one_mul, zpow_natCast]; rfl) (by simp only [point_ultralimit, fun k => (tends j k).2, (limit j).2])
    have c {u : (Φ.Star.Map Unit Unit)ˣ} (h : (On Rᶜ).HasMap u.1) : u * d = d * u :=
      u.mul_inv_eq_iff_eq_mul.1 (conj_eq h od (Set.disjoint_compl_left_iff_subset.2 fun _ m => .inl (.inr m)))
    have ou : (On (Φ.setting D).sourcesᶜ).HasMap u.1 := On.mono unit.1 (Set.compl_subset_compl.2 Set.subset_union_right)
    have oG := (ou.comp (On.mono ((limit j).on (on j)) ((Set.disjoint_union_right.1 off).2.union_left a₃).subset_compl_right)).comp (hasMap_inv ou)
    refine ⟨_, u * V * u⁻¹.1, d, S, named, ?_, (v₁.comp red).comp v₂, ⟨_, fin.insert x, On.mono (On.inter (conj j).2 oG) ?_⟩, oG, s, (conj j).1⟩
    · rw [mul_assoc, c (hasMap_inv unit.1), ← mul_assoc, mul_assoc u.1, eq, ← mul_assoc, c unit.1]; rfl
    · exact fun _ m => m.1.imp_right (·.resolve_right m.2)
  have old {X : L.Sub Unit} (o : On (D.P.sites ∪ D.C.sites) X) : On R ((Φ.setting D).old X) := Frobenius.Huge.on_lim fun _ => On.inl o
  have lim {ι : Type} [Finite ι] (A : _ → L.Sub ι) : ValuedField.red (Φ.named A) = (Φ.setting D).lim (A ·.2) := (Φ.frobenius_lim (A ·.2)).symm
  refine ⟨fun a => v * Δ.U a * v⁻¹, fun a => ⟨fun p h => lifts ⟨(a, p, true), h⟩, fun p h => lifts ⟨(a, p, false), h⟩⟩, fun a => ?_, fun a s z => ?_,
    fun s K y z k p l l' => ?_⟩ <;> simp only [lim]
  · exact image_conj o (old (On.inl D.P.on_kernel)) (Δ.image_step a)
  · have : D.Mc.Linear := (fun S : Frobenius.Setting _ W => (inferInstance : S.Mc.Linear)) (Φ.setting D)
    exact image_conj o (old (On.inr D.C.on_polys)) (Δ.image_polys a z)
  replace k a m := On.mono (k a m) (Set.union_subset_union_right _ (Set.subset_union_right (s := D.Y.sites)))
  refine (excess_conj_preimage_le (Δ.U · |>.1) o (old (On.inl D.P.on_polys)) fun a m => (On R).sup (old (On.inl D.P.on_kernel))
    (On.mono (k a m) (Set.union_subset_union_left _ Set.subset_union_right))).trans ?_
  have b := Δ.bound s (On _).top k p l l'
  simp only [inf_top_eq] at b
  refine b.trans_eq ?_
  simp only [Lin.Map.preimage, Lin.Map.image, fun a => Eq.symm ((Φ.setting D).hasValue_ev a), Eq.symm (Φ.setting D).hasValue_blur]; rfl

end HugePrime
end RankTwoForms.Integers
