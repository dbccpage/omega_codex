import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.LocalCohomology
import Gln.GaussianModel.FormsAsCovers.Examples.StructureSheaf

noncomputable section

namespace FormsAsCovers.Tests.Filtration.Mod
open Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes CategoryTheory Limits Transport ModuleCat.Algebra
open scoped ENNReal

variable {P A Λ M : Type} [Ring A] {Y : Space P} {d : ℕ} {F : Filtration Y d A} [Ring Λ] [AddCommGroup M] [Module Λ M] [Module A M] [SMulCommClass A Λ M]
  {z : P → ℝ} (W : F.Mod Λ M) (h : F.Vanishes z)

theorem exists_complete [NeZero d] [Algebra ℚ Λ] (H : Y.Convex) (under : z ∈ Y.under H) (ℓ : QuaternionForms.Gauge Λ) (top : ∀ g : Y.under H, ∃ U ∈ Y.Convex, g ≤ U)
    (fin : ∀ D, ∀ U ∈ Y.Convex, D ≤ U → ℓ (W.N D) ((W.N D).map (DistribSMul.toLinearMap Λ M F.X.1)) ≠ ∞) :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (O : (h.hat.sheaves H R).Formal z), O.IsComplete ∧ ∀ D : Layer z H, ∃ N, O.cone D.g = Cox.ob N ∧
      ∀ g : Y.under H, g.1 ∈ Y.Convex → g.1 - D.g ∈ Y.Convex → N.obj.chi g = (ℓ (W.N g) (W.N (g - D.g))).toReal := by
  have len (D : Layer z H) a : Transport.size ℓ (.of Λ (W.Quot D a)) = _ := (ℓ.top_bot_quotient _).trans (ℓ.top_comap_subtype ..)
  have ne (a : Y.under H) (n : ℕ) : ℓ (W.N a) (W.N (a - n • z)) ≠ ∞ := by
    obtain ⟨U, u, l⟩ := top a
    induction n with
    | zero => simp
    | succ n ih => exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, fin _ U u ((sub_le_self _ (nsmul_nonneg h.nonneg n)).trans l)⟩) ((ℓ.triangle ..).trans
        (add_le_add le_rfl (ℓ.anti_right (Submodule.map_le_iff_le_comap.2 fun _ m => W.mono (le_of_eq (by module)) (W.smul h.mem m)))))
  obtain ⟨ι, _, mem⟩ : ∃ (ι : Type) (_ : Infinite ι), ∀ (D : Layer z H) a, modest ℓ ι (.of Λ (W.Quot D a)) := ⟨ℕ ⊕ Σ p : Layer z H × _, W.Quot p.1 p.2, inferInstance,
    fun D a => ⟨len D a ▸ ne_top_of_le_ne_top (ne a _) (ℓ.anti_right (W.mono (sub_le_sub_left D.le.choose_spec _))),
      Cardinal.mk_le_of_injective (f := fun x => .inr ⟨(D, a), x⟩) fun _ _ => by simp⟩⟩
  obtain ⟨C, ⟨Φ⟩⟩ := exists_lenCat ℚ (modest ℓ ι).FullSubcategory
  let V : W.ExactCoefficientFunctor z H C.enlarge.R := ⟨_, mem, Φ.toFunctor ⋙ C.enlarge.F, fun _ => (C.enlarge.elen_obj _).trans_ne ENNReal.ofReal_ne_top⟩
  obtain ⟨O, e⟩ := V.exists_formal h
  refine ⟨_, _, _, _, O, V.isComplete h under e, fun D => ⟨_, e D, fun g a b => ?_⟩⟩
  refine (chi_of_good (good_twist.2 (by simpa only [zero_smul] using V.good h D a b 0))).trans ((congrArg _ (C.enlarge.elen_obj _)).trans ?_)
  rw [ENNReal.toReal_ofReal (len_nonneg _)]
  exact (len_obj Φ.toFunctor _).trans ((one_mul _).trans (congrArg ENNReal.toReal ((len D (g + 0)).trans (by rw [add_zero]))))

end FormsAsCovers.Tests.Filtration.Mod

namespace FormsAsCovers.Tests.Stage
open Grand Grand.GradedComplexes Grand.Variety Grand.Limit FormsAsCovers.Graph Filter
open QuaternionForms (Rk)

variable {K P : Type} [GaussianFoundations.Laurent.OpField K] [Algebra ℚ K] {d : ℕ} [Meets d P] {u : P → ℝ} (m : u ∈ units P) {S : ℕ → Stage K P}
  (big : ∃ D Q, Near S D Q ∧ 0 < volume (D ⊔ 0)) {φ : ∀ n, (S n).E} (e : ∀ᶠ n in late, ((S n).val · (φ n)) = u) {A : Set P} (h : ∀ p, p ∈ A ↔ u p ≤ 0)

theorem exists_complete (H : ((tower S big).space.onSet A).Convex) (top : ∀ g : Space.under H, ∃ U ∈ ((tower S big).space.onSet A).Convex, g ≤ U)
    (mem : (fun p : A => -u p) ∈ Space.under H) : ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : RamanujanBound.BigLength R)
      (O : ((vanishes m big e h).hat.sheaves H R).Formal fun p => -u p), O.IsComplete ∧ ∀ U : Fin d → P → ℝ, (∀ i, IsDivisor (U i) ∧ U i ∘ (↑) ∈ Space.under H) →
      O.res (fun p => -u p) (Sheaves.op _ (∏ i, .X (U i ∘ (↑))) fun M => (Cox.IsomorphismClass.out M).obj.chi 0) = deg (cl (-u ⊔ 0) * ∏ i, cl (U i)) := by
  have f := isFibre big m e h
  have v := vanishes m big e h
  obtain ⟨R, _, _, _, O, complete, k⟩ := f.fibreMod.exists_complete v H mem Rk top (by rintro D _ ⟨U, ⟨Q, u⟩, rfl⟩; exact f.Rk_ne_top u)
  obtain ⟨N, eq, k⟩ := k ⟨⟨_, mem⟩, v.nonneg, 1, by simp⟩
  obtain ⟨V, ⟨_, n⟩, q⟩ := H.2
  have all := isPower_all (N := N) (Λ := (d.factorial : ℝ)⁻¹ • deg ∘ₗ .mulLeft ℝ (cl (u ⊔ 0))) n.1.isDivisor q ⟨_, mem⟩ fun g a b U div w =>
    (k g a b).trans (by rw [w] at a ⊢; exact (Rk_sub m big e h div a).trans (div_eq_inv_mul ..))
  refine ⟨R, _, _, _, O, complete, fun U k => (congrArg (Sheaves.act _ _ _) eq).trans ((res_top all (Z := -u) ⟨(IsDivisor.of_unit m).neg, mem⟩ k).trans ?_)⟩
  simp [cl_poles m, Nat.factorial_ne_zero]

end FormsAsCovers.Tests.Stage

namespace FormsAsCovers.Tests.Box
open GaussianFoundations.Laurent (Op)
open scoped Grand.Volume
open GaussianFoundations Grand Grand.Limit NumberField Filter FormsAsCovers.Graph FormsAsCovers.Tests.Global FormsAsCovers.Tests.Global.StructureSheafExamples
open FormsAsCovers.Near.Cross (Counts)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {P : Type} [PairPlaces n P]

structure IsStructure {A : Set P} {T : Tests.Sheaves A} (χ : T.Ob → ℝ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld n))) {z : A → ℝ} (O : T.Formal z) : Prop where
  complete : O.IsComplete
  counts : Counts (T.act (T.todd z) χ) (O.cone z) v 1

theorem of_complete {A : Set P} {B : Type} [Ring B] {Y : Tests.Space A} {F : Tests.Filtration Y (2 * frank n - 1 + 1) B} {H} {R : Type} [Ring R] [Algebra ℚ R]
    [RamanujanBound.BigLength R] {u : P → ℝ} {v} (O : (F.sheaves H R).Formal fun p => -u p) (complete : O.IsComplete) (iff : ∀ p, p ∈ A ↔ u p ≤ 0) (pos : -u ⊔ 0 = leg v)
    (num : ∀ U : Fin (2 * frank n - 1) → P → ℝ, (∀ i, IsDivisor (U i) ∧ U i ∘ Subtype.val ∈ Space.under H) →
      O.res (fun p => -u p) (Sheaves.op _ (∏ i, .X (U i ∘ Subtype.val)) fun M => (Cox.IsomorphismClass.out M).obj.chi 0) = Graph.deg (cl (-u ⊔ 0) * ∏ i, cl (U i)))
    (Q : Tests.Sheaves A → Prop) (q : Q (F.sheaves H R)) :
    ∃ T χ, IsComplexes (2 * frank n - 1) T χ ∧ Q T ∧ ∃ O : T.Formal fun p => leg v p.1, IsStructure χ v O := by
  have div {u} : u ∈ (F.sheaves H R).Div ↔ ∃ g : Space.under H, g.1 = u := (F.cox H).mem_div (R := R)
  rw [show (fun p : A => leg v p.1) = fun p : A => -u p from funext fun p => (congrFun pos p.1).symm.trans (max_eq_left (neg_nonneg.2 ((iff p).1 p.2)))]
  refine ⟨_, _, IsComplexes.mk F H R, q, O, complete, fun U d => ?_⟩
  rw [one_mul, ← pos, ← num U fun i => ⟨(d i).1, by obtain ⟨g, e⟩ := div.1 (d i).2; exact e ▸ g.2⟩, Sheaves.Formal.res_apply, Sheaves.op_apply,
    FormsAsCovers.Near.Cross.act_comm]

variable [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {J : Joined L n} (h : Realises P J.numbers (tropical n)) (two : 2 ≤ frank n)
include h two

theorem exists_structure (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld n))) {Q : Tests.Sheaves {p : P | (pair p).chain.z = 0} → Prop}
    (no : ∀ᶠ T in (space {p : P | (pair p).chain.z = 0}).rich, Q T) :
    ∃ T χ, IsComplexes (2 * frank n - 1) T χ ∧ Q T ∧ ∃ O : T.Formal fun p => leg v p.1, IsStructure χ v O := by
  have dim : 2 * frank n = 2 * frank n - 1 + 1 := by omega
  have unit (φ) : (fun p : P => (pair p).val φ) ∈ units P := add_mem ((PairPlaces.chains P).unit _) ((PairPlaces.dets P).unit _)
  have ex := Stage.exist (K := Op J.k.lin) h.computes dim
    (fun u => ⟨fun m => (PairPlaces.exists_exponent m).imp fun _ e => (funext e).symm, fun ⟨φ, e⟩ => e ▸ unit φ⟩)
    fun s => by obtain ⟨E, a, b, f, X, -, -, c, d, -⟩ := J.variety s; exact ⟨E, a, b, f, X, c, d⟩
  obtain ⟨u, m, iff, pos⟩ : ∃ u ∈ units P, (∀ p, p ∈ {p : P | (pair p).chain.z = 0} ↔ u p ≤ 0) ∧ -u ⊔ 0 = leg v := by
    have a (p : P) := mul_nonneg ((pair p).chain.zFin_nonneg v) (GraphBandOrders.step_pos (v := v)).le
    have b (p : P) z := mul_pos (div_pos (GraphBandOrders.step_pos (v := v)) (Nat.cast_pos.2 (NeZero.pos (fdeg n)))) ((pair p).chain.z_nonneg.lt_of_ne' z)
    refine ⟨_, neg_mem (unit_leg (P := P) (v := v)), fun p => ?_, funext fun p => ?_⟩ <;> by_cases z : (pair p).chain.z = 0
    · simpa [pole, leg, z] using a p
    · simpa [pole, leg, z, (pair p).chain.zFin_of_z_pos ((pair p).chain.z_nonneg.lt_of_ne' z)] using b p z
    · simpa [pole, leg, z] using a p
    · simpa [pole, leg, (pair p).chain.zFin_of_z_pos ((pair p).chain.z_nonneg.lt_of_ne' z)] using (b p z).le
  obtain ⟨H, t, c, l, k⟩ := Stage.exists_algebra_convex_divisors_act (K := Op J.k.lin) (U := J.Q ∘ fun p : P => (pair p).val) (Y := space _) (fun _ x => x) no
    (by obtain ⟨s, ne, e⟩ := J.polytope; rw [e]; exact .sup' ne fun φ _ => .of_unit (unit φ))
    (by rw [sup_of_le_left fun _ => J.nonneg _, Stage.volume_eq h.computes dim J.polytope]; exact div_pos J.big (by positivity))
  obtain ⟨t₁, l₁, c₁, n₁⟩ := Stage.exists_near (K := Op J.k.lin) (u := u) (Divisors.unit_mem m)
  obtain ⟨t₂, l₂, c₂, n₂⟩ := Stage.exists_near (K := Op J.k.lin) (u := -u) (Divisors.unit_mem (neg_mem m))
  obtain ⟨t₃, l₃, c₃, n₃⟩ := Stage.exists_near (K := Op J.k.lin) (u := (majorant : P → ℝ)) Divisors.majorant_mem
  obtain ⟨S, has⟩ := ex.stages (((c.union c₁).union (c₂.union c₃)).insert _) (Set.insert_subset m (Set.union_subset (Set.union_subset l l₁) (Set.union_subset l₂ l₃)))
  obtain ⟨big, mem, k⟩ := k S fun u i => has u (.inr (.inl (.inl i)))
  replace n₁ := n₁ S fun u i => has u (.inr (.inl (.inr i)))
  replace n₂ := n₂ S fun u i => has u (.inr (.inr (.inl i)))
  replace n₃ := n₃ S fun u i => has u (.inr (.inr (.inr i)))
  obtain ⟨φ, e⟩ := skolem.1 (has _ (.inl rfl))
  let H' : ((Stage.tower S big).space.onSet {p : P | (pair p).chain.z = 0}).Convex := ⟨_, H, mem, rfl⟩
  have under : (fun p : {p : P | (pair p).chain.z = 0} => -u p) ∈ Space.under H' := ⟨0, ⟨_, n₂, by ext; simp⟩, _, n₁, by ext; simp⟩
  obtain ⟨R, _, _, _, O, complete, num⟩ := Stage.exists_complete m big e iff H' (fun g => by
    obtain ⟨c, ⟨V, ⟨_, a⟩, e⟩, -⟩ := g.2
    obtain ⟨M, le⟩ := Divisors.exists_le a.1
    obtain ⟨M', le'⟩ := Divisors.exists_le mem.choose_spec.1
    refine ⟨_, PointedCone.smul_mem _ (abs_nonneg (M + |c| * M')) ⟨_, n₃, rfl⟩, fun p => ?_⟩
    have e : V p = c * H p + g.1 p := congrFun e p
    have x := mul_le_mul_of_nonneg_left (le' p) (abs_nonneg c)
    have y := mul_le_mul_of_nonneg_right (le_abs_self (M + |c| * M')) (majorant_pos p.1).le
    rw [← abs_mul] at x
    change g.1 p ≤ |M + |c| * M'| * majorant p.1
    linarith [abs_le.1 x, abs_le.1 (le p)]) under
  have z : H'.1 - H ∘ Subtype.val = 0 := sub_self _
  exact of_complete O complete iff pos num Q (k H' (by rw [z]; exact zero_mem _) _ R)

end FormsAsCovers.Tests.Box
