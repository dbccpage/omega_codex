import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.ZeroEstimate.ConjugateIdeals
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Pushforward
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Mixtures

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Hodge.Variety Fibre Upper
open Frobenius (push push_sys)
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {B : Fibre V.const} {M : Multiplicity V} {Γ : Cell F} {m : ℝ}

theorem Upper.mul_le_volume {l : Filter B.Rat} [l.NeBot] {a b : Letters F} {r : ℕ} (v : Γ.Valid V.toPolarised) (f : M.Fills Γ m) (fin : a.Finite V)
    (le : b + Γ.letters ≤ a) (h : ∀ᶠ E in successive l r, ∃ h, B.Order b h ∧ (∀ y ∈ E, Γ.order y ≤ h) ∧ ∀ᶠ y in l, h ⊓ Γ.order y = 0) :
    r * m ≤ a.cls V ⬝ a.cls V := by
  suffices k : ∃ᶠ E in successive l r, ∀ h, B.Order a h → (∀ y ∈ E, Γ.order y ≤ h) → r * m ≤ M.mult a h by
    obtain ⟨E, k, h, o, x, -⟩ := (k.and_eventually h).exists
    replace o := o.mono (le_self_add.trans le)
    exact (k h o x).trans (M.le_volume fin o)
  induction r with
  | zero => exact frequently_pure.2 fun h o _ => by simpa using M.mult_nonneg fin o
  | succ r ih =>
    have k : ∀ᶠ E in successive l r, ∃ h, B.Order b h ∧ (∀ y ∈ E, Γ.order y ≤ h) ∧ ∀ᶠ y in l, h ⊓ Γ.order y = 0 :=
      (eventually_successive_succ.1 h).mono fun E h => let ⟨_, h, o, x, y⟩ := h.exists; ⟨h, o, fun _ m => x _ (.tail _ m), y⟩
    refine frequently_bind.2 (((ih k).and_eventually k).mono fun E ⟨ih, u, p, x, z⟩ => z.frequently.mono fun y z h o w => ?_)
    have q := o.inf (p.mono (le_self_add.trans le))
    have s := M.add_le_of_unit fin q p (v.isOrder y) o le z inf_le_right inf_le_left (w y (.head _))
    push_cast
    linarith [f B y a fin (le_add_self.trans le), ih _ q fun _ m => le_inf (w _ (.tail _ m)) (x _ m)]

theorem Upper.eventually_all_mem {α : Type*} {l : Filter α} {q : α → Prop} (h : ∀ᶠ y in l, q y) (r) : ∀ᶠ E in successive l r, ∀ y ∈ E, q y := by
  induction r with
  | zero => simp
  | succ r k => exact eventually_successive_succ.2 (k.mono fun _ k => h.mono fun _ h => List.forall_mem_cons.2 ⟨h, k⟩)

theorem Upper.finite_inf {N A : F.Sub Unit} (x : V.Finite (sys N A)) : V.Finite (sys N (N ⊓ A)) ∧ V.cls (sys N (N ⊓ A)) = V.cls (sys N A) := by
  have e : exc N (N ⊓ A) = exc N A := by simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x.over
  have y : (sys N (N ⊓ A)).Over V.const V.field := Sys.over_sys.2 ⟨n, V.field.inf (V.le n) a, e ▸ p⟩
  have i {A A' : F.Sub Unit} (h : N ⊓ A = N ⊓ A') : Sys.Incl V.const 0 (sys N A) (sys N A') :=
    ⟨⊤, N, A, N, A', Class.top _, fun h => by simpa using congrArg rk h, (mul_one _).symm, rfl, le_rfl, by simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, h]⟩
  have c := (i (inf_left_idem ..)).covers V.polarised_const_rich y x.over
  have c' := (i (inf_left_idem ..).symm).covers V.polarised_const_rich x.over y
  rw [mul_zero] at c c'
  exact ⟨x.of_covers y c, (cls_le_of_covers x c).antisymm (cls_le_of_covers (x.of_covers y c) c')⟩

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {ρ : Translations V.const H} {U : Subgroup H} {ζ : B.Pt} {σ : Shape F}
  {X : Sys F} {A : F.Sub Unit} {δ s : ℝ}

theorem Upper.finite_translates (c : IsCompact (U : Set H)) (h : ∀ᶠ u in 𝓝 1, u ∈ U → push (ρ.toAction u) X = X) :
    ((fun u => push (ρ.toAction u) X) '' U).Finite := by
  refine c.induction_on (by simp) (fun _ _ l h => h.subset (Set.image_mono l)) (fun _ _ a b => Set.image_union .. ▸ a.union b) fun v m =>
    ⟨_, inter_mem_nhdsWithin _ (((continuous_mul_const v⁻¹).tendsto' v 1 (by simp)).eventually h), (Set.finite_singleton (push (ρ.toAction v) X)).subset ?_⟩
  rintro _ ⟨u, ⟨n, h⟩, rfl⟩
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simpa [← ρ.mul_apply] using congrArg (push (ρ.toAction v)) (h (mul_mem n (inv_mem m)))

theorem Shape.mass_le (g : IsGauss ρ A δ U ζ) (c : IsCompact (U : Set H)) (d : Dense {A : F.Sub Unit | V.Finite (sys ⊤ A)})
    [(comap Rat.type (𝓝 ζ.type)).NeBot] (fix : ∀ u ∈ U, ρ.toAction u σ.A = σ.A) (v : Γ.Valid V.toPolarised) (f : M.Fills Γ m)
    (order : ∀ (y : B.Rat) (w), Γ.order y w ≤ w.ord σ.a σ.A (y.x σ.C)) (tube : ∀ (y : B.Rat) (w), Γ.order y w ≠ 0 → w.centre.gap y A ≤ δ)
    (x : V.Finite X) (few : ((fun u => push (ρ.toAction u) X) '' U).Finite) (p : 0 ≤ s)
    (h : ∀ u ∈ U, ∃ u' ∈ U, ρ.onType u' ζ.type = ρ.onType u ζ.type ∧ σ.Packs ζ (push (ρ.toAction u') X) s) :
    σ.r * m * s ^ 2 ≤ (V.cls X + s • Γ.letters.cls V) ⬝ (V.cls X + s • Γ.letters.cls V) := by
  obtain rfl | p := p.eq_or_lt
  · simpa using cls_dot_nonneg (V := V) X X
  have limit {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) (h : ∀ ε > 0, ε < 1 / 3 → f ε ≤ g ε) : f 0 ≤ g 0 :=
    le_of_tendsto_of_tendsto (b := 𝓝[>] 0) a.continuousWithinAt b.continuousWithinAt
      (mem_of_superset (Ioo_mem_nhdsGT (by norm_num)) fun _ m => h _ m.1 m.2)
  suffices k : ∀ ε > (0 : ℝ), ε < 1 / 3 → σ.r * m * ((1 - 3 * ε) * s) ^ 2 ≤
      (V.cls X + ((1 - 3 * ε) * s) • Γ.letters.cls V) ⬝ (V.cls X + ((1 - 3 * ε) * s) • Γ.letters.cls V) by
    simpa only [mul_zero, sub_zero, one_mul] using limit (by fun_prop) (by fun_prop) k
  intro ε e small
  obtain ⟨n, k, pos⟩ := (((few.inter_of_left {Y | σ.Packs ζ Y s}).eventually_all.2 fun Y m => m.2 ε e).and (eventually_gt_atTop 0)).exists
  obtain ⟨N, A', rep⟩ := (X ^ n).exists_rep
  have fin := rep ▸ x.pow n
  obtain ⟨const, -, rank⟩ := Sys.over_sys.1 fin.over
  obtain ⟨b, fb, O, o, k⟩ := covers_orbit (ζ := ζ) (A := A') (a := σ.a) (s := n * s) c d fix const (mul_pos e rank) (by
    rintro _ ⟨u, m, rfl⟩
    obtain ⟨u, m, same, h⟩ := h u m
    obtain ⟨N₁, A₁, q, k⟩ := k _ ⟨⟨u, m, rfl⟩, h⟩
    rw [← map_pow, ← rep, push_sys] at q
    rw [show exc N₁ A₁ = exc N A' by simpa using congrArg Sys.rank q] at k
    rw [ρ.const u const] at q
    exact ⟨u, m, same, kills_copy k (by obtain ⟨g, rfl, -⟩ := sys_eq_iff.1 q.symm; exact V.const.perm_mem g const) q⟩)
  have : 0 < 1 - 3 * ε := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = (1 - 3 * ε) * exc N A' * (n * s) := ⟨⟨_, by positivity⟩, rfl⟩
  have t0 : 0 < t := NNReal.coe_pos.1 (by rw [ht]; positivity)
  set ξ := V.cls X + ((1 - 3 * ε) * s) • Γ.letters.cls V
  suffices k : ∀ η > (0 : ℝ), η < 1 / 3 → σ.r * (t ^ 2 * m) ≤ ((exc N A' * n) • ξ + η • b.cls V) ⬝ ((exc N A' * n) • ξ + η • b.cls V) by
    clear_value ξ
    have k := limit (by fun_prop) (by fun_prop) k
    simp [ht] at k
    exact le_of_mul_le_mul_left (a := (exc N A' * n) ^ 2) (by linarith) (by positivity)
  intro η q _
  lift η to ℝ≥0 using q.le
  have w : (Cell.smul t Γ).Valid V.toPolarised := v
  convert mul_le_volume (l := comap Rat.type (𝓝 ζ.type)) (r := σ.r) w (f.scale v t0)
    (((Letters.Finite.single (finite_inf fin).1 (exc N A').toNNReal).add (fb.smul η)).add w.finite_letters) le_rfl ?_ using 2
  iterate 2
    simp only [Cell.letters, map_add, map_smul]
    rw [show Letters.cls V (.single _ _) = _ from Finsupp.linearCombination_single .., (finite_inf fin).2, rep, cls_pow x]
    simp only [NNReal.smul_def, Real.coe_toNNReal _ rank.le, ht, ξ]; module
  have near {O} (o : O ∈ 𝓝ˢ (ρ.orbit U ζ)) : ∀ᶠ y in comap Rat.type (𝓝 ζ.type), ∀ w, Γ.order y w ≠ 0 → w.type ∈ O ∧ w.centre.type ∈ O :=
    (g.tends tendsto_comap O o).mono fun y h w n => ⟨h _ _ (tube y w n) w.centre_le, h _ _ (tube y w n) le_rfl⟩
  filter_upwards [k η q, eventually_all_mem (near o) σ.r] with E ⟨h, ord, unit, k⟩ all
  refine ⟨h, ord, fun y m w => ?_, (near unit).mono fun y z => funext fun w => ?_⟩ <;> by_cases zero : Γ.order y w = 0
  · simp [Cell.order, zero]
  · refine le_trans ?_ (k y m w (all y m w zero).1 (all y m w zero).2)
    change (t : ℝ≥0∞) * _ ≤ _
    grw [order, ← ENNReal.ofReal_coe_nnreal, ht, ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact le_of_eq (by congr 2; ring)
  · simp [Cell.order, zero]
  · simp [(z w zero).2 w rfl]

end SteinbergRankThree.Gauss
