import Gln.GaussianModel.Varieties.Product.OmegaSheafSpan
import Gln.GaussianModel.Varieties.CycleClasses.Tests
import Gln.GaussianModel.Varieties.CycleClasses.BoundedFamilies

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class Family

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] (γ : Germs F R)

theorem countable_coords (X : Factor) : Countable X.Coords :=
  have : Countable Qbar := Cardinal.mk_le_aleph0_iff.1 (by simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar)
  Subtype.countable

attribute [local instance] countable_coords

structure IsFilledByRegularSheaves (W : Problem S F Unit) (x : Λ X γ) : Prop where
  countable : W.Countable
  isCycle : γ.IsCycle W
  dim : ∀ᶠ a in atTop, γ.dim W a = Λ.chi (Λ.line X γ (fun j => if S.moving j then a j else ⌈a j⌉) * x)
  out : ∃ (E : Family X R ℕ) (P : _), γ.LimCl (fun i => (E i).cl) x ∧ E.EventuallyRegularSections (axesAt X γ id) ∧
    ∀ᶠ g in atTop, Follows (X := X) γ g W P ∧ Fills (nullVolumeOrder S γ) g (axesAt X γ id) E (reps X γ P)

variable (X) in
theorem limCl_ceil (a : S.ι → ℝ) :
    γ.LimCl (fun i => ClassSpace.twist (e.degree fun k => ⌈a k * (S.units (γ.n i) k : ℕ)⌉) 1) (Λ.line X γ fun j => if S.moving j then a j else ⌈a j⌉) := γ.limCl_twist fun j => by
  unfold Blocks.units
  split_ifs
  on_goal 2 => simp
  have p (i) : (0 : ℝ) < γ.n i := Nat.cast_pos.2 (γ.pos i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun i => a j + 1 / (γ.n i : ℝ)) (by simpa using (tendsto_one_div_atTop_nhds_zero_nat.comp γ.tendsto).const_add (a j))
    (fun i => (le_div_iff₀ (p i)).2 (Int.le_ceil _)) fun i => (div_le_iff₀ (p i)).2 ((Int.ceil_lt_add_one _).le.trans_eq (by have := p i; field_simp))

variable (X) in
theorem eventually_isFilledByRegularSheaves (c : ℕ) : ∀ᶠ a in atTop, ∀ (E : ℕ → X.Rep R) (t : ℕ → _) f x, (∀ i, RegularNearSolution (S.units (γ.n i)) c a (E i) (t i)) →
    (∀ p, ultraMk Qbar R γ.filter (t · p) = γ.emb (f p)) → γ.LimCl (fun i => (E i).cl) x → IsFilledByRegularSheaves γ (.ofTuple 1 f) x := by
  filter_upwards [eventually_excess X] with a₀ ex E t f x h lift lim
  choose sp good ρ ρ0 ρ1 V j r sol using h
  let u (i) := S.units (γ.n i)
  let deg (a : S.ι → ℝ) (i) := e.degree fun k => ⌈a k * u i k⌉
  have shift (a i) (j : ℤ) : j • (e.axes (u i)).deg + deg a i = deg (a · + j) i := (add_comm ..).trans <| .trans (by rw [map_add, map_zsmul]; rfl) <|
    congrArg e.degree (show (fun k => ⌈a k * u i k⌉) + j • (fun k => (u i k : ℤ)) = _ from funext fun k => (Int.ceil_add_intCast ..).symm.trans (by simp [add_mul]))
  have nat {a : S.ι → ℝ} (l : ∀ k, a₀ ≤ a k) (i) : deg a i = e.unit (fun k => ⌈a k * u i k⌉₊) ∧ a₀ • u i ≤ fun k => ⌈a k * u i k⌉₊ :=
    ⟨congrArg e.degree (funext fun k => (Int.natCast_ceil_eq_ceil (by grw [← l]; positivity)).symm), fun k => (Nat.cast_le (α := ℝ)).1 (by grw [← Nat.le_ceil, ← l]; simp)⟩
  let D (a s i) := γ.scaled (Problem.size a) (finitePart s (t i)) i
  have T (a s) : Tendsto (D a s) γ.filter (𝓝 (γ.dim (finitePart s f) a)) := γ.tendsto_dim _ _ (fun (p : s.insertNone) _ i => t i p) (fun p _ => lift p) a
  have sub (s) : finitePart s f ⊆ .ofTuple 1 f := Set.range_subset_iff.2 fun p => ⟨p, rfl⟩
  have all (p : Option S.Spot) : ∀ᶠ s : Finset _ in atTop, p ∈ s.insertNone := (eventually_ge_atTop p.toFinset).mono fun s h => Finset.mem_insertNone.2 fun _ m => h (by simpa using m)
  have all' : ∀ w ∈ Problem.ofTuple 1 f, ∀ᶠ s in atTop, w ∈ finitePart s f := Set.forall_mem_range.2 fun p => (all p).mono fun _ m => ⟨⟨p, m⟩, rfl⟩
  have low (a s i) : Class.dim (E i) (deg a i) / S.volAt (γ.n i) ≤ D a s i := div_le_div_of_nonneg_right (((r i).dim _).trans_le (realModuleDim_mono (sol i s _).1)) (γ.volAt_pos S i).le
  have high {a : S.ι → ℝ} (l : ∀ k, a₀ ≤ a k) {ε} (p : 0 < ε) : ∃ s₀, ∀ᶠ i in γ.filter, ∀ s ≥ s₀, D a s i ≤ Class.dim (E i) (deg a i) / S.volAt (γ.n i) + ε := by
    obtain ⟨b, hb, hc⟩ := ((eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop (a k)).and (eventually_ge_atTop (c + a₀))).exists
    refine (ex b ε p).imp fun s₀ h => (γ.tendsto.eventually h).mono fun i h s le => ?_
    have v := γ.volAt_pos S i
    have A := (sol i s₀ fun k => ⌈a k * u i k⌉).2
    have B := realModuleDim_mono (Problem.sol_anti (u := u i) (g := fun k => ⌈a k * u i k⌉) (W := finitePart s₀ (t i)) (W' := finitePart s (t i))
      (Set.range_subset_iff.2 fun p => ⟨⟨p, Finset.insertNone.monotone le p.2⟩, rfl⟩))
    have C := h ((c + a₀) • u i) ⟨fun _ => Nat.mul_le_mul_right _ le_add_self, fun _ => Nat.mul_le_mul_right _ hc⟩ _ ⟨(nat l i).2, fun k => Nat.ceil_le.2 (by grw [hb k]; simp [u])⟩
    have ρ1 : ρ i * S.volAt (γ.n i) ≤ 1 := by simpa [Blocks.volAt] using ρ1 i
    rw [← (nat l i).1] at C
    rw [div_add' _ _ _ v.ne', (r i).dim]
    exact div_le_div_of_nonneg_right (B.trans (sub_le_iff_le_add'.1 (A.trans ((mul_le_mul_of_nonneg_right C (ρ0 i)).trans (by nlinarith [mul_pos p v]))))) v.le
  have TE {a : S.ι → ℝ} (l : ∀ k, a₀ ≤ a k) : Tendsto (fun i => Class.dim (E i) (deg a i) / S.volAt (γ.n i)) γ.filter (𝓝 (γ.dim (.ofTuple 1 f) a)) := by
    refine tendsto_order.2 ⟨fun b k => ?_, fun b k => ?_⟩
    · obtain ⟨b', p, k⟩ := exists_between k
      obtain ⟨s, h⟩ := high l (sub_pos.2 p)
      filter_upwards [h, (T a s).eventually_const_lt (k.trans_le (γ.dim_anti (sub s)))] with i h k
      linarith [h s le_rfl]
    · obtain ⟨s, h⟩ := ((γ.tendsto_dim_of_subset sub all' a).eventually_lt_const k).exists
      exact ((T a s).eventually_lt_const h).mono fun i => (low a s i).trans_lt
  have hom (s i) : ∃ v : E i ⟶ rep X (u i) (finitePart s (t i)), Function.Injective v.hom :=
    have ⟨ι, q⟩ := realises_rep X (u i) (W := finitePart s (t i)) (Set.finite_range _)
    ((r i).exists_hom q .id (fun _ _ _ => rfl) fun g => (sol i s g).1).imp fun v h _ _ k => (r i).inj ((h _).symm.trans ((congrArg ι k).trans (h _)))
  have dimr (a s i) : Class.dim (rep X (u i) (finitePart s (t i))) (deg a i) / S.volAt (γ.n i) = D a s i := congrArg (· / _) ((realises_rep X _ (Set.finite_range _)).choose_spec.dim _)
  have cyc (a : S.ι → ℝ) (l : ∀ k, a₀ ≤ a k) : γ.defect (.ofTuple 1 f) a = 0 := by
    have := ((fills_of (o := limits S γ (.null (atTop : Filter (Finset S.Spot)))) (g := 0) (x := axesAt X γ Prod.snd) (M := ⟨fun q => (E q.2).twist (deg a q.2)⟩)
      (B := ⟨fun q => (rep X (u q.2) (finitePart q.1 (t q.2))).twist (deg a q.2)⟩) (fun q => have ⟨v, h⟩ := hom q.1 q.2; ⟨Rep.twistMap v _, h⟩) fun j p =>
        (limits_iff fun s => ((T (a · + j) s).sub (TE fun k => le_add_of_le_of_nonneg (l k) (Int.cast_nonneg p))).congr fun i => by
          rw [← dimr, ← shift, sub_div]; simp only [dim_twist]; rfl).2 ⟨_, tendsto_sub_nhds_zero_iff.2 (γ.tendsto_dim_of_subset sub all' _), fun _ => le_rfl⟩).regular.1
      fun j p => Order.le _ (Order.zero _) fun q => (defect_of_good _ fun n => Mod.good_twist.2 <| by
        obtain ⟨h, k⟩ := nat (a := (a · + (j + n : ℤ))) (fun k => le_add_of_le_of_nonneg (l k) (by positivity)) q.2
        obtain ⟨v, k⟩ := exists_add_of_le k
        rw [← shift, k, unit_add, unit_nsmul, add_smul, natCast_zsmul] at h
        exact (congrArg _ h).mpr (good q.2 v)).le) 0 le_rfl
    refine tendsto_nhds_unique (γ.tendsto_defect_of_subset sub all' a) ((Order.null_iff fun _ => γ.defect_nonneg).1 ((limits_iff fun s => ?_).1 this))
    refine (γ.tendsto_defect _ _ (fun (p : s.insertNone) _ i => t i p) (fun p _ => lift p) a).congr fun i => congrArg (· / _) ?_
    rw [defect_twist, zero_smul, zero_add]; exact (defect_rep _ (Set.finite_range _) _).symm
  refine ⟨Set.countable_range _, eventually_atTop.2 ⟨fun _ => a₀, cyc⟩, eventually_atTop.2 ⟨fun _ => a₀, fun a l => ?_⟩, ?_⟩
  · refine tendsto_nhds_unique (TE l) (((limCl_ceil X γ a).mul lim).chi.congr fun i => congrArg (· / _) ?_)
    have G (v) : (E i).Good (deg a i + e.unit v) := by
      obtain ⟨w, k⟩ := exists_add_of_le (nat l i).2
      rw [(nat l i).1, k, unit_add, unit_nsmul, add_assoc, ← unit_add]; exact good i _
    have r : (E i).RegularFrom (e.unit 1) (deg a i) := fun n => .of_good (unit_nsmul (X := X) n 1 ▸ G _) inferInstance inferInstance
    rw [← ClassSpace.twist_eq_mul, ClassSpace.chi_twist_cl (r.isSheaf (e.polarises fun _ => one_pos).ample), r.fine.chi]
    exact (realModuleDim_congr (.ofBijective _ (Rep.bijective_toCohomology_part (by simpa only [unit_zero, add_zero] using G 0)))).symm
  obtain ⟨s, h⟩ := (atTop : Filter (Finset S.Spot)).exists_seq_tendsto
  replace h := h.comp γ.tendsto
  have null (j : ℤ) (l : a₀ ≤ j) : Tendsto (fun i => D (fun _ => j) (s (γ.n i)) i - Class.dim (E i) (deg (fun _ => j) i) / S.volAt (γ.n i)) γ.filter (𝓝 0) :=
    tendsto_order.2 ⟨fun b k => .of_forall fun i => k.trans_le (sub_nonneg.2 (low ..)), fun b p => by
      obtain ⟨s₀, k⟩ := high (a := fun _ => j) (fun _ => mod_cast l) (half_pos p)
      filter_upwards [k, h.eventually_ge_atTop s₀] with i k l
      linarith [k (s (γ.n i)) l]⟩
  have int (j : ℤ) (i) : j • (axesAt X γ id i).deg = deg (fun _ => j) i := zsmul_unit ..
  refine ⟨⟨E⟩, fun i => finitePart (s (γ.n i)) (t i), lim, (eventually_ge_atTop (a₀ : ℤ)).mono fun j l i => ?_, (eventually_ge_atTop (a₀ : ℤ)).mono fun g l =>
    ⟨⟨fun _ => Set.finite_range _, Set.forall_mem_range.2 fun p => ⟨fun _ i => t i p, fun _ => lift p, (h.eventually (all p)).mono fun _ m => ⟨⟨p, m⟩, rfl⟩⟩,
      fun j k => ?_, fun j k => cyc _ fun _ => mod_cast l.trans k⟩, fills_of (fun i => hom _ i) fun j k => (Order.times_iff _ (γ.volAt_pos S)).2 ⟨_, null j (l.trans k), fun i => ?_⟩⟩⟩
  · obtain ⟨n, rfl⟩ := Int.le.dest l
    rw [add_smul, natCast_zsmul, natCast_zsmul]; exact unit_nsmul (X := X) n (u i) ▸ good i (n • u i)
  · simpa only [sub_add_cancel, zero_add, int, ← dimr] using (null j (l.trans k)).add (TE (a := fun _ => j) fun _ => mod_cast l.trans k)
  · beta_reduce; rw [int, sub_div, ← dimr]

variable (X)

theorem span_isFilledByRegularSheaves_eq_top (h : Function.Surjective γ.emb) : Submodule.span ℝ (insert 1 {x : Λ X γ | ∃ W, IsFilledByRegularSheaves γ W x}) = ⊤ := by
  obtain ⟨c, k⟩ := span_sheaves X γ
  obtain ⟨a, k, l⟩ := (k.and (eventually_isFilledByRegularSheaves X γ c)).exists
  exact top_unique (k.ge.trans (Submodule.span_mono (Set.insert_subset_insert fun x ⟨E, t, a, b⟩ => ⟨_, l _ _ _ x a (fun _ => (Function.surjInv_eq h _).symm) b⟩)))

theorem span_isFilledByRegularSheaves_const_eq_top (h : ∀ i, S.moving i = false) : Submodule.span ℝ (insert 1 {x : Λ X γ | ∃ W : Problem S R Unit, IsFilledByRegularSheaves γ (W.map γ.const) x}) = ⊤ := by
  obtain ⟨c, k⟩ := span_sheaves X γ
  obtain ⟨a, k, l⟩ := (k.and (eventually_isFilledByRegularSheaves X γ c)).exists
  refine top_unique (k.ge.trans (Submodule.span_mono (Set.insert_subset_insert fun x ⟨E, t, a, b⟩ => ⟨.ofTuple 1 (t 1), ?_⟩)))
  rw [Problem.ofTuple, Problem.map_range]
  refine l _ _ (γ.const <| t 1 ·) x a (fun p => .trans ?_ congr($γ.emb_const _).symm) b
  simp [show ∀ n : ℕ, S.units n = 1 from fun n => funext (by simp [Blocks.units, h])]

end GaussianVarieties.Product
