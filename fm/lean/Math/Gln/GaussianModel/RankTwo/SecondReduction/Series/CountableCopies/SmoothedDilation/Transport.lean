import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.OperatorRing
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.ShiftSubstitution

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Gauss Function ValuedField Orbits Cells HugePrime
open Maass.Reduction.ValuationRanks.Valuations (HasValue)
attribute [local irreducible] Acts.op

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L} {Φ : HugePrime Q W}
  {ι : Type} [Finite ι] {S : Set Site}

theorem eventually_lipschitz (A : ℝ → RayPrime → L.Sub ι) (f : S.Finite) (o : ∀ s q, On S (A s q)) (d : ∀ s t q, dist (A s q) (A t q) ≤ dist s t) :
    ∀ᶠ x in scenes Φ, ∀ s, x.σ.IsLimitRepresentation (A s) := by
  filter_upwards [eventually_countable_forall.2 fun s : ℚ => eventually_names_of_finite_support f (o s)] with x h s
  have k (s : ℝ) : HasLim fun i => A s (Φ.p i) := HasLim.comp (A s) Φ.p
  have a : Continuous fun s => Φ.named (A s) :=
    (LipschitzWith.mk_one (f := fun s => Φ.named (A s)) fun s t => (Φ.diag.dist_eq ..).trans_le (Φ.limit.dist_lim_le (.of_forall fun i => d s t (Φ.p i)))).continuous
  have b : Continuous fun s => value x.F (A s) :=
    (LipschitzWith.mk_one (f := fun s => value x.F (A s)) fun s t => x.F.limit.dist_lim_le (.of_forall fun i => d s t (x.F.p i))).continuous
  have m (s : ℝ) : x.σ.field (Φ.named (A s)) := Rat.denseRange_cast.induction_on s ((x.σ.field.closed _).preimage a) (h · |>.mem)
  exact ⟨m s, congrFun (Rat.denseRange_cast.equalizer (g := fun s => x.σ.emb (Φ.named (A s)))
    (by simpa only [Metric.continuous_iff, x.σ.emb.dist_eq (m _) (m _)] using a) b (funext (h · |>.eq))) s⟩

theorem eventually_polys {M : RayPrime → Width τ} (B : ∀ q, Planes.Frame W (M q)) [∀ q, (M q).Linear] (f : S.Finite) (l : ∀ q, (B q).sites ⊆ S) :
    ∀ᶠ x in scenes Φ, ∀ s ≥ 0, x.σ.IsLimitRepresentation fun q => (B q).polys Unit s := by
  have d (s t : ℝ) (q) : dist ((B q).polys Unit |s|) ((B q).polys Unit |t|) ≤ dist s t := by
    wlog l : |s| ≤ |t| generalizing s t; · simpa only [dist_comm] using this t s (le_of_not_ge l)
    rw [dist_of_le (Acts.polys_mono _ l), Acts.rk_polys_eq_min _ (abs_nonneg _), Acts.rk_polys_eq_min _ (abs_nonneg _), Real.dist_eq]; grind
  filter_upwards [eventually_lipschitz (fun s q => (B q).polys Unit |s|) f (fun _ q => On.mono (B q).on_polys (l q)) d] with x h s z
  simpa only [abs_of_nonneg z] using h s

omit [Sheaves L] [Places L] in
theorem on_shift {M M' : Width τ} [M.Linear] [M'.Linear] (F : Planes.Frame W M) (G : Planes.Frame W M') (a : Fld) {c : τ → ℕ} (l : ∀ i, c i ≤ M' i) (g) :
    On (F.sites ∪ G.sites) (Frobenius.shift F G (fun i => (.X - .C a) ^ c i) g).graph := by
  unfold Frobenius.shift; split
  exacts [On.mono (Matrices.on_act _ _ (Frobenius.admissible_shift (Width.Linear.short (Q := M)) (Width.Linear.short (Q := M')) a g l)) (Finset.coe_union ..).le, Class.HasMap.zero]

theorem admissible_scaling (M : Width τ) [M.Linear] (t : Fld) : Adic.Admissible fun i => Matrix.diagonal fun l : Fin (M i) => t ^ l.1 :=
  (Frobenius.Digits.pow _ (Width.Linear.short (Q := M)) fun _ k _ => k.2.le).ite

variable (x : Scene Φ) (D : Shape W)

instance : D.Mc.Linear := ⟨D.M.short_of_ratio D.ratio_c⟩

structure Moved (δ : (x.F.K.Map Unit Unit)ˣ) (A : RayPrime → Subring (x.F.K.Map Unit Unit)) where
  U : Fld → (x.F.K.Res.Map Unit Unit)ˣ
  lifts {a : Fld} {p : RayPrime} : p.abv a ≤ 1 → ∀ u ∈ [U a, (U a)⁻¹],
    ∃ Ψ ∈ A p, (On D.sourcesᶜ).HasMap Ψ ∧ HasValue ValuedField.red.toSpec (δ.1 * Ψ * δ⁻¹.1) u.1
  image_step (a) : (U a).1.image (fibre x.F fun _ => D.step a) = fibre x.F fun _ => D.step a
  image_polys (a) {s} : 0 ≤ s → (U a).1.image (fibre x.F fun _ => D.C.polys Unit s) = fibre x.F fun _ => D.C.polys Unit s
  bound (s : Finset Fld) {J : Fld → x.F.K.Res.Sub Unit} {v w : ℝ} : (∀ a ∈ s, On (D.C.sites ∪ D.sources) (J a) ∧ x.σ.emb.range.fibres (J a)) →
    0 ≤ v → v + D.m < w → w ≤ 1 / 2 →
    exc (fibre x.F fun _ => D.P.polys Unit v) (s.inf fun a => (U a).1.preimage ((fibre x.F fun _ => D.step a) ⊔ J a)) ≤ D.cost (Series.fibre x.F) s J w

include x in
theorem exists_prime (a : Fld) : ∃ p : RayPrime, p.abv a ≤ 1 :=
  have ⟨i, h⟩ := (x.F.tendsto.eventually (Frobenius.eventually_mem_integers_atTop a)).exists; ⟨x.F.p i, Frobenius.mem_integers_iff_abv_le_one.1 h⟩

theorem eventually_moved {A : Planes.Frame W (.N τ)} (Λ : Gauss.Letter A) (h : Plain Φ D) (long : Λ.long.sites ⊆ D.sources) :
    ∃ T : Set Site, T.Countable ∧ ∀ᶠ x in scenes Φ, ∀ P c R (δ : (x.F.K.Map Unit Unit)ˣ), T \ Λ.long.sites ⊆ R →
      (δ.1.graph = value x.F fun q => (D.scaling q.gen).graph) → Nonempty (Moved x D δ (ring x P c Λ R)) := by
  have lifts (j : {j : Fld × RayPrime // j.2.abv j.1 ≤ 1} × Bool) :=
    (j.2.rec (h.lifts _).2 (h.lifts _).1 : D.Lifts Φ j.1.1.1 (cond j.2 (h.U j.1.1.1) (h.U j.1.1.1)⁻¹).1) _ j.1.2
  choose Ψ V d S named conj val fin off cS int using lifts
  have : ∀ q, (D.Mq q).Linear := fun q => ⟨(D.linear.short.mul q).mono ((D.level q).mono fun _ => le_of_eq)⟩
  have : D.Mz.Linear := ⟨D.M.short_of_ratio D.ratio_z⟩
  refine ⟨⋃ j, S j ∪ (fin j).choose, Set.countable_iUnion fun j => (cS j).union (fin j).choose_spec.1.countable, ?_⟩
  filter_upwards [eventually_countable_forall.2 fun j => eventually_field (fin j), eventually_polys (fun _ => D.P) D.P.finite fun _ => le_rfl,
    eventually_polys (fun _ => D.C) D.C.finite fun _ => le_rfl, eventually_polys D.Q D.finite D.Q_le,
    eventually_countable_forall.2 fun a : Fld => eventually_names_of_finite_support (A := fun _ => D.step a) D.P.finite fun _ => D.P.on_kernel,
    eventually_countable_forall.2 fun a => eventually_names_of_finite_support (A := fun q => (D.ev a q).graph) (D.C.finite.union D.finite) fun q =>
      On.mono (on_shift _ _ a (Frobenius.len_le (by linarith [D.ε_le])) _) (Set.union_subset_union_right _ (D.Q_le q)),
    eventually_names_of_finite_support (A := fun _ => D.blur.graph) (D.C.finite.union D.Z.finite) fun _ => by simpa using! on_shift D.C D.Z 0 (fun _ => le_rfl) .X,
    eventually_names_of_finite_support (A := fun q => (D.scaling q.gen).graph) D.C.finite fun _ => Matrices.on_act _ _ (admissible_scaling ..)]
    with x mem nP nC nQ step ev blur scaling P c R δ le e
  have copy (j) : x.σ.field.HasMap (V j) ∧ x.σ.emb.onMap (V j) = δ.1 * x.σ.emb.onMap (Ψ j) * δ⁻¹.1 := by
    have k := copies_of_graph_eq_value scaling (named j) e
    have r : x.σ.emb.range.HasMap δ.1 := ⟨_, k.mem, k.graph.symm⟩
    have b := x.σ.emb.symm.onMap_bijective r (bijective_unit δ)
    rw [show x.σ.emb.symm.onMap δ.1 = d j from Lin.Map.graph_injective (by rw [x.σ.emb.symm.graph_onMap r, k.graph]; exact x.σ.emb.symm_apply_apply k.mem)] at b
    obtain ⟨u, q⟩ := exists_unit b
    have m : x.σ.field.HasMap (V j) := Units.eq_mul_inv_iff_mul_eq u |>.2 (q ▸ conj j) ▸ (Class.HasMap.comp (q ▸ k.mem) (mem j)).comp (hasMap_inv (q ▸ k.mem))
    exact ⟨m, (Units.eq_mul_inv_iff_mul_eq δ).2 (by rw [← k.eq, ← Gauss.onMap_mul _ m k.mem, conj, Gauss.onMap_mul _ k.mem (mem j)])⟩
  let ρ := x.σ.valued.resField
  have fib {ι : Type} [Finite ι] {X : _ → L.Sub ι} (n : x.σ.IsLimitRepresentation X) : x.σ.field.fibres (ValuedField.red (Φ.named X)) := SubField.fibres_red n.mem
  have eq {ι : Type} [Finite ι] {X : _ → L.Sub ι} (n : x.σ.IsLimitRepresentation X) : Series.fibre x.F X = ρ (ValuedField.red (Φ.named X)) :=
    ((x.σ.valued.res_red n.mem).trans (congrArg (ValuedField.red ·) n.eq)).symm
  have has (a) : x.σ.field.fibres.HasMap (h.U a).1 := (exists_prime x a).elim fun p n =>
    (congrArg (x.σ.field.fibres ·) (val (⟨(a, p), n⟩, true))).mp (SubField.fibres_red (copy _).1)
  refine ⟨fun a => ⟨ρ.onMap (h.U a).1, ρ.onMap (h.U a)⁻¹.1, by rw [← Gauss.onMap_mul _ (has a) (hasMap_inv (has a))]; simp,
    by rw [← Gauss.onMap_mul _ (hasMap_inv (has a)) (has a)]; simp⟩, fun {a p} n => ?_, fun a => ?_, fun a s z => ?_, fun s J v w m z lt half => ?_⟩
  · suffices k : ∀ b, ∃ Ψ ∈ ring x P c Λ R p, (On D.sourcesᶜ).HasMap Ψ ∧
        HasValue ValuedField.red.toSpec (δ.1 * Ψ * δ⁻¹.1) (ρ.onMap (cond b (h.U a) (h.U a)⁻¹).1) by
      intro u m; obtain rfl | rfl := List.mem_pair.1 m; exacts [k true, k false]
    intro b
    obtain ⟨j, rfl, rfl, rfl⟩ : ∃ j : {j : Fld × RayPrime // j.2.abv j.1 ≤ 1} × Bool, j.1.1.1 = a ∧ j.1.1.2 = p ∧ j.2 = b := ⟨(⟨(a, p), n⟩, b), rfl, rfl, rfl⟩
    have k : Copies x (Ψ j) _ := ⟨mem j, rfl⟩
    have l := (Set.sdiff_subset_sdiff_left (Set.subset_iUnion (fun j => S j ∪ (fin j).choose) j)).trans le
    have o : (On R).HasMap (Ψ j) := On.mono (On.inter (fin j).choose_spec.2 (off j)) fun _ m => l ⟨.inr m.1, fun n => m.2 (.inr (long n))⟩
    refine ⟨_, k.mem_ring (fin j) o fun y => y.pole.mem (On.inl o) ((int j).mono (.trans (by grind) y.room)), k.on (On.mono (off j) (by simp)), ?_⟩
    rw [HasValue, ← (copy j).2, x.σ.emb.graph_onMap (copy j).1, ρ.graph_onMap (show x.σ.field.fibres _ from val j ▸ SubField.fibres_red (copy j).1), ← val]
    exact (x.σ.valued.res_red (copy j).1).symm
  · rw [eq (step a)]; exact (ρ.map_image (has a) (fib (step a))).symm.trans (congrArg (ρ ·) (h.image_step a))
  · rw [eq (nC s z)]; exact (ρ.map_image (has a) (fib (nC s z))).symm.trans (congrArg (ρ ·) (h.image_polys a z))
  have pre (a) (n : a ∈ s) : ∃ X, x.σ.field.fibres X ∧ On (D.C.sites ∪ D.sources) X ∧ J a = ρ X := by
    have r : ρ.range (J a) := x.σ.valued.range_res.ge (m a n).2
    exact ⟨_, ρ.symm_mem r, ρ.symm.on r (m a n).1, (ρ.apply_symm_apply r).symm⟩
  choose! X f o k using pre
  have nQ := nQ w (by linarith [ge_of_tendsto' D.ratio_c fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)])
  have sup (a n) := x.σ.field.fibres.sup (fib (step a)) (f a n)
  convert h.bound s o z lt half using 1
  · rw [← ρ.exc_apply_apply (fib (nP v z)) (Class.finsetInf _ fun a n => (has a).preimage (sup a n)), ρ.map_finsetInf fun a n => (has a).preimage (sup a n), eq (nP v z)]
    exact congrArg _ (Finset.inf_congr rfl fun a n => by rw [ρ.map_preimage (has a) (sup a n), ρ.map_sup (fib (step a)) (f a n), eq (step a), k a n])
  have rel (a n) := x.σ.field.fibres.relPreimage (fib (ev a)) (f a n)
  refine congrArg₂ (· + 2 * D.ε * ·) ?_ (Finset.sum_congr rfl fun a n => ?_) <;> beta_reduce
  · rw [← ρ.exc_apply_apply (fib nQ) (Class.finsetInf _ rel), ρ.map_finsetInf rel, eq nQ]
    exact congrArg _ (Finset.inf_congr rfl fun a n => by rw [ρ.map_relPreimage (fib (ev a)) (f a n), eq (ev a), k a n])
  · rw [← ρ.dist_eq (Class.relImage _ (fib blur) (f a n)) (f a n), ρ.map_relImage (fib blur) (f a n), eq blur, k a n]

end RankTwoForms.Integers.Series.Smooth
