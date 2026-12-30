import Gln.GaussianModel.Cohomology.Variety.ZeroCycles
import Gln.GaussianModel.Cohomology.Variety.SubschemeClass
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Multiplicity

noncomputable section
namespace GaussianVarieties.Weil
open RamanujanBound Variety GaussianCohomology Filter Finset Polynomial

section
variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] {g h : ℕ → M}

def IsPoly (h : ℕ → M) : Prop := ∀ ℓ : M →ₗ[ℝ] ℝ, ∃ p : ℝ[X], ∀ᶠ m : ℕ in atTop, ℓ (h m) = p.eval ↑m

namespace IsPoly

theorem zero (z : ∀ᶠ m in atTop, h m = 0) : IsPoly h := fun _ => ⟨0, z.mono (by simp +contextual)⟩
theorem map (p : IsPoly h) (f : M →ₗ[ℝ] N) : IsPoly (f <| h ·) := fun ℓ => p (ℓ ∘ₗ f)
theorem congr (p : IsPoly g) (e : ∀ m, g m = h m) : IsPoly h := funext e ▸ p

theorem sub (p : IsPoly g) (q : IsPoly h) : IsPoly fun m => g m - h m := fun ℓ =>
  have ⟨p, a⟩ := p ℓ; have ⟨q, b⟩ := q ℓ; ⟨p - q, (a.and b).mono (by simp +contextual)⟩

theorem of_diff (d : IsPoly fun m => h (m + 1) - h m) : IsPoly h := fun ℓ => by
  obtain ⟨p, a⟩ := d ℓ
  obtain ⟨q, e⟩ : ∃ q : ℝ[X], ∀ x, q.eval (1 + x) = q.eval x + p.eval x := p.induction_on'
    (fun _ _ ⟨p, a⟩ ⟨q, b⟩ => ⟨p + q, fun x => by simp [a, b]; ring⟩) fun n c => ⟨(c / (n + 1)) • (Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℝ), fun x => by
      have := congr(aeval x $(bernoulli_comp_one_add_X (n + 1)))
      simp [aeval_comp] at this ⊢; rw [this]; field_simp⟩
  obtain ⟨n, a⟩ := eventually_atTop.1 a
  refine ⟨q + C (ℓ (h n) - q.eval ↑n), eventually_atTop.2 ⟨n, Nat.le_induction (by simp) fun m l ih => ?_⟩⟩
  simp [add_comm (m : ℝ), e, ← a m l, ih]; ring

theorem of_unipotent {ν : Module.End ℝ M} (nil : IsNilpotent ν) (d : IsPoly fun m => h (m + 1) - h m + ν (h m)) : IsPoly h := by
  obtain ⟨n, z⟩ := nil
  exact Nat.decreasingInduction (motive := fun j _ => IsPoly fun m => (ν ^ j) (h m))
    (fun j _ p => of_diff (((d.map (ν ^ j)).sub p).congr (by simp [pow_succ]))) (zero (by simp [z])) n.zero_le

theorem exists_coeff [FiniteDimensional ℝ M] (p : IsPoly h) : ∃ q : ℕ → M, ∀ᶠ N in atTop, ∀ᶠ m : ℕ in atTop, h m = ∑ j ∈ range N, (m : ℝ) ^ j • q j := by
  let B := Module.finBasis ℝ M
  choose p e using fun i => p (B.coord i)
  refine ⟨fun j => ∑ i, (p i).coeff j • B i, (eventually_all.2 fun i => eventually_gt_atTop (p i).natDegree).mono fun N l =>
    (eventually_all.2 e).mono fun m e => B.ext_elem fun i => (e i).trans ?_⟩
  simp [eval_eq_sum_range' (l i), Finsupp.single_apply, mul_comm]

end IsPoly

theorem coeff_mem {A : Submodule ℝ M} {q : ℕ → M} {N j : ℕ} (h : ∀ᶠ m : ℕ in atTop, ∑ j ∈ range N, (m : ℝ) ^ j • q j ∈ A) (l : j < N) : q j ∈ A := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A _).1 fun ℓ z => ?_
  have := eq_zero_of_infinite_isRoot (∑ j ∈ range N, monomial j (ℓ (q j))) <|
    ((Nat.frequently_atTop_iff_infinite.1 h.frequently).image Nat.cast_injective.injOn).mono <| Set.image_subset_iff.2 fun m e => by
      simpa [eval_finsetSum, mul_comm] using (Submodule.mem_dualAnnihilator _).1 z _ e
  simpa [coeff_monomial, l] using congr(coeff $this j)

end

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] {I : Ideal X.A} [X.Homog I]

section
variable (M : X.Mod) {P Q : Submodule X.A M} [M.Homog P] [M.Homog Q]

open Classical in
def ordSub (P : Submodule X.A M) : ClassSpace X R := if _ : M.Homog P then ClassSpace.ord R (M.sub P) else 0

theorem ordSub_eq : ordSub R M P = ClassSpace.ord R (M.sub P) := dite_eq_left ‹_›

variable [Module.Finite X.A M]

theorem ord_layer (l : Q ≤ P) : ClassSpace.ord R (M.layer P Q) = ordSub R M P - ordSub R M Q := by
  rw [ordSub_eq, ordSub_eq, eq_sub_iff_add_eq']
  exact ((ClassSpace.isAdditive_ord R).exact (U := M.sub Q) ⟨Submodule.inclusion l, id⟩ ((M.sub P).toQuot _) (.of_finite (by simp)) (Submodule.inclusion_injective l)
    (LinearMap.exact_iff.2 ((Submodule.ker_mkQ _).trans (Submodule.range_inclusion _ _ l).symm)) (Submodule.mkQ_surjective _)).symm

theorem ord_modIdeal : ClassSpace.ord R ((M.sub P).modIdeal I) = ordSub R M P - ordSub R M (I • P) := by
  rw [← ord_layer R M Submodule.smul_le_right]; unfold Mod.layer Mod.modIdeal; congr 2; ext; exact Submodule.mem_smul_top_iff ..

variable (P Q) in
theorem exists_colon (f : X.Form) : ∃ N, M.Homog N ∧ (∀ v, v ∈ N ↔ v ∈ P ∧ f.val • v ∈ Q) ∧
    ClassSpace.twist (-f.deg) (ordSub R M P - ordSub R M N) = ordSub R M (Q ⊔ Ideal.span {f.val} • P) - ordSub R M Q := by
  let u : M ⟶ M.twist f.deg := ⟨.lsmul X.A M f.val, fun h => M.smul_mem' f.mem h (add_comm ..)⟩
  have : M.Homog (P ⊓ Q.comap u.hom) := inferInstance
  refine ⟨_, this, fun _ => .rfl, ?_⟩
  have i (v) (h : v ∈ P) : u v ∈ Q ⊔ Ideal.span {f.val} • P := Submodule.mem_sup_right (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) h)
  let w := Mod.layerMap (W := M.twist f.deg) (Q' := Q ⊔ Ideal.span {f.val} • P) (P := P ⊓ Q.comap u.hom) (P' := Q) u i fun _ _ h => h.2
  have j : Function.Injective w := Mod.layerMap_injective u i _ fun _ a b => ⟨a, b⟩
  have s : Function.Surjective w := Mod.layerMap_surjective u i _ fun _ h => by
    rw [Submodule.ideal_span_singleton_smul] at h
    obtain ⟨c, q, _, ⟨v, m, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨v, m, Set.mem_of_eq_of_mem (sub_add_cancel_right (u v) c) (neg_mem q)⟩
  rw [← ord_layer R M inf_le_left, ← ord_layer R M le_sup_left, (ClassSpace.isAdditive_ord R).of_bijective (W := (M.layer (Q ⊔ Ideal.span {f.val} • P) Q).twist f.deg)
    (.of_finite (by simp)) ⟨w.hom, w.map_mem⟩ ⟨j, s⟩, ← ClassSpace.twist_ord, ClassSpace.twist_twist, neg_add_cancel, ClassSpace.twist_zero]

theorem isPoly_filtration (l : List X.Form) (K : Ideal X.A) (P Q : ℕ → Submodule X.A M) (mem : ∀ f ∈ l, f.val ∈ I) (gen : I ≤ K ⊔ .ofList (l.map Form.val))
    [∀ m, M.Homog (P m)] [∀ m, M.Homog (Q m)] (le : ∀ m, Q m ≤ P m) (pow : ∀ m, P m ≤ I ^ m • ⊤) (kill : ∀ m, K • P m ≤ Q (m + 1))
    (p : ∀ m, I • P m ≤ P (m + 1)) (q : ∀ m, I • Q m ≤ Q (m + 1)) (a : ∀ m, P (m + 1) ≤ P m) (b : ∀ m, Q (m + 1) ≤ Q m) :
    IsPoly fun m => ordSub R M (P m) - ordSub R M (Q m) := by
  induction l generalizing K P Q with
  | nil =>
    obtain ⟨n, h⟩ := (I.stableFiltration_stable ⊤).of_le (F' := ⟨P, a, p⟩) pow
    refine .zero (eventually_atTop.2 ⟨n + 1, fun | m + 1, l => sub_eq_zero.2 (congrArg _ ((le _).antisymm' ?_))⟩)
    exact (h m (by omega)).ge.trans ((Submodule.smul_mono_left (by simpa using gen)).trans (kill m))
  | cons f l ih =>
    rw [List.forall_mem_cons] at mem
    rw [List.map_cons, Ideal.ofList_cons, ← sup_assoc] at gen
    choose N _ n e using fun m => exists_colon R M (P m) (Q (m + 1)) f
    have x := ih _ (P <| · + 1) (fun m => Q (m + 1) ⊔ Ideal.span {f.val} • P m) mem.2 gen
      (fun m => sup_le (le _) ((Submodule.smul_mono_left (I.span_singleton_le_iff_mem.2 mem.1)).trans (p m)))
      (fun m => (a m).trans (pow m)) (fun m => by grw [Submodule.sup_smul, kill]) (fun _ => p _)
      (fun m => by grw [Submodule.smul_sup, smul_comm, p, q]) (fun _ => a _) fun m => sup_le_sup (b _) (smul_mono_right _ (a _))
    have y := ih _ N Q mem.2 gen (fun m v h => (n ..).2 ⟨le m h, q m (Submodule.smul_mem_smul mem.1 h)⟩) (fun m v h => pow m ((n ..).1 h).1)
      (fun m => (Submodule.sup_smul ..).trans_le (sup_le ((smul_mono_right _ fun v h => ((n ..).1 h).1).trans (kill m))
        ((Submodule.ideal_span_singleton_smul ..).trans_le (Submodule.map_le_iff_le_comap.2 fun v h => ((n ..).1 h).2))))
      (fun m => Submodule.smul_le.2 fun r i c h => (n ..).2 (((n ..).1 h).imp (p m <| Submodule.smul_mem_smul i ·) fun h =>
        smul_comm r f.val c ▸ q _ (Submodule.smul_mem_smul i h))) q (fun m v h => (n ..).2 (((n ..).1 h).imp (a m ·) (b _ ·))) b
    refine .of_unipotent (IsNilpotent.map ⟨_, ClassSpace.one_sub_twist_pow (R := R) (-f.deg) X.dim.lt_add_one⟩ ContinuousLinearMap.toLinearMapRingHom)
      ((x.sub (y.map (ClassSpace.twist (-f.deg)).toLinearMap)).congr fun m => ?_)
    simp at e ⊢; linear_combination (norm := abel) e m

end

variable (I) in
theorem isPoly_pow : IsPoly fun m => ClassSpace.ord R (X.O.sub (I ^ m)) := by
  obtain ⟨l, e⟩ : ∃ l : List X.Form, .ofList (l.map Form.val) = I :=
    have ⟨_, s, e⟩ := X.exists_forms (I := I) (IsNoetherian.noetherian _); ⟨.ofFn s, by simpa [Ideal.ofList] using! e⟩
  simpa only [ordSub_eq, (ClassSpace.isAdditive_ord R).null (V := X.O.sub ⊥) fun m => Subsingleton.elim 0 m ▸ zero_mem _, sub_zero] using
    isPoly_filtration R X.O l ⊥ (I ^ ·) (fun _ => ⊥) (fun f m => e.le (Ideal.subset_span (List.mem_map_of_mem m))) (le_sup_of_le_right e.ge) (by simp) (by simp) (by simp)
      (by simp [pow_succ']) (by simp) (fun m => Ideal.pow_le_pow_right m.le_succ) (by simp)

theorem bundle_sub_mem {B : Type*} [AddCommGroup B] {l : X.Mod → B} (hl : IsAdditive .univ l) {H : AddSubgroup B} {d r : ℕ} (dim : ∀ x : X.Point, x.dim ≤ d)
    (z : ∀ V : X.Mod, V.IsCoherentSupportedIn (X.pointsOfDimLT d) → l V ∈ H) {V : X.Mod} (b : X.BundleOfRank V r) : l V - r • l X.O ∈ H := by
  have h (V : X.Mod) [Module.Finite X.A V] : l V - ∑ c : X.Component, (c.1.mult V : ℤ) • l c.1.sheaf ∈ H :=
    (hl.sub (.sum fun (c : X.Component) _ => (Point.isAdditive_mult fun _ _ => c.2.not_lt).map (zmultiplesHom B (l c.1.sheaf)))).mem (.of_finite (by simp)) H fun x _ g => by
      have e (c : X.Component) (n : c.1 ≠ x) : c.1.mult (x.sheaf.twist g) = 0 := Point.mult_of_notMem fun m => n (c.2.eq_of_ge (x.over.on.supp m))
      by_cases m : IsMin x
      · rw [Fintype.sum_eq_single ⟨x, m⟩ fun c n => by simp [e c (Subtype.coe_injective.ne n)], show x.mult (x.sheaf.twist g) = 1 from x.mult_sheaf]
        simpa using hl.twist_sub_mem z (x.over.on.mono fun y _ => Nat.lt_succ_of_le (dim y)) g
      · obtain ⟨y, lt⟩ := not_isMin_iff.1 m
        simpa [fun c => e c fun h => m (h ▸ c.2)] using z _ ((x.over.twist g).on.mono fun w le => (Point.dim_lt (lt.trans_le le)).trans_le (dim y))
  have := b.finite
  have e (x : X.Point) : x.mult V = r * x.mult X.O := by
    have := b.flat x trivial
    have : Module.Free x.Ring (x.Stalk V) := Module.free_of_flat_of_isLocalRing
    rw [Point.mult, Module.length_of_free_of_finite, ← b.rank x]; simp [Point.mult]
  convert H.sub_mem (h V) (H.nsmul_mem (h X.O) r) using 1
  simp [e, smul_sub, smul_sum, mul_smul]

variable (X) in
def below (d : ℕ) : Submodule ℝ (ClassSpace X R) := .span ℝ (ClassSpace.ord R '' {V | V.IsCoherentSupportedIn (X.pointsOfDimLT d)})

theorem pow_mem_below [X.IsSmooth] [Y.IsSmooth] (f : Map Y X) [f.Linear] [i : f.IsClosedImmersion] {d c : ℕ} (p : X.PureDim (d + c)) (q : Y.PureDim d) (m : ℕ) :
    1 - ClassSpace.ord R (X.O.sub (f.imageIdeal ^ (m + 1))) - (m + c).choose c • ClassSpace.push f 1 ∈ below X R d := by
  have := i.affine
  let j := X.cutMap f.imageIdeal
  have h (n : ℕ) : ordSub R X.O (f.imageIdeal ^ n) - ordSub R X.O (f.imageIdeal ^ (n + 1)) - c.multichoose n • ClassSpace.push f 1 ∈ below X R d := by
    have b := (f.isLocalCompleteIntersectionOf_imageIdeal p q).bundle_pow n
    have := bundle_sub_mem ((ClassSpace.isAdditive_ord R).map (ClassSpace.push j)) (H := (below X R d).toAddSubgroup) (d := d) (fun x => by
        obtain ⟨y, e⟩ := f.range_pt_eq.ge ((X.range_pt_cut _).le ⟨x, rfl⟩)
        rw [← j.dim_pt, ← e, f.dim_pt]; exact q.dim_le y)
      (fun V o => by
        rw [ClassSpace.push_ord j o.coherent]
        exact finsum_induction (· ∈ below X R d) (zero_mem _) (fun _ _ => add_mem) fun i => Submodule.smul_of_tower_mem _ _ <| Submodule.subset_span <| Set.mem_image_of_mem _ <|
          Mod.IsCoherentSupportedIn.mk (o.coherent.push_H j i) ((o.coherent.supp_push_H j i).trans (Set.image_subset_iff.2 fun y m => (j.dim_pt y).trans_lt (o.supp m)))) b
    rw [ClassSpace.ord_O, ClassSpace.push_cutMap_one, ← ClassSpace.push_immersion_one, ClassSpace.push_ord_of_le j Map.Affine.out .of_finite, ← ClassSpace.ord_congr (Mod.pushPullCut ..), ← Nat.multichoose_eq] at this
    rwa [ord_modIdeal R X.O, smul_eq_mul, ← pow_succ'] at this
  have := sum_mem fun n (_ : n ∈ range (m + 1)) => h n
  rwa [sum_sub_distrib, sum_range_sub', ← sum_smul, Nat.sum_range_multichoose, pow_zero, Ideal.one_eq_top, ordSub_eq, ordSub_eq,
    (ClassSpace.isAdditive_ord R).of_bijective (.of_finite (by simp)) (X.O.incl ⊤) Submodule.topEquiv.bijective] at this

theorem exists_coeff [FiniteDimensional ℝ (ClassSpace X R)] [X.IsSmooth] [Y.IsSmooth] (f : Map Y X) [f.Linear] [f.IsClosedImmersion] {d c : ℕ} (p : X.PureDim (d + c)) (p' : Y.PureDim d) :
    ∃ q : ℕ → ClassSpace X R, ∃ N > c, (∀ᶠ m : ℕ in atTop, 1 - ClassSpace.ord R (X.O.sub (f.imageIdeal ^ m)) = ∑ j ∈ range N, (m : ℝ) ^ j • q j) ∧
      ∀ j < N, (c.factorial : ℝ) • q j - (ascPochhammer ℝ c).coeff j • ClassSpace.push f 1 ∈ below X R d := by
  obtain ⟨q, h⟩ := (IsPoly.sub (g := fun _ => 1) (fun ℓ => ⟨.C (ℓ 1), by simp⟩) (isPoly_pow R f.imageIdeal)).exists_coeff
  obtain ⟨N, h, l⟩ := (h.and (eventually_gt_atTop c)).exists
  refine ⟨q, N, l, h, fun j => coeff_mem (q := fun j => (c.factorial : ℝ) • q j - (ascPochhammer ℝ c).coeff j • ClassSpace.push f 1)
    ((h.and (eventually_gt_atTop 0)).mono fun | m + 1, ⟨h, _⟩ => ?_)⟩
  simp only [smul_sub, sum_sub_distrib, ← smul_comm (c.factorial : ℝ), ← Finset.smul_sum, ← h]
  simp only [smul_smul, ← sum_smul, mul_comm _ ((ascPochhammer ℝ c).coeff _)]
  rw [← eval_eq_sum_range' (by rwa [ascPochhammer_natDegree]), ← Nat.cast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose]
  convert Submodule.smul_mem _ (c.factorial : ℝ) (pow_mem_below R f p p' m) using 1; module

end GaussianVarieties.Weil
