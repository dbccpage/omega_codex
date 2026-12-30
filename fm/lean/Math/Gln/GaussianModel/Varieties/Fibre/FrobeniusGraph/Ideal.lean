import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.Transversality
import Gln.GaussianModel.Varieties.Jets.ShortExact
import Gln.GaussianModel.Varieties.WeilCohomology.IdealPowerPolynomial
import Gln.GaussianModel.Cohomology.Weil.Nilpotent

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties
open GaussianCohomology RamanujanBound RamanujanBound.Variety Function GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Finset

namespace Embedded
variable {A B : Type} [CommRing A] [CommRing B] {X : Variety A} {P : Factor} {m : ℕ} (e : Embedded X (P.power m)) (q : ℕ) (σ τ : Equiv.Perm (Fin m))

@[simp] theorem permute_system (i j) : (e.permute σ).ring ((e.system i).val j) = (e.system (σ i)).val j := by simp [system]
@[simp] theorem permute_deg (i) : (e.permute σ).deg (e.system i).deg = (e.system (σ i)).deg := (e.lift_degree ..).trans (by simp [Pi.single_apply])
@[simp] theorem frob_system (p n : ℕ) [Fact p.Prime] [CharP A p] (i j) : (e.frob p n).ring ((e.system i).val j) = (e.system i).val j ^ p ^ n := by simp [system]

theorem permute_inv (h : σ * τ = 1) : (e.permute τ).comp (e.permute σ) = .id X := by
  replace h (i) : σ (τ i) = i := congr($h i)
  exact e.hom_ext (fun v => show (e.permute σ).ring ((e.permute τ).ring ((e.system v.1).val v.2)) = (e.system v.1).val v.2 by rw [permute_system, permute_system, h])
    fun i => show (e.permute σ).deg ((e.permute τ).deg (e.system i).deg) = (e.system i).deg by rw [permute_deg, permute_deg, h]

def equation (s : Fin m × P.Var × P.Var) : (X.prod X).A := (X.fst X).ring ((e.system s.1).val s.2.1) ^ q * (X.snd X).ring ((e.system (σ s.1)).val s.2.2) -
  (X.fst X).ring ((e.system s.1).val s.2.2) ^ q * (X.snd X).ring ((e.system (σ s.1)).val s.2.1)

theorem equation_mem (s) : e.equation q σ s ∈ (X.prod X).deg (q • (e.system s.1).deg, (e.system (σ s.1)).deg) := by
  refine sub_mem ?_ ?_ <;> exact (X.prod X).mul_mem ((X.prod X).pow_mem ((X.fst X).map_mem ((e.system _).mem _)) q) ((X.snd X).map_mem ((e.system _).mem _))
    (Prod.ext (add_zero _) ((congrArg (· + _) (smul_zero (A := X.G) q)).trans (zero_add _)))

def graph : Ideal (X.prod X).A := .span (.range (e.equation q σ))

instance : (X.prod X).Homog (e.graph q σ) := homog_span _ (Set.forall_mem_range.2 fun s => ⟨_, e.equation_mem q σ s⟩)

abbrev two : Embedded (X.prod X) ((P.power m).prod (P.power m)) := inferInstance

@[simp] theorem two_inl (i j) : (e.two.system (.inl i)).val j = (X.fst X).ring ((e.system i).val j) := MvPolynomial.aeval_X ..
@[simp] theorem two_inr (i j) : (e.two.system (.inr i)).val j = (X.snd X).ring ((e.system i).val j) := MvPolynomial.aeval_X ..

theorem map_graph [Algebra A B] {Y : Variety B} (e' : Embedded Y (P.power m)) : (e.graph q σ).map (e.two.change e'.two).ring = e'.graph q σ := by
  rw [graph, Ideal.map_span, ← Set.range_comp]
  exact congrArg (Ideal.span <| .range ·) (funext fun s => by simp only [comp_apply, equation, ← two_inl, ← two_inr, map_sub, map_mul, map_pow, change_system])

theorem exists_good_graph [IsNoetherianRing A] : ∃ g, ∀ t, e.two.GoodFrom ((X.prod X).O.sub (e.graph q σ ^ t)) (e.two.unit (g + t • Sum.elim (fun _ => q) 1)) := by
  obtain ⟨g, h⟩ := Jets.exists_goodFrom_prod (e := e.two) (X.prod X).O (fun _ : Unit => e.graph q σ) (fun _ => e.two.unit (Sum.elim (fun _ => q) 1))
    fun _ => Ideal.span_mono <| Set.range_subset_iff.2 fun s => ⟨Ideal.subset_span ⟨s, rfl⟩, by
      obtain ⟨v, h⟩ := e.two.sub_mem_cone (v := Sum.elim (q • Pi.single s.1 1) (Pi.single (σ s.1) 1)) (w := Sum.elim (fun _ => q) 1)
        (by rintro (i | i) <;> simp [Pi.single_apply] <;> split_ifs <;> simp)
      exact ⟨v, by rw [show e.two.unit v = _ from h, sub_sub_cancel, prod_unit, Sum.elim_comp_inl, Sum.elim_comp_inr, unit_times, unit_single, unit_single]; exact e.equation_mem q σ s⟩⟩
  exact ⟨g, fun t => by rw [e.two.unit_plus, e.two.unit_times]; simpa only [Fintype.sum_unique] using h (fun _ => t) (e.graph q σ ^ t) (by simp)⟩

variable {q σ} {Φ : Map X X} [Φ.Linear] (h : ∀ i j, Φ.ring ((e.system (σ i)).val j) = (e.system i).val j ^ q)
include h

theorem graph_le : e.graph q σ ≤ (X.prod X).core (RingHom.ker ((Map.id X).pair Φ).ring) := by
  have l (a) : ((Map.id X).pair Φ).ring ((X.fst X).ring a) = a := congr(($((Map.id X).fst_pair Φ)).ring a)
  have r (a) : ((Map.id X).pair Φ).ring ((X.snd X).ring a) = Φ.ring a := congr(($((Map.id X).snd_pair Φ)).ring a)
  exact Ideal.span_le.2 (Set.range_subset_iff.2 fun s => (mem_core (e.equation_mem q σ s)).2 (by
    simp only [RingHom.mem_ker, equation, map_sub, map_mul, map_pow, l, r, h]; ring))

theorem exists_mul_mem_graph (x : (X.prod X).Point) {f} (hf : f ∈ (X.prod X).core (RingHom.ker ((Map.id X).pair Φ).ring)) : ∃ u ∉ x.ideal, u * f ∈ e.graph q σ := by
  have l (a) : ((Map.id X).pair Φ).ring ((X.fst X).ring a) = a := congr(($((Map.id X).fst_pair Φ)).ring a)
  have r (a) : ((Map.id X).pair Φ).ring ((X.snd X).ring a) = Φ.ring a := congr(($((Map.id X).snd_pair Φ)).ring a)
  obtain ⟨C, _, _, ψ, ker, unit⟩ : ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C) (ψ : (X.prod X).A →ₐ[A] C),
      (∀ f, ψ f = 0 ↔ ∃ u ∉ x.ideal, u * f ∈ e.graph q σ) ∧ ∀ u ∉ x.ideal, IsUnit (ψ u) :=
    ⟨_, _, _, (Ideal.Quotient.mkₐ A ((e.graph q σ).map (algebraMap _ x.Ring))).comp (IsScalarTower.toAlgHom A _ x.Ring),
      fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Point.algebraMap_mem_map, fun u n => (IsLocalization.map_units (M := x.ideal.primeCompl) x.Ring ⟨u, n⟩).map (Ideal.Quotient.mk _)⟩
  have (i : Fin m) : ∃ c, ∀ j, ψ ((X.snd X).ring ((e.system i).val j)) = c * ψ ((X.fst X).ring (Φ.ring ((e.system i).val j))) := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨a, n⟩ := not_forall.1 (not_exists.1 (mt e.two.irr_le_iff.2 x.relevant) (.inl i))
    obtain ⟨c, one⟩ := ((unit ((X.fst X).ring ((e.system i).val a)) (by rw [← two_inl]; exact n)).pow q).exists_left_inv
    refine ⟨c * ψ ((X.snd X).ring ((e.system (σ i)).val a)), fun j => ?_⟩
    have := (ker (e.equation q σ (i, a, j))).2 ⟨1, x.ideal.one_notMem, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)⟩
    simp only [equation, h, map_sub, map_mul, map_pow] at this ⊢
    linear_combination c * this - ψ ((X.snd X).ring ((e.system (σ i)).val j)) * one
  choose c eq using this
  refine (ker f).1 (le_of_forms (J := RingHom.ker ψ) (fun s m => ?_) hf)
  have z : ((Map.id X).pair Φ).ring s.val = 0 := core_le m
  refine (Fibre.map_eq_prod_mul e.two (φ := ψ.comp ((X.fst X).alg.comp ((Map.id X).pair Φ).alg)) (c := Sum.elim 1 c) ?_ s.mem).trans
    (mul_eq_zero_of_right _ (show ψ ((X.fst X).ring (((Map.id X).pair Φ).ring s.val)) = 0 by rw [z, map_zero, map_zero]))
  intro i j
  change _ = Sum.elim (1 : Fin _ → C) c i * ψ ((X.fst X).ring (((Map.id X).pair Φ).ring ((e.two.system i).val j)))
  obtain i | i := i
  · rw [two_inl, l]; exact (one_mul _).symm
  · rw [two_inr, r]; exact eq i j

end Embedded

namespace Fibre
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {X Y : Variety k} [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] {f : Map X Y} [f.Linear]
  {x y : ClassSpace Y R} {r s : ℝ}

variable (f r x) in
def Carried : Prop := ∃ w, IsNilpotent (w - r • 1) ∧ push f w = x

namespace Carried

theorem zero : Carried f (0 : ClassSpace Y R) 0 := ⟨0, by simp⟩

theorem add : Carried f x r → Carried f y s → Carried f (x + y) (r + s) := fun ⟨v, a, e⟩ ⟨w, b, e'⟩ =>
  ⟨v + w, by simpa only [add_smul, add_sub_add_comm] using (Commute.all ..).isNilpotent_add a b, by simp [e, e']⟩

theorem mul (b : IsNilpotent (y - s • 1)) : Carried f x r → Carried f (x * y) (r * s) := fun ⟨w, a, e⟩ => ⟨w * pull f y, by
  convert (Commute.all ..).isNilpotent_add ((Commute.all _ (pull f y)).isNilpotent_mul_right a)
    (IsNilpotent.smul (a := pull f (y - s • 1)) (b.imp fun n z => by rw [← pull_pow, z, map_zero]) r) using 1
  simp [sub_mul, smul_sub, mul_smul], by rw [← push_mul, e]⟩

end Carried

theorem nilpotent_bundle {V : X.Mod} {r : ℕ} (b : X.BundleOfRank V r) : IsNilpotent (ord R V - (r : ℝ) • 1) := by
  simpa [Nat.cast_smul_eq_nsmul] using GaussianCohomology.Weil.isNilpotent_ord_sub R b

theorem Carried.twist (h : Carried f x r) (g) : Carried f (twist g x) r := by
  simpa [← twist_ord, mul_twist] using h.mul (nilpotent_bundle (V := Y.O.twist g) (r := 1) ⟨⟨inferInstance, flatOn_of_flat (M := Y.A)⟩, fun y => Module.finrank_self y.Ring⟩)

variable {I J : Ideal Y.A} [Y.Homog I] [Y.Homog J]

theorem map_of_near (l : I ≤ J) (h : ∀ x : Y.Point, ∀ a ∈ J, ∃ u ∉ x.ideal, u * a ∈ I) (x : Y.Point) :
    I.map (algebraMap _ x.Ring) = J.map (algebraMap _ x.Ring) :=
  (Ideal.map_mono l).antisymm (Ideal.map_le_iff_le_comap.2 fun a m => Point.algebraMap_mem_map.2 (h x a m))

theorem immersion_of_comp {Z : Variety k} [Z.Projective] (j : Map Z Y) (g : Map X Z) [j.Linear] [g.Linear] [g.Affine] [(j.comp g).IsClosedImmersion] (s : Surjective j.deg) :
    g.IsClosedImmersion := .of_forms _ fun x e b m => by
  obtain ⟨e, rfl⟩ := s e
  obtain ⟨s, hs, n⟩ := (j.pt x).exists_form
  obtain ⟨r, a, m, eq⟩ := (j.comp g).exists_pow_mul (g := e) s hs m
  exact ⟨j.form (s ^ r), fun m => n ((j.pt x).isPrime.mem_of_pow_mem r (by simpa using (j.mem_pt (s ^ r).mem).2 m)), j.ring a, by simpa using j.map_mem m,
    by simpa using eq⟩

variable (R) in
theorem carried_pow [i : f.IsClosedImmersion] {d c : ℕ} (p : Y.PureDim (d + c)) (q : X.PureDim d) (l : I ≤ f.imageIdeal)
    (h : ∀ x : Y.Point, ∀ a ∈ f.imageIdeal, ∃ u ∉ x.ideal, u * a ∈ I) (t : ℕ) : Carried f (ord R (Y.O.quot (I ^ t))) (∑ n ∈ range t, c.multichoose n : ℕ) := by
  have := i.affine
  let j := Y.cutMap f.imageIdeal
  obtain ⟨g, comp, _, _⟩ : ∃ g, j.comp g = f ∧ g.Linear ∧ g.Affine :=
    ⟨f.toCut f.imageIdeal fun _ => f.imageIdeal_eq_zero, rfl, ⟨Map.Linear.commutes (f := f)⟩, ⟨(Ideal.map_map ..).trans_le (Map.Affine.out (f := f))⟩⟩
  have : g.IsClosedImmersion := have : (j.comp g).IsClosedImmersion := by rwa [comp]
    immersion_of_comp j g surjective_id
  have one : push g (1 : ClassSpace X R) = 1 := (push_immersion_one R g).trans <| .symm <| ord_of_isoOn (Mod.toQuot (O _) g.imageIdeal) <| .of_bijective
    ⟨LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ g.imageIdeal).trans (eq_bot_iff.2 (le_of_forms fun s m => by
      obtain ⟨a, ha, (e : j.ring a = s.val)⟩ := s.mem
      exact e.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 ((f.mem_imageIdeal ha).2
        (congr(($comp.symm).ring a).trans ((congrArg g.ring e).trans (g.imageIdeal_eq_zero m)))))))), Submodule.mkQ_surjective _⟩
  rw [ord_of_isoOn _ (GaussianCohomology.Weil.isoOn_quotMap (Ideal.pow_right_mono l t) fun x _ _ a _ m => Point.algebraMap_mem_map.1 <| by
    rw [Ideal.map_pow, map_of_near l h, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ m),
    eq_sub_of_add_eq' ((isAdditive_ord R).sub_add_quot Y.O.onUniv (f.imageIdeal ^ t)), ← Weil.ordSub_eq]
  induction t with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Weil.ordSub_eq, ord_of_isoOn (Y.O.incl ⊤) (.of_bijective Submodule.topEquiv.bijective)]
    simpa using Carried.zero
  | succ t ih =>
    have b := (f.isLocalCompleteIntersectionOf_imageIdeal p q).bundle_pow t
    rw [← Nat.multichoose_eq] at b
    rw [sum_range_succ, Nat.cast_add, ← sub_add_sub_cancel _ (Weil.ordSub R Y.O (f.imageIdeal ^ t))]
    refine ih.add ⟨pull g (ord R (j.pull (Y.O.sub (f.imageIdeal ^ t)))), (nilpotent_bundle b).imp fun n z => by simpa using congr(pull g $z), ?_⟩
    refine .trans (show _ = push j (push g _) by simp only [push_push, comp]; rfl) ?_
    rw [← mul_one (pull g _), ← mul_push, one, mul_one, push_ord_of_le j Map.Affine.out .of_finite, ← ord_congr (Mod.pushPullCut ..), Weil.ord_modIdeal R Y.O,
      smul_eq_mul, ← pow_succ']

theorem Carried.dot {P : Factor} {m n d p : ℕ} (e : Embedded X (P.power m)) (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] [Algebra K R] [IsScalarTower k K R]
    [Fact p.Prime] [CharP k p] (pos : n ≠ 0) (pure : X.PureDim d) {σ} {x y : ClassSpace (X.prod X) R} :
    Carried ((Map.id X).pair (e.permute σ⁻¹)) x r → Carried ((Map.id X).pair (e.frob p n)) y s → x ⬝ y = r * s * (twisted K P (p ^ n) σ).ncard := by
  rintro ⟨v, a, rfl⟩ h
  obtain ⟨w, nil, eq⟩ := h.mul (y := pull (X.fst X) v) (s := r) (a.imp fun n z => by simpa using congr(pull (X.fst X) $z))
  have inv (σ τ) (h : σ * τ = 1) : ((Map.id X).prodMap (e.permute τ)).comp ((Map.id X).prodMap (e.permute σ)) = .id _ := by
    simp [Map.prodMap, ← Maps.comp_assoc (e.permute τ), e.permute_inv σ τ h, -Maps.comp_assoc, Maps.comp_assoc _ (X.snd X)]
  rw [mul_comm r, ← trace_twisted K e p pos pure σ nil, ← graph_mult, comp_mult, mul_dot, mul_comm _ y, ← eq, ← comp_Δ (CorrespondenceSpace.graph _), CorrespondenceSpace.graph_comp,
    push_eq_pull (inv σ σ⁻¹ (by simp)) (inv _ _ (by simp)), ← dot_push, Δ_dot, ← CorrespondenceSpace.graph_comp, ← graph_mult, ← CorrespondenceSpace.comp_assoc, graph_comp_graph]

end Fibre
end GaussianVarieties
