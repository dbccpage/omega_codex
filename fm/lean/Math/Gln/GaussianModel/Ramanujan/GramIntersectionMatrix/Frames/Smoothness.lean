import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Frames.LocalExistence
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.Codimension
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.ClosedImmersion

noncomputable section
namespace RamanujanBound.Variety
open Gram DualNumber
variable {k Φ T : Type} [Field k] [AddCommGroup T] [Module k T] {X : Variety k} {J : Ideal X.A} {x : X.Point} {a : X.A}

def Point.locally (x : X.Point) (J : Ideal X.A) : Ideal X.A := (J.map (algebraMap X.A x.Ring)).comap (algebraMap X.A x.Ring)

theorem Point.mem_locally : a ∈ x.locally J ↔ ∃ b ∉ x.ideal, b * a ∈ J := IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl ..
theorem Point.le_locally : J ≤ x.locally J := Ideal.le_comap_map
theorem Point.locally_mono : Monotone x.locally := fun _ _ h => Ideal.comap_mono (Ideal.map_mono h)
theorem Point.mul_mem_locally {b} (n : b ∉ x.ideal) : a * b ∈ x.locally J ↔ a ∈ x.locally J := by
  simpa [locally] using Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units x.Ring (⟨b, n⟩ : x.ideal.primeCompl))
theorem Point.exists_form_locally [X.Homog J] {f : X.Form} (h : f.val ∈ x.locally J) : ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val * f.val ∈ J := by
  obtain ⟨b, n, m⟩ := mem_locally.1 h
  obtain ⟨g, n⟩ := not_forall.1 (mt (X.O.mem_of_proj_mem (S := x.ideal)) n)
  have := X.O.proj_mem_of_mem (S := J) (m := b • f.val) m (g + f.deg)
  rw [X.O.proj_smul_right f.mem, add_sub_cancel_right] at this
  exact ⟨⟨g, _, X.O.proj_mem g b⟩, n, this⟩

namespace Placing
variable [X.Projective] {R : Subalgebra k (Φ → k)} (U : X.Placing R) (w : Φ)

theorem exists_units (g g' : X.G) : ∃ s t : X.Form, U.val w s.val = 1 ∧ U.val w t.val = 1 ∧ g + s.deg = g' + t.deg := by
  obtain ⟨s, t, a, b, e⟩ := (U.pt w).exists_cones (U.pt w) (g - g')
  rw [U.mem_pt] at a b
  exact ⟨⟨_, _, Submodule.smul_mem _ (U.val w s.val)⁻¹ s.mem⟩, ⟨_, _, Submodule.smul_mem _ (U.val w t.val)⁻¹ t.mem⟩, by simp [a], by simp [b],
    by dsimp only; rw [← e]; abel⟩

def Leibniz (D : X.A →ₗ[k] T) : Prop := ∀ a b, D (a * b) = U.val w a • D b + U.val w b • D a

def Spans (D : X.A →ₗ[k] T) (J : Ideal X.A) : Prop :=
  ∀ f : X.Form, U.val w f.val = 0 → D f.val = 0 → f.val ∈ (U.pt w).locally (J ⊔ (U.pt w).ideal ^ 2)

variable {U w} {D : X.A →ₗ[k] T}

theorem IsAtlas.mem_locally (h : U.IsAtlas) (full : ∀ s : X.Form, (∀ w, U.val w s.val = 0) → s.val ∈ J) {f : X.Form}
    (z : ∀ θ : R →ₐ[k] k[ε], (∀ φ, (θ φ).fst = φ.1 w) → θ (U.hom f.val) = 0) : f.val ∈ (U.pt w).locally (J ⊔ (U.pt w).ideal ^ 2) := by
  obtain ⟨s, σ, sec, ns, fix⟩ := h w
  obtain ⟨u, t, nu, nt, e⟩ := (U.pt w).exists_cones (U.pt w) f.deg
  let v := (Pi.evalAlgHom k _ w).comp R.val
  have rep (φ : R) : ∃ n : ℕ, ∃ a ∈ X.deg (n • s.deg), (a ∈ (U.pt w).ideal ↔ v φ = 0) ∧
      ∀ w, U.val w s.val ≠ 0 → φ.1 (σ w) * U.val w s.val ^ n = U.val w a := by
    obtain ⟨n, a, m, e⟩ := sec.regular φ.2
    exact ⟨n, a, m, by simp [U.mem_pt' m, ← e w ns, fix, ns, v], e⟩
  have two : ∀ φ ∈ RingHom.ker v * RingHom.ker v, ∃ n : ℕ, ∃ a ∈ X.deg (n • s.deg), a ∈ (U.pt w).ideal ^ 2 ∧
      ∀ w, U.val w s.val ≠ 0 → φ.1 (σ w) * U.val w s.val ^ n = U.val w a := fun φ m => by
    refine Submodule.mul_induction_on m (fun φ hφ ψ hψ => ?_) fun φ ψ ⟨i, a, ha, ma, ea⟩ ⟨j, b, hb, mb, eb⟩ => ?_
    · obtain ⟨i, a, ha, ma, ea⟩ := rep φ
      obtain ⟨j, b, hb, mb, eb⟩ := rep ψ
      exact ⟨i + j, _, X.mul_mem ha hb (add_smul ..).symm, sq (U.pt w).ideal ▸ Ideal.mul_mem_mul (ma.2 hφ) (mb.2 hψ),
        fun w n => by simp [← ea w n, ← eb w n]; ring⟩
    · exact ⟨i + j, _, add_mem (X.mul_mem ha (X.pow_mem s.mem j) (add_smul ..).symm) (X.mul_mem (X.pow_mem s.mem i) hb (add_smul ..).symm),
        add_mem (Ideal.mul_mem_right _ _ ma) (Ideal.mul_mem_left _ _ mb), fun w n => by simp [← ea w n, ← eb w n]; ring⟩
  obtain ⟨i, a, ha, ma, ea⟩ := two (U.hom f.val * U.hom u.val) <| Ideal.mul_mem_right _ _ <| by
    simpa [sq] using mem_sq_of_tangent v bot_le fun θ e _ => z θ e
  obtain ⟨j, b, hb, mb, eb⟩ := rep (U.hom t.val)
  have ns' := mt U.val_eq_zero ns
  rw [← Point.mul_mem_locally nu, ← Point.mul_mem_locally (mt (mb.trans (U.mem_pt w t).symm).1 nt),
    ← Point.mul_mem_locally (mt ((U.pt w).isPrime.mem_of_pow_mem (i + 1)) ns'), ← sub_add_cancel (_ * s.val ^ _) (t.val * s.val ^ (j + 1) * a)]
  refine Point.le_locally (Submodule.add_mem_sup (full ⟨_, _, sub_mem (X.mul_mem (X.mul_mem (X.mul_mem f.mem u.mem e) hb rfl) (X.pow_mem s.mem _) rfl)
    (X.mul_mem (X.mul_mem t.mem (X.pow_mem s.mem _) rfl) ha (by module))⟩ fun w' => ?_) (Ideal.mul_mem_left _ _ ma))
  by_cases n : U.val w' s.val = 0
  · simp [n]
  have := U.val_cross (sec.pt n) (X.mul_mem f.mem u.mem e) t.mem
  simp [← ea w' n, ← eb w' n] at this ⊢
  linear_combination U.val w' s.val ^ (i + j + 1) * this

def Leibniz.image (h : U.Leibniz w D) : Submodule k T where
  carrier := {t | ∃ f : X.Form, U.val w f.val = 0 ∧ D f.val = t}
  zero_mem' := ⟨⟨0, 0, zero_mem _⟩, by simp⟩
  smul_mem' c _ := fun ⟨f, z, e⟩ => ⟨⟨_, _, Submodule.smul_mem _ c f.mem⟩, by simp [z, e]⟩
  add_mem' := fun ⟨f, z, e⟩ ⟨g, z', e'⟩ =>
    let ⟨s, t, a, b, d⟩ := U.exists_units w f.deg g.deg
    ⟨⟨_, _, add_mem (X.mul_mem f.mem s.mem d) (X.mul_mem g.mem t.mem)⟩, by simp [h _ _, *]⟩

theorem Spans.exists_generators [FiniteDimensional k T] (s : U.Spans w D J) (h : U.Leibniz w D) : ∃ n ≤ Module.finrank k T, ∃ t : Fin n → X.A,
    (∀ i, t i ∈ (U.pt w).ideal) ∧ (U.pt w).ideal ≤ (U.pt w).locally (.span (.range t) ⊔ J) := by
  let B := Module.finBasis k h.image
  choose t zero e using fun i => (B i).2
  refine ⟨_, h.image.finrank_le, fun i => (t i).val, fun i => (U.mem_pt ..).2 (zero i), Ideal.map_le_iff_le_comap.1 ?_⟩
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (Localization.AtPrime.map_eq_maximalIdeal.trans_le (IsLocalRing.maximalIdeal_le_jacobson _)) ?_
  rw [smul_eq_mul, ← Ideal.map_mul, ← Ideal.map_sup, Ideal.map_le_iff_le_comap, ← sq, sup_assoc]
  refine le_of_forms fun f z => ?_
  rw [U.mem_pt] at z
  let N := Ideal.span (.range fun i => (t i).val)
  obtain ⟨g, m, z', d⟩ : ∃ g : X.Form, g.val ∈ N ∧ U.val w g.val = 0 ∧ D g.val = (⟨_, f, z, rfl⟩ : h.image) := by
    generalize (⟨_, f, z, rfl⟩ : h.image) = y
    induction B.mem_span y using Submodule.span_induction with
    | mem _ m => obtain ⟨i, rfl⟩ := m; exact ⟨t i, Ideal.subset_span ⟨i, rfl⟩, zero i, e i⟩
    | zero => exact ⟨⟨0, 0, zero_mem _⟩, by simp⟩
    | smul c _ _ ih => obtain ⟨f, m, z, e⟩ := ih; exact ⟨⟨_, _, Submodule.smul_mem _ c f.mem⟩, N.smul_of_tower_mem c m, by simp [z, e]⟩
    | add _ _ _ _ ih ih' =>
      obtain ⟨⟨f, m, z, e⟩, g, m', z', e'⟩ := ih, ih'
      obtain ⟨s, t, a, b, d⟩ := U.exists_units w f.deg g.deg
      exact ⟨⟨_, _, add_mem (X.mul_mem f.mem s.mem d) (X.mul_mem g.mem t.mem)⟩, add_mem (N.mul_mem_right _ m) (N.mul_mem_right _ m'),
        by simp [h _ _, z, z', e, e', a, b]⟩
  obtain ⟨u, u', a, b, deg⟩ := U.exists_units w f.deg g.deg
  refine (Point.mul_mem_locally (b := u.val) (by simp [U.mem_pt, a])).1 ?_
  rw [← sub_add_cancel (f.val * _) (g.val * u'.val)]
  exact add_mem (Point.locally_mono le_sup_right (s ⟨_, _, sub_mem (X.mul_mem f.mem u.mem deg) (X.mul_mem g.mem u'.mem)⟩ (by simp [z, z'])
    (by simp [h _ _, z, z', a, b, d]))) (Point.le_locally (Ideal.mem_sup_left (N.mul_mem_right _ m)))

variable [FiniteDimensional k T] {W : Variety k} [W.Projective] (f : Map W X) [f.Onto] (ker : RingHom.ker f.ring = J) {η : X.Point}

omit [W.Projective] in
include ker in
theorem Spans.spanFinrank_le (s : U.Spans w D J) (leib : U.Leibniz w D) {z : W.Point} (e : f.pt z = U.pt w) :
    (IsLocalRing.maximalIdeal z.Ring).spanFinrank ≤ Module.finrank k T := by
  obtain ⟨n, few, t, m, gen⟩ := s.exists_generators leib
  rw [← e] at m gen
  let π : X.A →+* z.Ring := (algebraMap W.A z.Ring).comp f.ring
  have mem a : π a ∈ IsLocalRing.maximalIdeal z.Ring ↔ a ∈ (f.pt z).ideal :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff z.Ring z.ideal _).trans (Map.Onto.mem_pt f).symm
  have : IsLocalRing.maximalIdeal z.Ring = .span (.range (π ∘ t)) := by
    refine le_antisymm ?_ (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => (mem _).2 (m i)))
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    refine (Map.Onto.surjective (f := f)).forall.2 fun a ha => ?_
    obtain ⟨b, nb, hb⟩ := Point.mem_locally.1 (gen ((Map.Onto.mem_pt f).2 ha))
    have := Ideal.mem_map_of_mem π hb
    rwa [Ideal.map_sup, show J.map π = ⊥ by simp [π, ← Ideal.map_map, (Ideal.map_eq_bot_iff_le_ker _).2 ker.ge], sup_bot_eq, Ideal.map_span,
      ← Set.range_comp, map_mul, Ideal.unit_mul_mem_iff_mem _ (not_not.1 (mt (mem b).1 nb))] at this
  rw [this]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans <|
    le_trans (by simpa using! Set.ncard_image_le (f := π ∘ t) Set.finite_univ) few

theorem dim_le_ring (le : η ≤ x) (top : IsMax x) : η.dim ≤ ringKrullDim x.Ring := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height x.ideal]
  exact WithBot.coe_le_coe.2 (by simpa [Point.dim_eq_zero.2 top] using Point.le_height le)

theorem Spans.dim_le (s : U.Spans w D η.ideal) (leib : U.Leibniz w D) (le : η ≤ U.pt w) : η.dim ≤ Module.finrank k T := by
  obtain ⟨z, e⟩ := Map.Onto.exists_pt (X.cutMap η.ideal) (Ideal.mk_ker.trans_le le)
  have := (dim_le_ring (generic_le z) ((Map.Onto.isMax_pt (X.cutMap _)).1 (e ▸ U.isMax_pt w))).trans (ringKrullDim_le_spanFinrank_maximalIdeal _)
  rw [← dim_pt_cut, pt_generic_cut] at this
  exact le_trans (by exact_mod_cast this) (s.spanFinrank_le _ Ideal.mk_ker leib e)

theorem Spans.eq_zero (s : U.Spans w D η.ideal) (leib : U.Leibniz w D) (le : η ≤ U.pt w) (dim : Module.finrank k T ≤ η.dim) {g : X.Form}
    (m : g.val ∈ η.ideal) : D g.val = 0 := by_contra fun ne => by
  have z' := U.val_eq_zero (le m)
  have := Spans.dim_le (U := U) (D := (k ∙ D g.val).mkQ ∘ₗ D) (fun f z d => ?_) (fun a b => by simp [leib a b]) le
  · have := (k ∙ D g.val).finrank_quotient_add_finrank
    rw [finrank_span_singleton ne] at this; omega
  obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 d)
  obtain ⟨u, v, a, b, deg⟩ := U.exists_units w f.deg g.deg
  rw [← Point.mul_mem_locally (b := u.val) (by simp [U.mem_pt, a]), ← sub_add_cancel (f.val * _) (c • (g.val * v.val))]
  exact add_mem (s ⟨_, _, sub_mem (X.mul_mem f.mem u.mem deg) (Submodule.smul_mem _ c (X.mul_mem g.mem v.mem))⟩ (by simp [z, z'])
    (by simp [leib _ _, z, z', a, b, e])) (Point.le_locally (Ideal.mem_sup_left (Submodule.smul_of_tower_mem _ c (Ideal.mul_mem_right _ _ m))))

omit [X.Projective] [FiniteDimensional k T] in
theorem Spans.mono {J'} (s : U.Spans w D J) (l : J ≤ J') : U.Spans w D J' := fun f a b => Point.locally_mono (sup_le_sup_right l _) (s f a b)

include ker in
theorem smooth_of_spans [PerfectField k] (l : J ≤ η.ideal) (dim : Module.finrank k T ≤ η.dim)
    (h : ∀ x ∈ X.zeros J, IsMax x → η ≤ x ∧ ∃ (w : Φ) (D : X.A →ₗ[k] T), U.pt w = x ∧ U.Leibniz w D ∧ U.Spans w D J) :
    W.SmoothAlong ⊥ := RegularAlong.smooth fun y _ => by
  obtain ⟨z, yz, top⟩ := y.exists_isMax
  obtain ⟨η, rfl⟩ := Map.Onto.exists_pt f (ker.trans_le l)
  obtain ⟨le, w, D, e, leib, s⟩ := h _ (ker ▸ Map.Onto.ker_le f z) (by simpa)
  refine Point.regular_of_le (.of_spanFinrank_maximalIdeal_le _ (le_trans ?_ (dim_le_ring ((Map.Onto.pt_le_pt f).1 le) top))) yz
  rw [Map.Onto.dim_pt] at dim
  exact_mod_cast (s.spanFinrank_le f ker leib e.symm).trans dim
end Placing

theorem Point.le_locally_of_smooth [X.Projective] [X.Homog J] {P : Ideal X.A} (s : (X.cut J).SmoothAlong ⊥) (h : X.zeros J ⊆ X.zeros P)
    (l : J ≤ x.ideal) : P ≤ x.locally J := fun a m => by
  obtain ⟨y, rfl⟩ := Map.Onto.exists_pt (X.cutMap J) (Ideal.mk_ker.trans_le l)
  obtain ⟨t, irr, nt⟩ := SetLike.not_le_iff_exists.1 ((X.cutMap J).pt y).relevant
  obtain ⟨n, e⟩ := zeros_subset_iff.1 h (Ideal.mul_mem_mul m irr)
  have := s.regular y (by simp)
  obtain ⟨⟨⟨b⟩, nb⟩, z⟩ := (IsLocalization.map_eq_zero_iff y.ideal.primeCompl y.Ring _).1
    (IsNilpotent.map (r := Ideal.Quotient.mk J (a * t)) ⟨n, Ideal.Quotient.eq_zero_iff_mem.2 e⟩ _).eq_zero
  exact (mul_mem_locally nt).1 (mem_locally.2 ⟨b, mt (Map.Onto.mem_pt _).1 nb, Ideal.Quotient.eq_zero_iff_mem.1 z⟩)

theorem SmoothAlong.isLocalCompleteIntersectionOf_of_zeros [X.Projective] [X.Integral] [X.Homog J] (h : X.SmoothAlong J) (s : (X.cut J).SmoothAlong ⊥)
    (e : ∀ y, y ∈ X.zeros J ↔ x ≤ y) : X.IsLocalCompleteIntersectionOf J (X.dim - x.dim) := fun y m =>
  (h.isLocalCompleteIntersection_of_smoothAlong s y m).imp fun l q => by
    refine ⟨q, Nat.cast_injective ((Point.Equations.length_eq_height ⟨fun t m => (e x).2 le_rfl (q.mem t m), q.regular, fun a ha => ?_⟩
      ((e y).1 m)).trans x.height_eq)⟩
    obtain ⟨b, nb, hb⟩ := Point.mem_locally.1 (Point.le_locally_of_smooth s (fun y => (e y).1) m ha)
    obtain ⟨c, nc, hc⟩ := q.span _ hb
    exact ⟨c * b, y.isPrime.mul_notMem nc nb, by rwa [mul_assoc]⟩

theorem Point.mem_locally_mul [X.Projective] [X.Homog J] (h : Algebra.IsSmoothAt k x.ideal) (s : (X.cut J).SmoothAlong ⊥) (l : J ≤ x.ideal)
    (m : a ∈ J) (two : a ∈ x.ideal ^ 2) : a ∈ x.locally (x.ideal * J) := by
  obtain ⟨y, e⟩ := Map.Onto.exists_pt (X.cutMap J) (Ideal.mk_ker.trans_le l)
  refine mem_locally.2 <| (isSmoothAt_cut_iff e h).1 (s y (by simp)) a m fun D => ?_
  rw [sq] at two
  refine Submodule.mul_induction_on two (fun a ha b hb => ?_) fun a b e f => ?_
  · rw [D.leibniz, Smoothness.smul_eq_zero_of_mem ha, Smoothness.smul_eq_zero_of_mem hb, add_zero]
  · rw [map_add, e, f, add_zero]
end RamanujanBound.Variety
