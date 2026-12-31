import Gln.GaussianModel.SteinbergForms.Legs.Places.TwistedPlaces
import Gln.GaussianModel.SteinbergRankThree.Shimura.FrobeniusFlow
import Gln.GaussianModel.MaassForms.TwoLegs.Square.HighLegLimit

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Motives Filter Topology
open GaussianFoundations.Ideles (pnorm primeClass)
open Maass.Legs (Cl fine)
open Maass.Legs.Square (tendsto_mul_fine recurrent)
open SteinbergRankThree (Origin Artin)

variable {K : Type} [Field K] [NumberField K] {Z : Flow} {ε : ℝ}

def ends (A : Artin Z K) : Filter (Z × Cl K) := comap Prod.fst (remote Z) ⊓ 𝓟 A.rel

section
variable (A : Artin Z K)

theorem eventually_ends {Q : Z × Cl K → Prop} : (∀ᶠ y in ends A, Q y) ↔ ∀ᶠ z in remote Z, ∀ c, (z, c) ∈ A.rel → Q (z, c) := by
  rw [ends, eventually_inf_principal, eventually_comap]; exact eventually_congr (.of_forall fun z => by aesop)

theorem mem_ends : ∀ᶠ y in ends A, y ∈ A.rel := mem_inf_of_right (mem_principal_self _)

instance : (ends A).NeBot := by
  choose z h using fun t => A.surjective (Ideles.real K t)
  exact Tendsto.neBot (f := fun t => (z t, Ideles.real K t)) (x := atTop) (tendsto_inf.2
    ⟨tendsto_comap_iff.2 (tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp [A.pos_eq (h t)])), tendsto_principal.2 (.of_forall h)⟩)

theorem tendsto_ends (y : Z × Cl K) : Tendsto (y * ·) (ends A) (remote Z ×ˢ fine K) := by
  have t : Tendsto Prod.fst (ends A) (remote Z) := tendsto_comap.mono_left inf_le_left
  exact .prodMk (((tendsto_mul_remote y.1 1).comp t).congr (by simp)) ((tendsto_mul_fine y.2).comp
    (tendsto_comap_iff.2 ((tendsto_comap.comp t).congr' ((mem_ends A).mono fun _ => A.pos_eq))))

theorem tendsto_mul_ends {y} (m : y ∈ A.rel) : Tendsto (y * ·) (ends A) (ends A) :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_ends A y).fst, tendsto_principal.2 ((mem_ends A).mono fun _ => mul_mem m)⟩

theorem eventually_class {U : Set (Cl K)} (h : U ∈ 𝓝 1) : ∀ᶠ z in 𝓝 (1 : Z), ∃ c ∈ U, (z, c) ∈ A.rel := by
  obtain ⟨f, r⟩ := A.exists_hom
  exact (A.isOpen_group.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : A.group)).ge
    (((map_continuous f).tendsto' 1 1 (map_one f)).eventually_mem h |>.mono fun z m => ⟨_, m, r z⟩)
end

structure Steady (f : Z × Cl K → ℝ) : Prop where
  mem (y) : f y ∈ Set.Icc 0 1
  near : ∀ ε > 0, ∃ r > 0, ∃ U ∈ 𝓝 (1 : Cl K), ∀ᶠ y in remote Z ×ˢ fine K, ∀ x : Z × Cl K, dist x.1 y.1 < r → x.2 / y.2 ∈ U → f y ≤ f x + ε

def limit (A : Artin Z K) (f : Z × Cl K → ℝ) (y : Z × Cl K) : ℝ := liminf (fun x => f (y * x)) (ends A)

variable {O : Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O) {f f' : C.Z × Cl K → ℝ}

def Falls (f f' : C.Z × Cl K → ℝ) (Q : Prime → Prop) (e : Prime → Cl K) : Prop :=
  ∀ ε > 0, ∀ᶠ y in remote C.Z ×ˢ fine K, ∀ᶠ t in twisted C, Q t.P → f' (y * (t.u, e t.P)) ≤ f y + ε

structure IsOrbit (i : K →+* Qbar) (f : C.Z × Cl K → ℝ) : Prop extends Steady f where
  falls : Falls C f f (fun P => pnorm (P.under i) = P.p) fun P => primeClass (P.under i)

variable {C} [C.Usual] {i j : K →+* Qbar}

namespace IsOrbit
variable (h : IsOrbit C i f)
include h

theorem eventually_le_of {y a} (k : ∀ᶠ t in twisted C, pnorm (t.P.under i) = t.P.p → f (y * (t.u, primeClass (t.P.under i))) ≤ a) (e : 0 < ε) :
    ∀ᶠ x in ends (C.W.artin i), f (y * x) ≤ a + ε := by
  obtain ⟨r, p, U, u, near⟩ := h.near _ e
  obtain ⟨V, v, sub⟩ := exists_nhds_one_split (inv_mem_nhds_one _ u)
  filter_upwards [(tendsto_ends _ y).eventually near, mem_ends _, (tendsto_ends _ 1).fst.eventually
    (dense_twisted (k.and (Twist.artin i v)) ((eventually_class (C.W.artin i) v).and (Metric.ball_mem_nhds 1 p)))] with x near m ⟨t, ⟨k, a⟩, ⟨c, o, n⟩, d⟩
  rw [one_mul] at n d
  obtain ⟨one, b⟩ := a (c⁻¹ * x.2) (by simpa [Prod.mul_def] using mul_mem (inv_mem n) m)
  have := near (y * (t.u, primeClass (t.P.under i))) (by simpa [dist_comm] using (dist_mul_right _ _ t.u).trans_lt d) (by
    simpa [← mul_div_assoc] using sub _ o _ b)
  linarith [k one]

theorem eventually_le (e : 0 < ε) : ∀ᶠ y in remote C.Z ×ˢ fine K, ∀ᶠ x in ends (C.W.artin i), f (y * x) ≤ f y + ε :=
  (h.falls _ (half_pos e)).mono fun _ k => by simpa only [add_assoc, add_halves] using h.eventually_le_of k (half_pos e)

theorem limit_le (e : 0 < ε) : ∀ᶠ y in remote C.Z ×ˢ fine K, limit (C.W.artin i) f y ≤ f y + ε :=
  (h.eventually_le e).mono fun _ k => liminf_le_of_frequently_le k.frequently (isBoundedUnder_of ⟨0, fun _ => (h.mem _).1⟩)

theorem tendsto (y) : Tendsto (fun x => f (y * x)) (ends (C.W.artin i)) (𝓝 (limit (C.W.artin i) f y)) := by
  refine tendsto_order.2 ⟨fun a l => eventually_lt_of_lt_liminf l (isBoundedUnder_of ⟨0, fun _ => (h.mem _).1⟩), fun a l => ?_⟩
  obtain ⟨b, l, k⟩ := exists_between l
  obtain ⟨x, l, m, k⟩ := ((frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le _ fun _ => (h.mem _).2) l).and_eventually
    ((mem_ends _).and ((tendsto_ends _ y).eventually (h.eventually_le (sub_pos.2 k))))).exists
  filter_upwards [(tendsto_mul_ends _ (inv_mem m)).eventually k] with w k
  rw [mul_assoc, mul_inv_cancel_left] at k; linarith

theorem limit_mul (y) {x} (m : x ∈ (C.W.artin i).rel) : limit (C.W.artin i) f (y * x) = limit (C.W.artin i) f y :=
  tendsto_nhds_unique (h.tendsto _) (((h.tendsto y).comp (tendsto_mul_ends _ m)).congr (by simp [mul_assoc]))

theorem continuous (c) : Continuous fun z => limit (C.W.artin i) f (z, c) := Metric.continuous_iff.2 fun z ε e => by
  obtain ⟨r, p, U, u, near⟩ := h.near _ (half_pos e)
  have key a b (d : dist a b < r) := le_of_tendsto_of_tendsto (h.tendsto (b, c)) ((h.tendsto (a, c)).add_const (ε / 2))
    (((tendsto_ends _ (b, c)).eventually near).mono fun x k => k _ (by simpa) (by simpa using mem_of_mem_nhds u))
  exact ⟨r, p, fun w d => abs_lt.2 ⟨by linarith [key _ _ d], by linarith [key _ _ (dist_comm w z ▸ d)]⟩⟩
end IsOrbit

theorem exists_limit_le {Q : Prime → Prop} {e : Prime → Cl K} (q : ∀ P σ, P.IsFrob σ → turn σ j = i → Q P) (pos : ∀ P, Ideles.pos (e P) = Real.log P.p) :
    ∃ γ, C.Z.pos γ = 0 ∧ ∀ {f f'}, IsOrbit C i f → IsOrbit C j f' → Falls C f f' Q e →
      ∀ z c, limit (C.W.artin j) f' (z * γ, c) ≤ limit (C.W.artin i) f (z, c) := by
  obtain ⟨g, hg⟩ : ∃ g, turn (C.W.gal g) j = i := by
    let _ := j.toAlgebra
    have : Algebra.IsAlgebraic K Qbar := .tower_top (K := ℚ) K
    obtain ⟨σ, h⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (L := K) (E := Qbar) i.toRatAlgHom
    obtain ⟨g, e⟩ := C.W.surjective (.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ))
    exact ⟨g, e ▸ RingHom.ext (AlgHom.congr_fun h)⟩
  have often : ∃ᶠ t in twisted C, turn (C.W.gal t.u) j = i := fun h => by
    obtain ⟨s, t, n, k⟩ := ((tendsto_mul_remote g 1).comp (tendsto_real_remote _) |>.eventually
      (dense_twisted h (((map_continuous C.W.gal).tendsto' 1 1 (map_one _)).eventually (eventually_fixes i)))).exists
    refine n (RingHom.ext fun a => ((AlgEquiv.symm_apply_eq _).1 ((C.W.gal g).injective ?_)).symm)
    exact Eq.trans (by simpa using k a) congr($hg a).symm
  obtain ⟨𝒰, l, m⟩ : ∃ 𝒰 : Ultrafilter (Twist C), 𝒰 ≤ twisted C ∧ ∀ᶠ t : Twist C in 𝒰, turn (C.W.gal t.u) j = i :=
    have := frequently_iff_neBot.1 often
    (Ultrafilter.exists_le (twisted C ⊓ 𝓟 {t | turn (C.W.gal t.u) j = i})).imp fun _ l => ⟨l.trans inf_le_left, le_principal_iff.1 (l.trans inf_le_right)⟩
  choose w r using fun P => (C.W.artin j).surjective (e P)
  obtain ⟨γ, zero, lim⟩ := C.Z.isCompact_ker.ultrafilter_le_nhds (𝒰.map fun t => t.u * (w t.P)⁻¹) (by simp [Artin.pos_eq _ (r _), pos])
  refine ⟨γ, zero, fun {f f'} h h' falls z c => le_of_forall_pos_le_add fun ε p => ?_⟩
  replace p : 0 < ε / 3 := by positivity
  obtain ⟨x, mem, k, near⟩ := ((mem_ends _).and <| ((tendsto_ends _ (z, c)).eventually (falls _ p)).and
    ((h.tendsto (z, c)).eventually_le_const (lt_add_of_pos_right _ p))).exists
  have large := Integers.tendsto_log_prime.comp (tendsto_comap.comp (Twist.tendsto_prime (C := C)))
  have far : Tendsto (fun t : Twist C => (z, c) * x * (t.u, e t.P)) (twisted C) (remote C.Z ×ˢ fine K) := .prodMk
    (tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_atTop_add_const_left _ _ large))
    ((tendsto_mul_fine _).comp (tendsto_comap_iff.2 (by simpa [Function.comp_def, pos] using large)))
  refine le_of_tendsto (((h'.continuous c).tendsto _).comp (Tendsto.const_mul z lim)) ?_
  filter_upwards [m, l k, l (far.eventually (h'.limit_le p)), l (Twist.gal_eq_on j)] with t m k le same
  have conj := C.W.conj t.u⁻¹ mem
  rw [show (C.W.gal t.u⁻¹ : Qbar →+* Qbar).comp i = j by ext a; simp [← m]] at conj
  have := h'.limit_mul (z * (t.u * (w t.P)⁻¹), c) (mul_mem (r t.P) conj)
  rw [show (z * _, c) * _ = (z, c) * x * (t.u, e t.P) by simp [Prod.mul_def, mul_assoc, mul_comm (e _)]] at this
  exact this.symm.trans_le (by linarith [k (q _ _ t.isFrob ((RingHom.ext same).trans m))])

theorem exists_limit_eq {Q : Prime → Prop} {e e' : Prime → Cl K} (q : ∀ P σ, P.IsFrob σ → turn σ j = i ∨ turn σ i = j → Q P)
    (pos : ∀ P, Ideles.pos (e P) = Real.log P.p) (pos' : ∀ P, Ideles.pos (e' P) = Real.log P.p) : ∃ γ, C.Z.pos γ = 0 ∧
      ∀ {f f'}, IsOrbit C i f → IsOrbit C j f' → Falls C f f' Q e → Falls C f' f Q e' → limit (C.W.artin j) f' (γ, 1) = limit (C.W.artin i) f 1 := by
  obtain ⟨γ, a, l⟩ := exists_limit_le (C := C) (fun P σ f k => q P σ f (.inl k)) pos
  obtain ⟨δ, b, l'⟩ := exists_limit_le (C := C) (fun P σ f k => q P σ f (.inr k)) pos'
  refine ⟨γ, a, fun {f f'} h h' k k' => le_antisymm (by simpa [Prod.mk_one_one] using l h h' k 1 1) ?_⟩
  have le n (o : 1 ≤ n) : limit (C.W.artin i) f ((γ * δ) ^ n, 1) ≤ limit (C.W.artin j) f' (γ, 1) := by
    induction n, o using Nat.le_induction with
    | base => simpa using l' h' h k' γ 1
    | succ n _ ih => rw [pow_succ, ← mul_assoc]; exact (l' h' h k' ..).trans ((l h h' k ..).trans ih)
  exact (isClosed_le (h.continuous 1) continuous_const).mem_of_mapClusterPt (recurrent (γ * δ))
    ((eventually_ge_atTop 1).mono fun n o => by simpa [C.Z.phase_apply, a, b] using le n o)

end SteinbergForms.Legs
