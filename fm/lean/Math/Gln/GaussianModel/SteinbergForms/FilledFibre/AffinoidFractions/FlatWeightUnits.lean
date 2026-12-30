import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.AnnulusRing

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small)
open SteinbergForms.Filling.Stage (Back)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {b : Back L} {Z : AnnulusStageData L A} {β : Rim →₀ ℝ} {S : Set Site} [m.AtLeastTwo]

omit [m.AtLeastTwo] in
theorem count_add_count_le (x y : Bop K) (s t) : x.count s + y.count t ≤ 1 + (x * y).count (s + t) := by
  obtain ⟨b, d, p, -, r, -⟩ := y.exists_right_inverse t
  have := Bop.count_le_add s x (x * y * b)
  grw [d.count_mul_right (t := s + t), mul_assoc, ← mul_one_sub, Bop.count_le_rank s (x * _), Bop.rank_mul_le_right, Bop.rank_one_sub p.idem, r] at this
  linarith

namespace AnnulusStageData.Complete
variable (h : Z.Complete b) (cS : S.Countable)
include h cS

open Classical in
theorem exists_frac (miss : ∀ r, β r ≠ 0 → A.Misses r) : ∃ B, ∀ (k : ℕ), ∀ η ∈ Ioc (0 : ℝ) 1, ∃ p : Set G × ℝ, p.1 ∈ 𝓝 1 ∧ 0 < p.2 ∧
    ∃ 𝒳 : ∀ V : (Finset.Iic k).image (edgeCircles L A), Set (L.Listing (gauss m) V), (∀ V, 𝒳 V ∈ lists L (Subtype.val V)) ∧
    ∀ X : ∀ V : (Finset.Iic k).image (edgeCircles L A), L.Listing (gauss m) V,
      (∀ V, ((X V).unit = Z.unit ∧ ∀ j, (X V).leaves j ⊆ b.home ∧ (X V).piece j ⊆ Z.reach V) ∧ X V ∈ 𝒳 V) → ∃ a ∈ Z.Frac B k, p ≤ Z.modulus a B k ∧ (∀ y, (a y).On Sᶜ) ∧
        (∀ y ∈ b.home ×ˢ region A (coords m) k, Deep (baseWeightValuation y.2.base β + η * (low y.2 (border m) - 3)) (a y)) ∧
        ∀ V, ∑ j, (X V).share ((X V).leaves j) * (1 - (a ((X V).point j)).count (η + baseWeightValuation ((X V).point j).2.base β)) ≤ η := by
  obtain ⟨⟨stock, unit, reach⟩, h⟩ := h
  obtain ⟨H, pH, hH⟩ := exists_abs_flatWeight_le β
  refine ⟨H + 1, fun k η ⟨pη, lη⟩ => ?_⟩
  obtain ⟨rule, large, h⟩ := h (H + 1) k
  have I := interior_region (A := A) (W := coords m) k
  obtain ⟨δ, pδ, μ, pμ, make⟩ := make_on (𝒱 := (Finset.Iic k).image (edgeCircles L A)) Nat.AtLeastTwo.prop stock (I.ask 0 η) large
    (Finset.forall_mem_image.2 fun j _ => ⟨(rims_pairwise_apart_and_holds_margin j).1, _, margin_pos j, (rims_pairwise_apart_and_holds_margin j).2⟩) (border_smul_mem η) (fun j => by simp; positivity) miss
  have slow : Tendsto (fun p => (low p.1 (η • border m) + baseWeightValuation p.1.base β + 0) - (low p.2 (η • border m) + baseWeightValuation p.2.base β + 0))
      (Potential.close (region A (coords m) k)) (𝓝 0) := (tendsto_iff_ultrafilter ..).2 fun 𝒲 l =>
    let ⟨_, a, b⟩ := (mild_total (border_smul_mem η) β 0).slow I 𝒲 l; by simpa only [sub_self] using a.sub b
  obtain ⟨Y₀, around, I₀⟩ := I.around
  obtain ⟨r, pr, near, inside⟩ := ((eventually_blob (slow.eventually_le_const pη)).and (eventually_blob around)).exists_gt
  obtain ⟨p, u, o, Y, θ, inner, make⟩ := make _ univ_mem r pr
  obtain ⟨p, u, o, h⟩ := h p u o
  have J : Interior A (coords m) Y := ⟨μ, pμ, inner⟩
  obtain ⟨𝒳, long, make⟩ := make ((J.union I₀).ask θ)
  refine ⟨p, u, o, 𝒳, long, fun X hX => ?_⟩
  obtain ⟨T, good, make⟩ := make X (by rwa [unit, reach])
  obtain ⟨Φ, ⟨g, fix, mem⟩, rel, sum⟩ := make 1 {T} (Shrinks.one.mono pδ.le) (finite_singleton T) (by simp) (forall_eq.2 ⟨good.1.mono subset_union_left le_rfl,
    (good.2.onto subset_union_left).weaken fun z i => by
    simp only [J.divisorWeight_eq_powNeg_of_interior (border_smul_mem _) i, Leaf.negPower_le_negPower, map_smul, smul_eq_mul, Interior.ask_err]
    linarith [mul_le_mul_of_nonpos_right (show η ≤ H + 1 by linarith) (low_border_le (m := m) (J.log_ne i)), neg_le_of_abs_le (hH z.base)]⟩) ∅ (empty_subset _) countable_empty
  obtain ⟨frac, le⟩ := h _ g fix (mem T rfl)
  obtain ⟨R, sR, cR, oR⟩ := Z.sites frac
  obtain ⟨Q, -, iQ, dQ⟩ := SteinbergForms.Filling.Stage.exists_room (cS.union L.countable)
  obtain ⟨g, fix, sub⟩ := Limit.exists_perm_into (T := Q) L.countable cR (by rwa [(dQ.mono_left subset_union_right).symm.sdiff_eq_left])
  refine ⟨g • Φ T, Z.perm frac fix, by rwa [Z.modulus_perm _ fix], fun y => ((oR y).perm g).mono (sub.trans (union_subset (fun _ h => (sR h.1 h.2).elim)
    (dQ.mono_left subset_union_left).subset_compl_left)), fun y i => Deep.perm ?_ g, by simpa using sum⟩
  have := rel Unit (fun _ => 1) (fun _ => T) (by simp) y i.1 (low y.2 (η • border m) + baseWeightValuation y.2.base β - 2 * η) (by
    rw [Fintype.sum_unique, show L.left 1 T = T by simp]
    exact good.2.mono (subset_univ _) (fun z j => .inr (inside y.2 i.2 z j))
      fun z j => Leaf.negPower_anti (by dsimp only [Interior.ask]; linarith [(near _ i.2 z j).out]))
  exact (this.mono (by simp; linarith)).of_eq (by simp)

theorem exists_pair (home : Z.O = b.home) (miss : ∀ r, β r ≠ 0 → A.Misses r) : ∃ B : Bool → ℝ, ∀ k : ℕ, ∃ (p : Set G × ℝ) (a : Bool → _), p.1 ∈ 𝓝 1 ∧ 0 < p.2 ∧
    (∀ s, a s ∈ Z.Frac (B s) k ∧ p ≤ Z.modulus (a s) (B s) k ∧ (∀ y, (a s y).On Sᶜ) ∧
      ∀ y ∈ Z.O ×ˢ region A (coords m) k, Deep (baseWeightValuation y.2.base (cond s β (-β)) - 1 / (k + 1)) (a s y)) ∧
    ∀ τ ≤ (k, k, k, k), ∃ X ∈ (Z.test τ.1 τ.2.1 τ.2.2.1 τ.2.2.2).lists, Z.Passes X (Z.test τ.1 τ.2.1 τ.2.2.1 τ.2.2.2).δ (a true * a false) p ∧
      Z.Passes X (Z.test τ.1 τ.2.1 τ.2.2.1 τ.2.2.2).δ (a false * a true) p := by
  classical
  choose B H using fun s => h.exists_frac cS (β := cond s β (-β)) (by cases s <;> simpa using miss)
  refine ⟨B, fun k => ?_⟩
  obtain ⟨stock, unit, reach⟩ := h.1
  have I := interior_region (A := A) (W := coords m) k
  obtain ⟨M, bound⟩ := exists_abs_le I.bounded (I.slow_low border_mem)
  have tiny (a : ℝ) {e : ℝ} (p : 0 < e) : ∀ᶠ x in 𝓝 0, a * x ≤ e := ((continuous_const_mul a).tendsto' 0 0 (mul_zero _)).eventually_le_const p
  obtain ⟨η, pη, lη, small, tests⟩ := ((eventually_le_nhds one_pos).and ((tiny (M + 3) (Nat.one_div_pos_of_nat (n := k))).and
    ((finite_Iic (k, k, k, k)).eventually_all.2 fun τ _ => tiny 2 (Z.test τ.1 τ.2.1 τ.2.2.1 τ.2.2.2).pos))).exists_gt
  choose p u o 𝒳 long H using (H · k η ⟨pη, lη⟩)
  replace u := inter_mem (u true) (u false); replace o := lt_min (o true) (o false)
  choose X hX mem fine test using fun V : (Finset.Iic k).image (edgeCircles L A) =>
    ((stock.out (V := V) (let ⟨j, _, e⟩ := Finset.mem_image.1 V.2; e ▸ (rims_pairwise_apart_and_holds_margin j).1)).and_eventually <| (eventually_all.2 (long · V)).and <| (eventually_fine u o).and <|
      lists_le (show ∀ᶠ X in L.long _ V.1, ∀ τ ≤ (k, k, k, k), ∀ e : V.1 = edgeCircles L A τ.1, e ▸ X ∈ (Z.test τ.1 τ.2.1 τ.2.2.1 τ.2.2.2).lists from
        (finite_Iic _).eventually_all.2 fun τ _ => eventually_all.2 (by generalize V.1 = V; rintro rfl; exact (Z.test ..).mem))).exists
  rw [unit, reach] at hX
  choose a frac le off deep sum using fun s => H s X fun V => ⟨hX V, mem V s⟩
  refine ⟨p true ⊓ p false, a, u, o, fun s => ⟨frac s, le_trans (by cases s <;> simp) (le s), off s, fun y i => (deep s y (home ▸ i)).mono
    (by linarith [mul_le_mul_of_nonneg_left (abs_le.1 (bound _ i.2)).1 pη.le])⟩, fun τ l => ?_⟩
  let V : (Finset.Iic k).image (edgeCircles L A) := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Iic.2 l.1)⟩
  suffices ∀ s, Z.Passes (X V) (2 * η) (a s * a !s) (p true ⊓ p false) from ⟨X V, test V τ l rfl, (this true).mono (tests τ l), (this false).mono (tests τ l)⟩
  refine fun s => ⟨fun j => ⟨subset_inter (home ▸ ((hX V).2 j).1) ((fine V j).1.trans inter_subset_right), (fine V j).2⟩, (hX V).1, ((hX V).2 · |>.2), ?_⟩
  refine le_trans ?_ ((add_le_add (sum s V) (sum (!s) V)).trans (two_mul η).ge)
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by have := (X V).covolume_pos; unfold Listing.share; positivity)
  generalize (X V).point j = y
  have := count_add_count_le (a s y) (a (!s) y) (η + baseWeightValuation y.2.base (cond s β (-β))) (η + baseWeightValuation y.2.base (cond (!s) β (-β)))
  rw [show η + baseWeightValuation y.2.base (cond s β (-β)) + (η + baseWeightValuation y.2.base (cond (!s) β (-β))) = 2 * η by cases s <;> simp <;> ring] at this
  rw [Pi.mul_apply]; linarith

end AnnulusStageData.Complete

theorem Region.exists_unit_of_flatWeight (X : Region L) (c : S.Countable) (h : X.Z.Complete b) (home : X.Z.O = b.home) (miss : ∀ r, β r ≠ 0 → X.A.Misses r) :
    ∃ u : X.Bˣ, u.1 ∈ X.ge c (baseWeightValuation ·.2.base β) ∧ u⁻¹.1 ∈ X.ge c (-baseWeightValuation ·.2.base β) := by
  obtain ⟨B, H⟩ := h.exists_pair (X.countable.union c) home miss
  obtain ⟨n, top⟩ := X.grows.out
  choose p a u o H pass using (H <| n ·); choose frac le off deep using H
  have reg (s) : (a · s) ∈ X.Z.regular X.𝒦 := Subring.subset_closure ⟨(X.Z.sites <| frac · s), .inl ⟨_, n, top, .of_forall (frac · s)⟩⟩
  have ge (s) : X.AnnulusValuationGe (a · s) (baseWeightValuation ·.2.base (cond s β (-β))) := fun q => (top.eventually q.le_nth).mono fun i l y j =>
    ((deep i s y ⟨j.1, l.1 j.2⟩).mono (inf_le_right.trans (sub_le_sub_left l.2.2 _))).small q.pos.le
  let V : View X.Z X.𝒦.1 := ⟨_, _, u, o, squeeze_zero (o · |>.le) (fun i => (le i true).2.trans (X.Z.modulus_le ..)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp top)⟩
  have inj (s) : X.Z.Injective X.𝒦 ((a · s) * (a · !s)) := .of_forall fun v _ pos _ l => by
    let V : View X.Z v.𝒰.1 := ⟨_, _, (u <| v.out ·), (o <| v.out ·), V.tendsto.comp v.tendsto⟩
    have acts (s) : V.Acts (coords m) fun i => a (v.out i) s := .frac (top.comp v.tendsto) (.of_forall fun _ => ⟨frac _ s, le _ s⟩) fun _ => (AnnulusStageData.tame (reg s)).off _
    obtain ⟨k, x, y⟩ := exists_level pos.le l
    exact ⟨_, inter_subset_right.trans (X.A.zone_mono x le_rfl), (X.Z.inner_core k).1, fun a b c d Y i => ((acts s).mul (acts !s)).injOn
      (fun k N θ e => ((top.comp v.tendsto).eventually_ge_atTop (k + N + θ + e)).mono fun i (l : _ ≤ n _) =>
        (pass (v.out i) (k, N, θ, e) (by simp only [Prod.mk_le_mk]; omega)).imp fun _ h => ⟨h.1, s.rec h.2.2 h.2.1⟩) k a b c d Y (inner_mono i y)⟩
  choose C _ bound using fun s => exists_abs_flatWeight_le (cond s β (-β))
  choose f e off using fun s => X.exists_form (S := S) ⟨reg s, (off · s)⟩ (.const (-C s)) ((ge s).mono fun _ => neg_le_of_abs_le (bound s _))
  simp only [← e] at ge inj off
  have unit (s) : f s * f (!s) ∈ X.units S := ⟨mul_mem (off s) (off _), (Region.ge_mul (ge s) (ge _)).mono fun _ => by cases s <;> simp, .inr (inj s)⟩
  obtain ⟨w, e⟩ := Region.isUnit_incl (unit true)
  have r : X.incl (f true) * (X.incl (f false) * w⁻¹) = 1 := by rw [← mul_assoc, ← map_mul]; exact (congrArg (· * _) e).symm.trans w.mul_inv
  refine ⟨⟨_, _, r, (Region.isUnit_incl (unit false)).mul_right_injective ?_⟩, isFrac ⟨off true, ge true⟩, _, unit true, f false,
    ⟨off _, (ge false).mono fun _ => by simp⟩, (congrArg (_ * ·) e).symm.trans (w.inv_mul_cancel_right _)⟩
  dsimp only; rw [map_mul, mul_assoc, Bool.not_false, ← mul_assoc (X.incl (f true)), r]; simp
end SteinbergForms.Filling.Stokes
