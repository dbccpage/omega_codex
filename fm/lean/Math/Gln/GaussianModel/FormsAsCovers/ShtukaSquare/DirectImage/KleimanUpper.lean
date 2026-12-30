import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ExteriorProduct

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Function Set
open Grand.Variety (ev od map_ev map_oddEmbedding)
open Gens (all)
open scoped ENNReal NNReal

variable {R R₂ ι J 𝔾 : Type} [Sections R] [OpField R₂] [Group 𝔾] [MulSemiringAction 𝔾 R] {𝒮 : ℝ × ℝ → AddSubgroup R₂} {B : Space₂ 𝒮} {x : R →ₒ R₂}
  {𝔞 𝔟 𝔫 : Gens R₂} {γ : 𝔾 → R₂ ≃+* R₂} {t u w T C a : ℝ} {b : ι → ℝ} {P : ι → R}

theorem Space₂.exists_finite (B : Space₂ 𝒮) (h : 𝔞 ⊆ all 𝒮) (D) {δ : ℝ≥0∞} (p : 0 < δ) : ∃ 𝔟 ⊆ 𝔞, 𝔟.Finite ∧ (∀ p ∈ 𝔟, p.2 ≠ 0) ∧ B.excess 𝔞 𝔟 D ≤ δ := by
  let X (S : Finset {p ∈ 𝔞 | p.2 ≠ 0}) := B.ideal B.Γ ((↑) '' (S : Set {p ∈ 𝔞 | p.2 ≠ 0})) D
  have : B.G (B.ideal B.Γ 𝔞 D) (⨆ S, X S) = 0 := B.G.eq_zero <| B.ideal_le_iff.2 fun p m ξ k => by
    by_cases z : p.2 = 0; simp [z]
    exact Submodule.mem_iSup_of_mem {⟨p, m, z⟩} (B.smul_mem_ideal (by simp) k)
  rw [B.G.iSup_right (Y := X) (i := ∅) (Monotone.directed_le fun _ _ l => B.ideal_mono (image_mono (Finset.coe_subset.2 l))) (B.len_ne_top (B.isSub_Γ.ideal_le h))] at this
  obtain ⟨S, l⟩ := iInf_lt_iff.1 (this.trans_lt p)
  exact ⟨_, image_subset_iff.2 fun p _ => p.2.1, S.finite_toSet.image _, forall_mem_image.2 fun p _ => p.2.2, l.le⟩

theorem Space₂.Respects.even_excess {φ : R₂ ≃+* R₂} (r : B.Respects ⊥ φ) (h : IsAlgebra 𝒮) (a : 𝔞 ⊆ all 𝒮) (b : 𝔟 ⊆ all 𝒮) (D) :
    (B.even h).excess (𝔞.map φ) (𝔟.map φ) D = B.excess 𝔞 𝔟 D := by
  have this {𝔞} (a : 𝔞 ⊆ all 𝒮) : (B.even h).G ((B.even h).ideal (B.even h).Γ 𝔞 D) ⊥ = B.G (B.ideal B.Γ 𝔞 D) ⊥ := by
    rw [ideal, ideal, iSup_subtype', iSup_subtype']; exact (B.keeps_move h _).iSup (f := fun p : 𝔞 => p.1.2) D (a ·.2)
  have fin : B.G (B.ideal B.Γ (𝔟.map φ) D) ⊥ ≠ ∞ := B.len_ne_top (B.isSub_Γ.ideal_le (r.subset b))
  rw [← r.excess a b, Space₂.excess, Space₂.excess, len_eq_sub _ fin, len_eq_sub _ (this (r.subset b) ▸ fin), ← ideal_union, ← ideal_union, this (r.subset b),
    this (union_subset (r.subset b) (r.subset a))]

namespace HasImage
section
variable {Y : Space R} (h : HasImage B Y x)
include h

theorem generate₂ (t) (pa : 0 ≤ a) (pT : 0 < T) : B.G (B.Γ (t, a + T)) (⨆ s : sec R a, (B.Γ (t, T)).map (DistribSMul.toLinearMap B.Λ B.Amb (x s))) = 0 := by
  obtain l | p := le_or_gt t 0
  · exact B.G.eq_zero ((h.empty _ l).trans_le bot_le)
  obtain ⟨c, -, k⟩ := h.image p
  obtain ⟨Φ, i⟩ := k {a + T, a, 0} {(0, 1)} (by simp) (by simp) (by simpa using h.algebra.one_mem)
  have one := i.snd (ι := Unit) (P := 1) (b := 0) (T := a + T) (by simp) (by simp) (fun _ => const_mem (one_mem _)) h rfl
  have all := iSup_congr fun S : Finset (sec R a) => i.snd (ι := S) (P := (·.1.1)) (b := fun _ => a) (T := a + T) (by simp) (by simp) (·.1.2) h rfl
  simp only [Prod.mk_sub_mk, sub_zero, add_sub_cancel_left, ← ENNReal.mul_iSup] at all
  rw [← len_iSup Y.G fun s : sec R a => Y.im s T, ← len_iSup B.G fun s : sec R a => (B.Γ (t, T)).map (DistribSMul.toLinearMap B.Λ B.Amb (x s))] at all
  have le : ⨆ s : sec R a, (B.Γ (t, T)).map (DistribSMul.toLinearMap B.Λ B.Amb (x s)) ≤ B.Γ (t, a + T) :=
    iSup_le fun s => Submodule.map_le_iff_le_comap.2 fun _ m => by simpa using B.smul_mem (h.snd_mem s.2) m
  rw [len_eq_sub _ (B.len_ne_top le), sup_eq_right.2 le, all, tsub_eq_zero_iff_le]
  refine le_trans (B.G.mono_left (le_iSup_of_le () fun ξ m => ?_)) (one.trans_le (mul_le_mul_right ?_ _))
  · exact ⟨ξ, by simpa, by simp⟩
  simpa [h.generate pa pT] using Y.G.triangle (Y.Γ (a + T)) (⨆ s : sec R a, Y.im s T) ⊥

end

variable {Y : Geometry R} (h : HasImage B Y.toSpace x) [Finite ι] (mem : ∀ l, P l ∈ sec R (b l))
include h mem

theorem len_im {c 𝓓 𝓢 Φ} (i : IsImage B Y.toSpace x t c 𝓓 𝓢 Φ) (one : (0, 1) ∈ 𝓢) (mT : T ∈ 𝓓) (ma : a ∈ 𝓓) (mb : ∀ l, b l ∈ 𝓓) {s : R} (m : s ∈ sec R a) :
    B.G ((B.Γ (t, T - a)).map (DistribSMul.toLinearMap B.Λ B.Amb (ev (x s)))) (B.odd (0, b ·) (x <| P ·) (t, T)) =
      .ofReal (c * ‖Φ 0 1‖) * Y.G (Y.im (ev s) (T - a)) (relations Y.Γ b P T) := by
  have e := i.snd (ι := Option ι) (P := (·.elim (ev s) (od <| P ·))) (b := (·.elim a b)) mT (Option.rec ma mb) (Option.rec (move_mem _ m) fun l => move_mem _ (mem l)) h one
  have e' := i.snd (P := (od <| P ·)) mT mb (fun l => move_mem _ (mem l)) h one
  rw [iSup_option, iSup_option, sup_comm, Gauge.sup_left, sup_bot_eq, sup_comm, Gauge.sup_left, sup_bot_eq, mul_add] at e
  simp only [Option.elim, map_ev, map_oddEmbedding, ← e'] at e
  rw [Prod.mk_sub_mk t 0 T a, sub_zero] at e
  exact (ENNReal.add_right_inj (B.len_ne_top ((Space₂.isSub_relations (B := B) h.algebra fun l => h.snd_mem (mem l)).le (t, T)))).1 e

theorem size {c 𝓓 𝓢 Φ} (i : IsImage B Y.toSpace x t c 𝓓 𝓢 Φ) (one : (0, 1) ∈ 𝓢) (mT : T ∈ 𝓓) (zero : 0 ∈ 𝓓) (mb : ∀ l, b l ∈ 𝓓) :
    B.G (B.Γ (t, T)) (B.odd (0, b ·) (x <| P ·) (t, T)) = .ofReal (c * ‖Φ 0 1‖ * (cokernel Y.toSpace mem).size T) := by
  have := h.len_im mem i one mT zero mb (const_mem (one_mem _))
  rw [map_one, map_one, map_one, sub_zero, show DistribSMul.toLinearMap B.Λ B.Amb (1 : R₂) = .id from LinearMap.ext (one_smul _), Submodule.map_id, Space.im, Y.times_one] at this
  rw [this, ← ENNReal.ofReal_toReal (Y.ne_top le_rfl), ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]; rfl

omit [Finite ι] mem in
theorem len_Γ {c 𝓓 𝓢 Φ} (i : IsImage B Y.toSpace x t c 𝓓 𝓢 Φ) (one : (0, 1) ∈ 𝓢) (mT : T ∈ 𝓓) (zero : 0 ∈ 𝓓) :
    B.G (B.Γ (t, T)) ⊥ = .ofReal (c * ‖Φ 0 1‖ * Y.len (Y.Γ T)) := by
  have := h.size (ι := Empty) (P := 0) (b := 0) (by simp) i one mT zero (by simp)
  rw [Space₂.odd, relations, iSup_of_empty] at this
  exact this.trans (congrArg (fun Z => ENNReal.ofReal (_ * (Y.G (Y.Γ T) Z).toReal)) (iSup_of_empty _))

variable (k : Translates B Y.toSpace x γ) (hom : Y.Uniform 𝔾 C) (pt : 0 < t) (pu : 0 < u) (pT : 0 < T) (le : C * u ≤ T) (pos : B.G (B.Γ (t, u)) ⊥ ≠ 0)
include k hom pt pu le pos

theorem upper_finite [Fintype J] {Gen Rel : J → Gens R₂} {s ε : ℝ≥0} (fin : ∀ j, (Gen j ∪ Rel j).Finite) (sub : ∀ j, ∀ p ∈ Gen j ∪ Rel j, p.2 ∈ 𝒮 p.1 ∧ p.2 ≠ 0)
    (deg : ∀ j, ∀ p ∈ Gen j, p.1.2 = w) (size : B.G (B.Γ (t, T)) (B.odd (0, b ·) (x <| P ·) (t, T)) ≤ s * B.G (B.Γ (t, u)) ⊥) (p : 0 < ε) :
    InMean (fun g => ∑ j, (B.even h.algebra).image (B.odd (0, b ·) (x <| P ·)) ((Gen j).map (γ g)) ((Rel j).map (γ g)) ((Gen j).map (γ g)) (t, w + T))
      (s * ∑ j, B.excess (Gen j) (Rel j) (t, w + u) + ε) := by
  classical
  obtain ⟨c, pc, e⟩ := h.image pt
  have all : ∀ p ∈ insert (0, 1) (⋃ j, Gen j ∪ Rel j), 0 ≤ p.1.1 ∧ p.2 ∈ 𝒮 p.1 := forall_mem_insert.2 ⟨⟨le_rfl, h.algebra.one_mem⟩, by
    rintro p ⟨_, ⟨j, rfl⟩, m⟩; exact ⟨h.nonneg (sub j p m).1 (sub j p m).2, (sub j p m).1⟩⟩
  obtain ⟨Φ, i⟩ := e ({0, T, u, w + T, w + u} ∪ range b) _ (toFinite _).countable ((finite_iUnion fin).insert _).countable all
  have l (j) := union_subset_iff.1 ((subset_iUnion (fun j => Gen j ∪ Rel j) j).trans (subset_insert (0, 1) _))
  simp only [finite_union] at fin
  rw [h.len_Γ i (.inl rfl) (by simp) (by simp)] at pos size
  rw [← pos_iff_ne_zero, ENNReal.ofReal_pos] at pos
  have pL := pos_of_mul_pos_right pos (by positivity)
  rw [h.size mem i (.inl rfl) (by simp) (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul s.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity),
    mul_left_comm, mul_le_mul_iff_right₀ (pos_of_mul_pos_left pos pL.le)] at size
  have count : ∑ j, B.excess (Gen j) (Rel j) (t, w + u) = .ofReal c * tensorLen Y.G Y.Γ ⊥ (singles₁ (push Φ <| Gen ·)) (singles₁ (push Φ <| Rel ·)) (w + u) := by
    rw [tensorLen, show spanOf (⊥ : ℝ → Submodule Y.Λ Y.Amb) _ _ = ⊥ by simp [spanOf], sup_bot_eq, spanOf_singles₁, spanOf_singles₁, Gauge.pi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => i.excess_eq (by simp) h (by simp) (all · · |>.2) (fin j).1 (fin j).2 (l j).1 (l j).2
  have finite : ∑ j, B.excess (Gen j) (Rel j) (t, w + u) ≠ ∞ := ENNReal.sum_ne_top.2 fun j _ => B.len_ne_top (B.isSub_Γ.ideal_le fun p m => (sub j p (.inl m)).1)
  rw [count] at finite ⊢
  obtain ⟨X, eq⟩ := WithTop.ne_top_iff_exists.1 (ENNReal.lt_top_of_mul_ne_top_right finite (by simpa)).ne
  change (X : ℝ≥0∞) = _ at eq
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (NNReal.coe_pos.2 p) (c * (s + 1))
  refine ((mean_upper (Gen := singles₁ (push Φ <| Gen ·)) (Rel := singles₁ (push Φ <| Rel ·)) (w := w) (r := (X + δ) / Y.len (Y.Γ u)) k.sym k.strong hom (cokernel _ mem)
    (finite_iUnion fun j => ((fin j).2.image _).image _) (singles₁_mem (Q := fun _ => True) (fun j => forall_mem_image.2 fun _ m => ⟨trivial, i.mem ((l j).2 m)⟩) · · |>.2)
    (finite_iUnion fun j => ((fin j).1.image _).image _) (fun p m => ?_) pu le ?_ pδ).mul (.ofReal c)).mono (fun g => ?_) ?_
  · obtain ⟨rfl, m⟩ := singles₁_mem (Q := (· = w)) (fun j => forall_mem_image.2 fun p m => ⟨deg j p m, i.mem ((l j).1 m)⟩) p m; exact ⟨rfl, m⟩
  · rw [← eq, div_mul_cancel₀ _ pL.ne', ENNReal.coe_lt_ofReal]; linarith
  · rw [tensorLen, map_singles₁, map_singles₁, spanOf_singles₁, spanOf_singles₁, spanOf_singles₁]
    refine le_trans ?_ (mul_le_mul_right (Gauge.anti_right _ (sup_le (Submodule.pi_mono fun _ _ => le_sup_left) (Submodule.pi_mono fun _ _ => le_sup_right))) _)
    rw [Gauge.pi, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (i.image_eq (by simp) (by simp) mem h k (by simp) (all · · |>.2) g (fin j).1 (fin j).2 (fin j).1 (l j).1 (l j).2 (l j).1).le
  · rw [← eq, ← ENNReal.ofReal_mul pc.le]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [ENNReal.toReal_add (by finiteness) (by simp)]
    grw [size, mul_left_comm _ (s : ℝ), div_mul_cancel₀ _ pL.ne']
    simp [pc.le]; linarith

include pT

theorem upper [Fintype J] {Gen Rel : J → Gens R₂} {s : ℝ≥0} {ε} (gen : ∀ j, Gen j ⊆ all 𝒮) (rel : ∀ j, Rel j ⊆ all 𝒮) (deg : ∀ j, ∀ p ∈ Gen j, p.1.2 ≤ w)
    (size : B.G (B.Γ (t, T)) (B.odd (0, b ·) (x <| P ·) (t, T)) ≤ s * B.G (B.Γ (t, u)) ⊥) (p : 0 < ε) :
    InMean (fun g => ∑ j, (B.even h.algebra).image (B.odd (0, b ·) (x <| P ·)) ((Gen j).map (γ g)) ((Rel j).map (γ g)) ((Gen j).map (γ g)) (t, w + T))
      (s * ∑ j, B.excess (Gen j) (Rel j) (t, w + u) + ε) := by
  let N := B.even h.algebra
  obtain ⟨δ, pδ, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := s * Fintype.card J + 1 + Fintype.card J) (by finiteness) p.ne'
  let Top (j) : Gens R₂ := {p ∈ (Gen j).mul (all 𝒮) | p.1.2 = w}
  have top (j) : Top j ⊆ all 𝒮 := (sep_subset ..).trans (Gens.mul_subset h.mul_mem (gen j) le_rfl)
  have onto (j) : B.excess (Gen j) (Top j) (t, w + T) = 0 := by
    simp only [Space₂.excess, Space₂.ideal.eq_1 _ _ (Gen j), Gauge.iSup_eq_zero]
    intro p m
    rw [Prod.sub_def, add_sub_right_comm]
    refine nonpos_iff_eq_zero.1 ((B.G.anti_right ?_).trans ((B.G.map_le ..).trans (h.generate₂ _ (sub_nonneg.2 (deg j p m)) pT).le))
    simp only [Submodule.map_le_iff_le_comap, iSup_le_iff]
    intro s ξ i
    simpa [mul_smul] using B.smul_mem_ideal (𝔞 := Top j) (X := B.Γ) (ξ := ξ) (D := (t, w + T)) (p := (p.1 + (0, w - p.1.2), p.2 * x s))
      ⟨⟨p, m, (_, _), h.snd_mem s.2, rfl⟩, by simp⟩ (by simpa [Prod.sub_def])
  choose A lA fA nA eA using fun j => B.exists_finite (top j) (t, w + T) (ENNReal.coe_pos.2 pδ)
  choose E lE fE nE eE using fun j => B.exists_finite (rel j) (t, w + u) (ENNReal.coe_pos.2 pδ)
  refine ((h.upper_finite mem k hom pt pu le pos (fun j => (fA j).union (fE j)) (fun j p m => m.elim (fun m => ⟨top j (lA j m), nA j p m⟩)
    fun m => ⟨rel j (lE j m), nE j p m⟩) (fun j p m => (lA j m).2) size pδ).add_const (∑ _ : J, δ)).mono (fun g => ?_) ?_
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (N.G.triangle _ (N.ideal N.Γ ((A j).map (γ g)) (t, w + T)) _).trans ((add_comm ..).trans_le (add_le_add ?_ ?_))
    · exact N.G.anti_right (sup_le_sup (N.ideal_mono (Gens.map_mono (lE j))) ((N.ideal_mono ((Gens.map_mono ((lA j).trans (sep_subset ..))).trans Gens.map_mul.le)).trans
        ((Space₂.isSub_relations h.algebra fun l => h.snd_mem (mem l)).ideal_mul_le (k.respects g).mem)))
    · exact ((k.respects g).even_excess _ (gen j) ((lA j).trans (top j)) _).trans_le ((B.G.triangle ..).trans ((add_le_add (onto j).le (eA j)).trans (by simp)))
  · have this (j) : B.excess (A j) (E j) (t, w + u) ≤ B.excess (Gen j) (Rel j) (t, w + u) + δ := (B.G.triangle ..).trans <|
      add_le_add (B.G.mono_left ((B.ideal_mono ((lA j).trans (sep_subset ..))).trans (B.isSub_Γ.ideal_mul_le le_rfl))) (eE j)
    grw [Finset.sum_le_sum fun j _ => this j, ← small]
    exact le_of_eq (by simp [Finset.sum_add_distrib]; ring)

end HasImage
end FormsAsCovers.Blur.Image
