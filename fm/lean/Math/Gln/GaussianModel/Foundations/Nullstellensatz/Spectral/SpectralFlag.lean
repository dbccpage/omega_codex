import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.SemistablePieces
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spectrum
open Set Filter Topology GaussianFoundations.Flag Galois Equiv

section
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]

theorem le_of_slices {F R : ℝ → ℝ} (h : ∀ f > 0, ∃ K, ∀ t t', -2 ≤ t → t ≤ t' → t' ≤ 2 → F t - F t' ≤ (f + K * (t' - t)) * (R t - R t')) :
    F (-2) ≤ F 2 := by
  suffices ∀ f > 0, F (-2) - F 2 ≤ f * (R (-2) - R 2) by
    simpa using ge_of_tendsto ((tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (a := 0) (s := Ioi 0) this)
  intro f f0
  obtain ⟨K, h⟩ := h f f0
  refine ge_of_tendsto (by simpa using (((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).const_mul K).const_add f).mul_const (R (-2) - R 2))
    ((eventually_gt_atTop 0).mono fun n n0 => ?_)
  have := Finset.sum_le_sum fun k (m : k ∈ Finset.range n) => (h (k * (4 / n) - 2) ((k + 1 : ℕ) * (4 / n) - 2) (by simp; positivity) (by gcongr; simp)
    (by grw [show k + 1 ≤ n from Finset.mem_range.1 m]; field_simp; norm_num)).trans_eq
      (congrArg (· * _) (show _ = f + K * (4 / n) by push_cast; ring))
  rwa [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ => F (k * (4 / n) - 2)), Finset.sum_range_sub' (fun k : ℕ => R (k * (4 / n) - 2)),
    show n * (4 / n : ℝ) - 2 = 2 by field, Nat.cast_zero, zero_mul, zero_sub] at this

theorem exists_flag [CompleteSpace α] {G : α → α → ℝ} {G' : β → β → ℝ} {d d'} (c : Cuts G) (c' : Cuts G') (h : IsMean G d) (h' : IsMean G' d')
    (σ : Flag.Map α β) (e : σ.IsEmb) (g : ∀ X Y, G' (σ X) (σ Y) = G X Y) {s : ℝ} (sign : s = 1 ∨ s = -1)
    (T : ∀ t, Transfer G G' σ fun X => t * rk X - s * d X) : ∃ y : Flag α, (∀ X, s * y.meanOn X = d X) ∧ ∀ A, s * (y.map σ).meanOn A = d' A := by
  obtain ⟨y, top, bot, z⟩ := Modular.exists_flag (d := fun X => s * d X) (fun X Y => by linear_combination s * h.modular X Y) fun X Y => by
    rw [← mul_sub, abs_mul]; obtain rfl | rfl := sign <;> simpa using h.abs_le c X Y
  suffices k : (∀ A B, A ≤ B → s * (y.map σ).meanOn B - s * (y.map σ).meanOn A ≤ G' A B) ∧ d ⊤ ≤ s * y.mean by
    have le := h.ge (d' <| σ ·) (fun X Y l => g X Y ▸ h'.le (σ.mono l)) (bot_le (a := ⊤))
    simp [h.bot, h'.bot] at le
    exact ⟨y, h.eq _ (fun X Y l => by simpa only [e.meanOn, g] using k.1 _ _ (σ.mono l)) (by simp) (by simpa using k.2),
      h'.eq _ k.1 (by simp) (by simpa [e.mean] using le.trans k.2)⟩
  refine ⟨fun A B l => ?_, ?_⟩
  · have := le_of_slices (F := fun t => s * ((y.map σ).meanOn (B ⊓ σ (y t)) - (y.map σ).meanOn (A ⊓ σ (y t))) - G' (A ⊓ σ (y t)) (B ⊓ σ (y t)))
      (R := fun t => rk (y t)) fun f f0 => ?_
    · simp [top, bot] at this; linarith [c'.nonneg (le_refl ⊥)]
    obtain ⟨K, K0, r⟩ := regular c c' σ e (f := f / 3) (by positivity) l
    refine ⟨2 * K + 1, fun t t' a k b => ?_⟩
    obtain q | lt := (y.step_le k).eq_or_lt
    · simp [q]
    have k' : 0 < t' - t := sub_pos.2 (y.antitone.reflect_lt lt)
    have pos := mul_pos k' (sub_pos.2 (rk_strictMono lt))
    replace r := r (r := s * t) (η := 2 * ((t' - t) * (rk (y t) - rk (y t')))) (by obtain rfl | rfl := sign <;> linarith) (T t) (fun X Y l => le_abs.2 <| by
      obtain rfl | rfl := sign; exacts [.inl (by linarith [h.le l]), .inr (by linarith [h.le l])])
      ⟨lt.le, by positivity, fun Z m => ⟨by linear_combination z t' Z + (t' - t) * rk_mono m.2 + pos.le, by linarith [z t Z]⟩⟩
    obtain ⟨m₁, m₂⟩ := meanOn_slice (y.map σ) l k
    have w := rectangle (σ.mono lt.le) (le_top (a := B))
    simp only [inf_top_eq, e.rk_eq, inf_comm _ B, Flag.map_apply] at w m₁ m₂ r
    have w' := rk_mono (inf_le_inf_left A (σ.mono lt.le))
    obtain rfl | rfl := sign
    · linear_combination r + m₂ + (t' - t) * (w + w')
    · linear_combination r + m₁ + pos.le
  have := le_of_slices (F := fun t => d (y t) - s * y.meanOn (y t)) (R := fun t => rk (y t)) fun f f0 => ⟨1, fun t t' _ k _ => ?_⟩
  · simpa [top, bot, h.bot] using this
  obtain ⟨m₁, m₂⟩ := meanOn_slice y (bot_le (a := ⊤)) k
  have := mul_nonneg f0.le (sub_nonneg.2 (rk_mono (y.step_le k)))
  simp only [top_inf_eq, bot_inf_eq] at m₁ m₂
  obtain rfl | rfl := sign <;> linarith [z t (y t'), z t' (y t)]

end

def far : Filter (Perm Site) := ⨅ S : {S : Set Site // S.Countable}, 𝓟 {g | Disjoint S.1 (g '' S.1)}

theorem eventually_disjoint {S : Set Site} (c : S.Countable) : ∀ᶠ g : Perm Site in far, Disjoint S (g '' S) := mem_iInf_of_mem ⟨S, c⟩ (mem_principal_self _)

instance : far.NeBot :=
  iInf_neBot_of_directed (fun S T => ⟨⟨_, S.2.union T.2⟩, principal_mono.2 fun _ h => h.mono subset_union_left (image_mono subset_union_left),
    principal_mono.2 fun _ h => h.mono subset_union_right (image_mono subset_union_right)⟩) fun S => principal_neBot_iff.2 (Site.exists_disjoint S.2 S.2)

theorem tendsto_far (k : Perm Site) : Tendsto (k * ·) far far :=
  tendsto_iInf.2 fun S => tendsto_principal.2 <| (eventually_disjoint (S.2.union (S.2.preimage k.injective))).mono fun g h =>
    disjoint_right.2 <| forall_mem_image.2 fun s m n => disjoint_right.1 h ⟨s, .inl m, rfl⟩ (.inr n)

variable {L N : Lin} [Sited L] [Sited N] {a b c X Y Z : L.Sub Unit}

theorem eventually_indep {ι κ : Type} [Finite ι] [Finite κ] (a : L.Sub ι) (X : L.Sub κ) : ∀ᶠ g in far, Indep (perm g a) X :=
  let ⟨_, c, o, x⟩ := Site.exists_large ((eventually_on a).and (eventually_on X))
  (eventually_disjoint c).mono fun g d => On.indep (On.image o g) x d.symm

theorem exists_eventually_eq (f : (a b X Y : L.Sub Unit) → ℝ) (h : ∀ k a b X Y, f (perm k a) (perm k b) (perm k X) (perm k Y) = f a b X Y) (a b X Y) :
    ∃ r, ∀ᶠ g in far, f (perm g a) (perm g b) X Y = r := by
  obtain ⟨S, c, oa, ob, x, y⟩ := Site.exists_large ((eventually_on a).and ((eventually_on b).and ((eventually_on X).and (eventually_on Y))))
  obtain ⟨g', d'⟩ := (eventually_disjoint c).exists
  refine ⟨f (perm g' a) (perm g' b) X Y, (eventually_disjoint c).mono fun g d => ?_⟩
  obtain ⟨k, e, e'⟩ := Site.exists_glue₂ c (c.image g) 1 (g' * g⁻¹) d (by simpa [image_image] using d')
  have q : ∀ s ∈ S, (k * g) s = g' s := fun s m => by simpa using e' _ ⟨s, m, rfl⟩
  rw [← h k, On.fixed x e, On.fixed y e, ← perm_mul, ← perm_mul, On.congr oa q, On.congr ob q]

def Loose (a : L.Sub Unit) : Prop := ∀ ⦃X : L.Sub Unit⦄, Indep a X → rk (a ⊓ X) = rk a * rk X

namespace Loose

protected theorem perm (h : Loose a) (g) : Loose (perm g a) := fun X i => by
  rw [← (perm g⁻¹).rk_eq]; simpa using h (X := perm g⁻¹ X) (by simpa using i.perm g⁻¹)

theorem rk_inf (h : Loose a) (X) : ∀ᶠ g in far, rk (perm g a ⊓ X) = rk a * rk X := (eventually_indep a X).mono fun g i => by simpa using h.perm g i

theorem inf_sup (h : Loose a) (X Y) : ∀ᶠ g in far, perm g a ⊓ (X ⊔ Y) = perm g a ⊓ X ⊔ perm g a ⊓ Y := by
  filter_upwards [h.rk_inf X, h.rk_inf Y, h.rk_inf (X ⊔ Y), h.rk_inf (X ⊓ Y)] with g x y s i
  rw [inf_inf_distrib_left] at i
  exact (eq_of_le_of_rk_le le_inf_sup (by linear_combination s + i - x - y + rk a * rk_sup_add_inf X Y - rk_sup_add_inf (perm g a ⊓ X) (perm g a ⊓ Y))).symm

end Loose

def onPiece (a b X Y : L.Sub Unit) : ℝ :=
  (exists_eventually_eq (fun a b X Y => exc (a ⊓ Y ⊔ b ⊓ Y) X) (fun k a b X Y => by simpa using (perm k).excess_hom_eq (a ⊓ Y ⊔ b ⊓ Y) X) a b X Y).choose

theorem onPiece_eq (a b X Y : L.Sub Unit) : ∀ᶠ g in far, onPiece a b X Y = exc (perm g a ⊓ Y ⊔ perm g b ⊓ Y) X := by
  unfold onPiece; generalize_proofs _ h; exact h.choose_spec.mono fun _ => Eq.symm

@[simp] theorem onPiece_emb (σ : SitedFieldEmbedding L N) : onPiece (σ a) (σ b) (σ X) (σ Y) = onPiece a b X Y := by
  obtain ⟨g, h, k⟩ := ((onPiece_eq a b X Y).and (onPiece_eq (σ a) (σ b) (σ X) (σ Y))).exists
  rw [h, k, ← σ.excess_hom_eq]; simp

@[simp] theorem onPiece_perm (k) : onPiece a b (perm k X) (perm k Y) = onPiece a b X Y := by
  obtain ⟨g, h, e⟩ := ((onPiece_eq a b X Y).and ((tendsto_far k).eventually (onPiece_eq a b (perm k X) (perm k Y)))).exists
  rw [e, h, ← (perm k).excess_hom_eq _ X]; simp [perm_mul]

def meanRk (a b : L.Sub Unit) : L.Sub Unit → ℝ := Classical.epsilon (IsMean (onPiece a b))

variable (ha : Loose a) (hb : Loose b)
include ha hb

theorem onPiece_sup_le (X Y Z) : ∀ᶠ g in far, onPiece a b (X ⊔ Z) (Y ⊔ Z) ≤ exc (perm g a ⊓ Y ⊔ perm g b ⊓ Y ⊔ Z) (X ⊔ Z) := by
  filter_upwards [onPiece_eq a b (X ⊔ Z) (Y ⊔ Z), ha.inf_sup Y Z, hb.inf_sup Y Z] with g e p q
  rw [e, p, q, sup_sup_sup_comm]; gcongr; simp

omit ha hb in
theorem onPiece_inf_le (a b X Y Z : L.Sub Unit) : ∀ᶠ g in far, onPiece a b (X ⊓ Z) (Y ⊓ Z) ≤ exc ((perm g a ⊓ Y ⊔ perm g b ⊓ Y) ⊓ Z) (X ⊓ Z) :=
  (onPiece_eq ..).mono fun g e => e.trans_le (excess_mono₃ (le_inf (by gcongr <;> simp) (by simp [← inf_assoc])) le_rfl)

theorem cuts : Cuts (onPiece a b) where
  nonneg {X Y} _ := let ⟨_, e⟩ := (onPiece_eq a b X Y).exists; e ▸ exc_nonneg ..
  le {X Y} l := let ⟨_, e⟩ := (onPiece_eq a b X Y).exists; e ▸ excess_of_ge₂ l ▸ excess_mono₃ (by simp) le_rfl
  split {X Y} Z _ := by
    obtain ⟨g, e, s, i⟩ := ((onPiece_eq a b X Y).and ((onPiece_sup_le ha hb X Y Z).and (onPiece_inf_le a b X Y Z))).exists
    generalize perm g a ⊓ Y ⊔ perm g b ⊓ Y = J at *
    grw [s, i, e, excess_mono₃ (inf_le_inf_right Z (le_sup_left (a := J) (b := X))) le_rfl, excess_of_ge₂ (by gcongr; simp), exc, exc, ← sup_sup_distrib_right]
    linarith [rk_sup_add_inf (J ⊔ X) Z, rk_sup_add_inf X Z]

theorem isMean : IsMean (onPiece a b) (meanRk a b) := Classical.epsilon_spec (cuts ha hb).exists_mean

theorem meanRk_perm (k X) : meanRk a b (perm k X) = meanRk a b X :=
  (isMean ha hb).eq (meanRk a b <| perm k ·) (fun X Y l => by simpa using (isMean ha hb).le ((perm k).mono l)) (by simpa using (isMean ha hb).bot) (by simp) X

theorem meanRk_inf (hc : Loose c) (X) : ∀ᶠ g in far, meanRk a b (X ⊓ perm g c) = rk c * meanRk a b X := by
  choose f e using fun X => exists_eventually_eq (fun c _ X _ => meanRk a b (X ⊓ c)) (fun k c _ X _ => by simpa using meanRk_perm ha hb k (X ⊓ c)) c c X X
  have m := isMean ha hb
  have key {X Y} (l : X ≤ Y) : f Y - f X ≤ rk c * onPiece a b X Y ∧ meanRk a b Y - meanRk a b X - (f Y - f X) ≤ (1 - rk c) * onPiece a b X Y := by
    obtain ⟨g, x, y, i, j⟩ := ((e X).and ((e Y).and ((eventually_indep c X).and (eventually_indep c Y)))).exists
    replace hc := hc.perm g
    rw [← x, ← y, ← (perm g).rk_eq c]; generalize perm g c = C at hc i j
    obtain ⟨k, q, s, t, u, v⟩ := ((onPiece_eq a b X Y).and ((onPiece_sup_le ha hb X Y C).and ((onPiece_inf_le a b X Y C).and
      ((eventually_indep a C).and (eventually_indep b C))))).exists
    replace j := (u.symm.inf_right j).sup_right (v.symm.inf_right j)
    generalize perm k a ⊓ Y ⊔ perm k b ⊓ Y = J at *
    rw [exc, ← sup_sup_distrib_right, sup_comm _ C, sup_comm _ C] at s; rw [excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, inf_comm J C, inf_comm (J ⊓ X)] at t
    constructor
    · rw [q, excess_eq_rank_sub_rank_inf₂]; linear_combination m.le (inf_le_inf_right C l) + t + hc j - hc (j.inf_right i)
    rw [sup_comm _ C] at s; rw [q, exc, inf_comm _ C, inf_comm _ C]
    linear_combination m.le (sup_le_sup_left l C) + s - m.modular C Y + m.modular C X + rk_sup_add_inf C (J ⊔ X) - rk_sup_add_inf C X - hc (j.sup_right i) + hc i
  have z : f ⊥ = 0 := let ⟨_, e⟩ := (e ⊥).exists; by simpa [m.bot] using e.symm
  have c0 := rk_nonneg c; have c1 := sub_nonneg.2 (rk_le_one c)
  have p := m.ge (fun X => f X + (1 - rk c) * meanRk a b X) (fun X Y l => by linear_combination (key l).1 + (1 - rk c) * m.le l) (bot_le (a := X))
  have q := m.ge (fun X => (1 + rk c) * meanRk a b X - f X) (fun X Y l => by linear_combination (key l).2 + rk c * m.le l) (bot_le (a := X))
  rw [m.bot] at p q; exact (e X).mono fun g e => by linarith

theorem rk_inf_meet (x : X ≤ Z) (y : Z ≤ Y) : ∀ᶠ g in far,
    rk (Z ⊓ ((X ⊔ perm g a ⊓ Y) ⊓ (X ⊔ perm g b ⊓ Y))) - rk X = (rk a + rk b) * (rk Z - rk X) - onPiece a b X Z := by
  filter_upwards [onPiece_eq a b X Z, ha.rk_inf X, ha.rk_inf Z, hb.rk_inf X, hb.rk_inf Z] with g e a₁ a₂ b₁ b₂
  have p c : Z ⊓ (X ⊔ c ⊓ Y) = X ⊔ c ⊓ Z := by rw [inf_comm, sup_inf_assoc_of_le _ x, inf_assoc, inf_eq_right.2 y]
  have q c := rk_sup_add_inf X (c ⊓ Z)
  simp only [inf_left_comm X, inf_eq_left.2 x] at q
  have r := rk_sup_add_inf (X ⊔ perm g a ⊓ Z) (X ⊔ perm g b ⊓ Z)
  rw [← sup_sup_distrib_left, sup_comm X] at r
  rw [inf_inf_distrib_left, p, p, e, exc]; linarith [q (perm g a), q (perm g b)]

omit ha hb in
theorem rk_inf_join (a b Y : L.Sub Unit) (x : X ≤ Z) : ∀ᶠ g in far,
    rk (Z ⊓ (X ⊔ perm g a ⊓ Y ⊔ (X ⊔ perm g b ⊓ Y))) - rk X = onPiece a b X Y - onPiece a b Z Y := by
  filter_upwards [onPiece_eq a b X Y, onPiece_eq a b Z Y] with g e f
  rw [e, f, ← sup_sup_distrib_left, exc, exc, inf_comm, sup_comm X]; generalize perm g a ⊓ Y ⊔ perm g b ⊓ Y = J
  have := rk_sup_add_inf (J ⊔ X) Z; rw [sup_assoc, sup_eq_right.2 x] at this; linarith

theorem transfer (σ : SitedFieldEmbedding L N) (ha' : Loose (σ a)) (hb' : Loose (σ b)) (s t : ℝ) :
    Transfer (onPiece a b) (onPiece (σ a) (σ b)) (σ ·) fun X => t * rk X - s * meanRk a b X := by
  set v := fun X => t * rk X - s * meanRk a b X with hv
  have m : Modular v := fun X Y => by linear_combination t * rk_sup_add_inf X Y - s * (isMean ha hb).modular X Y
  have vc {c} (hc : Loose c) (X) : ∀ᶠ g in far, v (perm g c ⊓ X) = rk c * v X := by
    filter_upwards [hc.rk_inf X, meanRk_inf ha hb hc X] with g p q; rw [inf_comm] at q; linear_combination t * p - s * q
  clear hv; clear_value v
  intro f η ℓ X Y A B f0 st lt q (k₁ : σ X ≤ A) k (k₂ : B ≤ σ Y) bad
  have l := lt.le
  have part {c} (hc : Loose c) : ∀ᶠ g in far, v (X ⊔ perm g c ⊓ Y) ≤ max (v X) (v Y) := by
    filter_upwards [vc hc X, vc hc Y] with g x y
    have := m X (perm g c ⊓ Y); rw [inf_left_comm, inf_eq_left.2 l] at this
    have c0 := rk_nonneg c; have c1 := sub_nonneg.2 (rk_le_one c)
    linear_combination this + y - x + rk c * le_max_right (v X) (v Y) + (1 - rk c) * le_max_left (v X) (v Y)
  have both : ∀ᶠ g in far, ∀ C ∈ [(X ⊔ perm g a ⊓ Y) ⊓ (X ⊔ perm g b ⊓ Y), X ⊔ perm g a ⊓ Y ⊔ (X ⊔ perm g b ⊓ Y)], C ∈ Icc X Y ∧ v C ≤ v X + 2 * η := by
    filter_upwards [part ha, part hb] with g x y
    have i : (X ⊔ perm g a ⊓ Y) ⊓ (X ⊔ perm g b ⊓ Y) ∈ Icc X Y := ⟨by simp, inf_le_of_left_le (by simpa)⟩
    have j : X ⊔ perm g a ⊓ Y ⊔ (X ⊔ perm g b ⊓ Y) ∈ Icc X Y := ⟨le_sup_of_le_left le_sup_left, by simpa⟩
    have p {Z} (z) := max_le_iff.2 (st.2.2 Z z)
    refine List.forall_iff_forall_mem.1 ⟨⟨i, ?_⟩, j, ?_⟩ <;> linarith [p i, p j, p ⟨le_rfl, l⟩, m (X ⊔ perm g a ⊓ Y) (X ⊔ perm g b ⊓ Y)]
  have key (C : Perm Site → L.Sub Unit) (H : L.Sub Unit → ℝ) (D) (p : ℝ) (d : D ∈ Icc (σ X) (σ Y)) (c : ∀ᶠ g in far, C g ∈ Icc X Y ∧ v (C g) ≤ v X + 2 * η)
      (h : ∀ Z ∈ Icc X Y, ∀ᶠ g in far, rk (Z ⊓ C g) - rk X = H Z) (e : H Y = p * (rk Y - rk X))
      (h' : ∀ᶠ g in far, p * (rk D - rk X) + f * (rk Y - rk X) ≤ rk (D ⊓ σ (C g)) - rk X) :
      ∃ Z ∈ Icc X Y, v Z ≤ v X + (2 + 12 / f ^ 2) * η ∧ p * (rk Z - rk X) + f ^ 2 / 4 * (rk Y - rk X) ≤ H Z := by
    refine (exists_correlated (l := far) C (fun Z => rk (D ⊓ σ Z)) (p := p) m st lt f0 (fun A B => ?_) (fun A B l => ⟨sub_nonneg.2 (by gcongr), ?_⟩) ?_).imp
      fun Z ⟨z, a, b⟩ => ⟨z, a, let ⟨_, x, y⟩ := (b.and_eventually (h Z z)).exists; x.trans_eq y⟩
    · rw [← rk_sup_add_inf, ← inf_inf_distrib_left]; simpa using rk_mono le_inf_sup
    · simpa [inf_comm D] using rectangle (σ.mono l) (le_top (a := D))
    filter_upwards [c, h Y ⟨l, le_rfl⟩, h'] with g c h h'
    rw [inf_eq_right.2 c.1.2] at h; rw [inf_eq_right.2 d.1, inf_eq_left.2 d.2, σ.rk_eq]; exact ⟨c.1, h.trans e, c.2, h'⟩
  obtain ⟨g, e₁, e₂⟩ := ((rk_inf_join (σ a) (σ b) B k₁).and (rk_inf_join (σ a) (σ b) (σ Y) k₁)).exists
  have frob := (e₁.ge.trans (by gcongr)).trans e₂.le
  rw [onPiece_emb] at frob
  obtain c | c := le_total (onPiece (σ a) (σ b) (σ X) B + f * (rk Y - rk X)) (ℓ * (rk B - rk X))
  · refine (key _ _ B (rk a + rk b - ℓ) ⟨k₁.trans k, k₂⟩ (both.mono fun g h => h _ (by simp)) (fun Z z => rk_inf_meet ha hb z.1 z.2) (by linarith)
      ((rk_inf_meet ha' hb' (k₁.trans k) k₂).mono fun g h => ?_)).imp fun Z ⟨z, a, b⟩ => ⟨z, a, .inl (by linarith)⟩
    simp only [Hom.map_inf, Hom.map_sup, σ.map_perm, σ.rk_eq] at h ⊢; linarith
  · refine (key _ _ A ℓ ⟨k₁, k.trans k₂⟩ (both.mono fun g h => h _ (by simp)) (fun Z z => rk_inf_join a b Y z.1)
      (by linarith [(cuts ha hb).le (le_refl Y), (cuts ha hb).nonneg (le_refl Y)])
      ((rk_inf_join (σ a) (σ b) (σ Y) k₁).mono fun g h => ?_)).imp fun Z ⟨z, a, b⟩ => ⟨z, a, .inr (by linarith)⟩
    simp only [Hom.map_inf, Hom.map_sup, σ.map_perm, σ.rk_eq, onPiece_emb] at h ⊢; linarith

theorem exists_flags [Complete L] (σ : SitedFieldEmbedding L N) (ha' : Loose (σ a)) (hb' : Loose (σ b)) {s : ℝ} (sign : s = 1 ∨ s = -1) :
    ∃ y : Flag (L.Sub Unit), (∀ X, s * y.meanOn X = meanRk a b X) ∧ ∀ A, s * (y.map (.ofEmb σ.toEmb)).meanOn A = meanRk (σ a) (σ b) A :=
  exists_flag (cuts ha hb) (cuts ha' hb') (isMean ha hb) (isMean ha' hb') _ (Map.isEmb_ofEmb _) (fun _ _ => onPiece_emb σ) sign
    (transfer ha hb σ ha' hb' s)

end GaussianFoundations.Nullstellensatz.Spectrum
