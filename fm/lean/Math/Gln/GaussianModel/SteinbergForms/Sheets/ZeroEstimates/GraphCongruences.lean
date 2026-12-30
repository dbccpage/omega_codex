import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.IdentityTheorem
import Gln.GaussianModel.SteinbergForms.Sheets.Lines.GenericValue

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Sheets.Lines (evalAt)
open Fintype (card)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {θ ε : ℝ}

omit [SteinbergRankThree.Datum] in
theorem excess_add_rank_map_le (f : Mat β γ) (W X T : K.Sub β) :
    exc W (T ⊓ ((X ⊓ T).map f).comap f) + rk ((X ⊓ T).map f) ≤ exc W X + exc X (T ⊓ ker f) := by
  have a := excess_triangle₄ W X (T ⊓ ((X ⊓ T).map f).comap f)
  have b := excess_eq_rank_sub_rank_inf₂ X (T ⊓ ((X ⊓ T).map f).comap f)
  have c := excess_eq_rank_sub_rank_inf₂ X (T ⊓ ker f)
  have l : X ⊓ T ≤ ((X ⊓ T).map f).comap f := Lin.Sub.map_le_iff.1 le_rfl
  rw [← inf_assoc] at b c
  rw [inf_of_le_left l] at b
  linarith [rk_exact f (X ⊓ T)]

omit [SteinbergRankThree.Datum] in
theorem rk_inf_preimage (b : K.Map β γ) (U : K.Sub β) (Y) : rk (U ⊓ b.preimage Y) = rk U - exc (b.image U) Y := by
  have x := Lin.Map.rk_exact b U
  have y := Lin.Map.rk_exact b (U ⊓ b.preimage Y)
  rw [show U ⊓ b.preimage Y ⊓ b.ker = U ⊓ b.ker by ext; simp +contextual, show b.image (U ⊓ b.preimage Y) = b.image U ⊓ Y by ext; simp; grind] at y
  rw [exc]; linarith [rk_sup_add_inf (b.image U) Y]

omit [SteinbergRankThree.Datum] in
theorem rk_both_sup (b : K.Map β Unit) (g : K.Map β α) (Y) :
    rk ((both (1 : K.Map Unit Unit) (0 : K.Map Unit α)).image Y ⊔ (both b g).range) = Nat.card β - rk (g.ker ⊓ b.preimage Y) + rk Y := by
  have x := (both b g).rk_preimage ((both (1 : K.Map Unit Unit) (0 : K.Map Unit α)).image Y)
  have y := Lin.Map.rk_exact (both (1 : K.Map Unit Unit) (0 : K.Map Unit α)) Y
  rw [show Lin.Map.preimage _ _ = g.ker ⊓ b.preimage Y by ext; simp [Sum.elim_eq_iff, and_comm, eq_comm], exc, sup_comm] at x
  rw [show Y ⊓ _ = ⊥ by ext; simp +contextual [-both_apply, both_eq_zero], rk_bot] at y
  linarith

theorem IsImage.markLen_le {H H' b b'} {g g' : K.Map β α} (h : IsImage H b g) (h' : IsImage H' b' g') (n : ∀ u v, ‖H' u v‖ ≤ 1) (p : 0 ≤ θ)
    (c : ∀ u v, (H u v - H' u v).len θ ≤ θ * ε) (Y) :
    markLen H Y θ ≤ θ * (Nat.card β - rk (g'.ker ⊓ b'.preimage Y) + rk Y + card ((Unit ⊕ α) × β) * ε) := by
  have x := (matLen_le_sum (H.toCols₂ - H'.toCols₂) θ).trans (Finset.sum_le_card_nsmul _ _ _ fun _ _ => c ..)
  have l : (toMap H'.toCols₁).act (lat Y) ⊔ (toMap H'.toCols₂).act (ball 0) ≤ ball 0 :=
    sup_le ((act_mono _ inf_le_right).trans (act_toMap_le (by simp [n]))) (act_toMap_le (by simp [n]))
  have y := len_ball_le l p
  have w := (within_ball l θ).sup ((act_toMap_within (H.toCols₂ - H'.toCols₂)).trans (ball_within_ball 0 θ))
  rw [show span _ = (both 1 0).image Y ⊔ (both b' g').range by simp [h'.1, h'.2], rk_both_sup] at y
  rw [nsmul_eq_mul, Finset.card_univ, matLen] at x
  refine ((len_mono_left ?_ _ w).trans (len_sup_le _ _ _ w)).trans (by linarith)
  grw [sup_assoc, ← act_add_le, ← toMap_add, add_sub_cancel, h.1, h'.1]

variable [AdicField σ K] {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦} (F : Fibre P)

structure NearGraph (c θ : ℝ) (j k : ℕ) (ζ z : Cl) : Prop where
  le : j ≤ k
  pos : 0 < θ
  root : IsPrimitiveRoot ζ (ℓ ^ (k - j))
  mem : z ∈ disc k
  near : ‖z - ζ‖ ≤ (ℓ : ℝ) ^ (-(θ / (c * ℓ ^ j)))

theorem NearGraph.mem' {c j k ζ z} (h : NearGraph c θ j k ζ z) : ζ ∈ disc k := Lines.norm_root_sub h.root.1 (k.sub_le j) 4

variable (K) in
def steadyForms : Subring (Form K) where
  carrier := {a | ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ {θ j k ζ z}, NearGraph c θ j k ζ z → (evalAt k z a - evalAt k ζ a).len θ ≤ θ * ε}
  zero_mem' ε p := .of_forall fun _ _ _ _ _ _ n => by simpa using (mul_pos n.pos p).le
  one_mem' ε p := .of_forall fun _ _ _ _ _ _ n => by simpa using (mul_pos n.pos p).le
  neg_mem' h ε p := (h ε p).mono fun _ h _ _ _ _ _ n => by rw [map_neg, map_neg, ← neg_sub', Bop.len, lattice_neg]; exact h n
  add_mem' h k ε p := ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ h _ _ _ _ _ n => by
    grw [map_add, map_add, add_sub_add_comm, len_add_le, h.1 n, h.2 n]; linarith
  mul_mem' {a b} h k ε p := ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ h _ _ k ζ z n => by
    grw [map_mul, map_mul, ← sub_add_sub_cancel _ (evalAt k z a * evalAt k ζ b), ← mul_sub, ← sub_mul, len_add_le,
      len_mul_le_right (Lines.norm_evalAt n.mem _), len_mul_le_left (Lines.norm_evalAt n.mem' _), h.1 n, h.2 n]; linarith

theorem mem_steadyForms {a : Form K} (h : Lines.Steady fun k => (a k).1) : a ∈ steadyForms K := fun ε p => by
  filter_upwards [h ε p, self_mem_nhdsWithin] with c h (q : 0 < c) θ j k ζ z n
  have := NeZero.pos ℓ
  obtain ⟨x, o, r, l⟩ := h j k n.le ζ z n.root.1 (by
    simpa using add_le ((pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (n.mem.out.trans (Nat.cast_inv_le_one _))) norm_one.le)
  grw [n.near, ← Real.rpow_mul (by simp), neg_mul, div_mul_cancel₀ _ (by positivity)] at l
  have := n.pos
  refine (len_congr l).trans_le ?_
  grw [len_le_rank (t := 0) (by simpa) n.pos.le, sub_zero, r]

theorem const_steady {c : Bop K} (h : ‖c‖ ≤ 1) : .const c h ∈ steadyForms K := fun _ p => .of_forall fun _ _ _ _ _ _ n =>
  show (c - c).len _ ≤ _ by simpa using (mul_pos n.pos p).le

def Tracks (Z : P.V.K.Sub Unit) (Y : ℕ → K.Sub Unit) (ε : ℝ) : Prop :=
  ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (H : Matrix α (Unit ⊕ β) (Form K)), dist (markSub (H.map F.value)) Z ≤ ε ∧
    ∀ᶠ c in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ k in atTop, ∀ {θ ζ z}, NearGraph c θ j k ζ z →
      markLen (H.map (evalAt k z)) (Y j) θ / θ ≤ rk (toMap (H.map F.value).toCols₂).range + ε

theorem tracks_generic {Z : α → ℕ → K.Sub Unit} (h : ∀ a, Lines.Realisable (Z a)) (T : K.Sub (α × Unit)) (f : Mat (α × Unit) Unit) (p : 0 < ε) :
    Tracks F ((.pi (fun a => Lines.generic F (Z a)) ⊓ P.diag T).map f) (fun j => (.pi (Z · j) ⊓ T).map f) ε := by
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt p (51 * card α + 2)
  choose s fol using fun a => h a δ pδ
  obtain ⟨β, γ, _, _, A, B, sA, sB, mats⟩ := Lines.Problem.exists_matrices s (p := (· ∈ steadyForms K)) (zero_mem _)
    (fun a x => mem_steadyForms ((fol a).cond x)) fun a x => mem_steadyForms ((fol a).read x)
  obtain ⟨e, m, fix, a⟩ := exists_proj_act (ball 0) T
  obtain ⟨M, hM, n⟩ := exists_toMap (f := 1 - e) ((act_sub_le ..).trans (by simp [a]))
  have kT : (toMap M).ker = T := by ext x; simpa [hM, sub_eq_zero] using ⟨fun h => h ▸ m x, fun h => (fix x h).symm⟩
  let C : Matrix (α × Unit) (α × Unit) (Form K) := .of fun u v => .const _ (n u v)
  have kF : (toMap (C.map F.value)).ker = P.diag T := by
    obtain ⟨_, e : P.diag (toMap M).graph = (toMap (C.map F.value)).graph⟩ := lim_toMap P.V (C.map F.sample)
    rw [← kT, ker_eq_comap, ker_eq_comap, ← e]; simp only [Hom.map_comap]
  let Ω (j : Option (ℕ × Cl)) : Lin := j.elim P.V.K fun _ => K
  let _ : ∀ j, Tensor (Ω j) := fun | none => P.V.tensor | some _ => ‹Tensor K›
  let _ : ∀ j, ValuedField (Ω j) := fun | none => P.V.valued | some _ => ‹ValuedField K›
  let φ : ∀ j, Form K →+* Bop (Ω j) := fun | none => F.value | some x => evalAt x.1 x.2
  have I {α β : Type} [Fintype α] [Fintype β] {A : Matrix α β (Form K)} (h : ∀ u v, A u v ∈ steadyForms K) :
    IsMatrix (fun j => (φ j).comp (steadyForms K).subtype) fun j => toMap (A.map (φ j)) := ⟨.of fun u v => ⟨_, h u v⟩, fun _ => rfl⟩
  obtain ⟨H, img⟩ := exists_isImage ((IsMatrix.ofMat f).comp (I sB)) ((I sA).both ((I (A := C) fun u v => const_steady (n u v)).comp (I sB)))
  let b {Ω : Lin} [Tensor Ω] [ValuedField Ω] (χ : Form K →+* Bop Ω) := (Lin.Map.ofMat f).comp (toMap (B.map χ))
  let g {Ω : Lin} [Tensor Ω] [ValuedField Ω] (χ : Form K →+* Bop Ω) := both (toMap (A.map χ)) ((toMap (C.map χ)).comp (toMap (B.map χ)))
  have iF : IsImage ((H.map Subtype.val).map F.value) (b F.value) (g F.value) := img none
  have iz (k z) : IsImage ((H.map Subtype.val).map (evalAt k z)) (b (evalAt k z)) (g (evalAt k z)) := img (some (k, z))
  have sols {Ω : Lin} [Tensor Ω] [ValuedField Ω] (χ : Form K →+* Bop Ω) (Y) : rk ((g χ).ker ⊓ (b χ).preimage Y) =
      ∑ a, (s a).count χ - exc (.pi fun a => (s a).value χ) ((toMap (C.map χ)).ker ⊓ Y.comap f) := by
    rw [← (mats χ).1, ← (mats χ).2, ← rk_inf_preimage]; congr 1; ext; simp [g, b, -both_apply, both_eq_zero, and_assoc]
  have near : dist (Lin.Sub.pi fun a => (s a).value F.value) (.pi fun a => Lines.generic F (Z a)) ≤ card α * (48 * δ) := by
    simpa [dist_pi] using Finset.sum_le_card_nsmul .univ _ _ fun a _ => (h a).dist_le F (fol a)
  have nδ : 0 ≤ card α * δ := by positivity
  refine ⟨_, _, inferInstance, inferInstance, H.map Subtype.val, ?_, ?_⟩
  · rw [iF.markSub_eq, show (b F.value).image (g F.value).ker = ((.pi fun a => (s a).value F.value) ⊓ P.diag T).map f by
      rw [← kF, ← (mats F.value).2]; ext; simp [g, b, -both_apply, both_eq_zero]]
    grw [dist_map_le, dist_inf_inf, dist_self, near]; linarith
  obtain ⟨η, pη, tiny⟩ := exists_pos_mul_lt pδ (card ((Unit ⊕ γ ⊕ α × Unit) × β))
  filter_upwards [eventually_all.2 fun u => eventually_all.2 fun v => (H u v).2 η pη] with c steady
  have t (Y) := Lines.tendsto_rk_generic F h (fun _ => 1) Y
  replace t : Tendsto (fun j => exc (.pi (Z · j)) (T ⊓ ker f)) atTop (𝓝 (exc (.pi fun a => Lines.generic F (Z a)) (P.diag T ⊓ ker f))) := by
    simpa [excess_eq_rank_sub_rank_inf₂] using (t ⊤).sub (t (T ⊓ ker f))
  filter_upwards [t.eventually_lt_const (lt_add_of_pos_right _ pδ)] with j type
  choose r bounds using fun a => (fol a).bounds
  filter_upwards [eventually_all.2 (bounds · j |>.1)] with k graph θ ζ z n
  grw [div_le_iff₀' n.pos, (iz k z).markLen_le (iz k ζ) (fun _ _ => Lines.norm_evalAt n.mem' _) n.pos.le fun u v => steady u v n]
  refine mul_le_mul_of_nonneg_left ?_ n.pos.le
  have x := Finset.sum_le_sum (s := .univ) fun a _ => (graph a ζ n.root).1
  have y := Finset.sum_le_sum (s := .univ) fun a _ => (graph a ζ n.root).2
  have w := Finset.sum_le_sum (s := .univ) fun a _ => ((bounds a j).2 F).1
  have gen := Lines.rk_ker_le F A j
  have range := rk_both_sup (b F.value) (g F.value) ⊥
  rw [(mats _).1, (mats _).1] at gen
  rw [sols, kF, Lin.Map.image_bot, bot_sup_eq] at range
  rw [sols, iF.2, range, show (toMap (C.map (evalAt k ζ))).ker = T from kT]
  rw [← excess_pi₂] at y
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at x y w
  generalize Lin.Sub.pi (Z · j) = X, (Lin.Sub.pi fun a => Lines.generic F (Z a)) = G, (Lin.Sub.pi fun a => (s a).value F.value) = V,
    (Lin.Sub.pi fun a => (s a).value (evalAt k ζ)) = W at near type y ⊢
  rw [rk_bot, show Lin.Sub.comap f ⊥ = (ker f : P.V.K.Sub _) from rfl]
  linarith only [excess_add_rank_map_le f W X T, excess_triangle₄ G V (P.diag T ⊓ ker f), excess_le_dist₂ G V, dist_comm G V, x, y, w, gen, near, type, tiny, small]

theorem realisable_top : Lines.Realisable (fun _ => (⊤ : K.Sub Unit)) ∧ Lines.generic F (fun _ => ⊤) = ⊤ := by
  let s : Lines.Problem (Form K) := { cond := Empty.elim, read (_ : Unit) := 1 }
  have v {Ω : Lin} [Tensor Ω] [ValuedField Ω] (χ : Form K →+* Bop Ω) : s.value χ = ⊤ :=
    top_unique fun y _ => (s.mem_value χ).2 ⟨y, fun _ => Empty.rec _, by simp [s]⟩
  have c {Ω : Lin} [Tensor Ω] [ValuedField Ω] (χ : Form K →+* Bop Ω) : s.count χ = 1 := by
    unfold Lines.Problem.count; rw [show Lines.kernel _ = (⊤ : Ω.Sub Unit) by ext; simp [s]]; simp [s]
  have h (ε) (p : 0 < ε) : s.Follows ε fun _ => ⊤ := ⟨p, Empty.rec _, fun _ _ q => .of_forall fun _ _ _ _ _ _ _ _ =>
    .of_norm q.le (show ‖(1 - 1 : Bop K)‖ ≤ _ by rw [sub_self, norm_zero]; positivity), 1, fun _ => by simp only [v, c]; simp [p.le]⟩
  have r : Lines.Realisable fun _ => (⊤ : K.Sub Unit) := fun ε p => ⟨s, h ε p⟩
  exact ⟨r, Eq.symm (eq_of_forall_dist_le fun ε p => by linarith [v F.value ▸ r.dist_le F (h (ε / 48) (by positivity))])⟩

theorem tracks_relImage {ι : Type} [Finite ι] {Z : α → ℕ → K.Sub Unit} (h : ∀ a, Lines.Realisable (Z a)) (T : K.Sub (α × Unit ⊕ ι)) (f : Mat ι Unit) (p : 0 < ε) :
    Tracks F (((P.diag T).relImage (.pi fun a => Lines.generic F (Z a))).map f) (fun j => (T.relImage (.pi (Z · j))).map f) ε := by
  have := Fintype.ofFinite ι
  let u : α × Unit ⊕ ι → (α ⊕ ι) × Unit := Sum.elim (fun a => (.inl a.1, a.2)) (.inr ·, ())
  have e {L : Lin} (T : L.Sub (α × Unit ⊕ ι)) (X) :
      (T.relImage (.pi X)).map f = (.pi (Sum.elim X fun _ => ⊤) ⊓ T.comap (.pull u)).map (f.comp (.pull (u <| .inr ·))) := by
    rw [← Lin.Sub.map_map]; congr 1; ext y
    simp only [mem_relImage, Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_pi, Lin.Sub.mem_comap, Lin.Sub.Rel]
    refine ⟨fun ⟨x, a, b⟩ => ⟨fun v => v.1.elim (x ⟨·, v.2⟩) y, ⟨by simpa using a, ?_⟩, by simp [u]⟩, fun ⟨x, ⟨a, b⟩, c⟩ => ⟨(x <| u <| .inl ·), (a <| .inl ·), ?_⟩⟩
    · convert b using 1; ext (_ | _) <;> simp [u]
    · convert b using 1; ext (_ | _) <;> simp [← c]
  convert tracks_generic F (Z := Sum.elim Z fun (_ : ι) _ => ⊤) (Sum.rec h fun _ => (realisable_top F).1) (T.comap (.pull u)) (f.comp (.pull (u <| .inr ·))) p using 1
  · rw [e, Hom.map_comap]; congr 3; ext1 (_ | _) <;> simp [(realisable_top F).2]
  · ext1 j; rw [e]; congr 3; ext1 (_ | _) <;> rfl

end SteinbergForms.Sheets.Zeros
