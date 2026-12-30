import Gln.GaussianModel.RankTwo.Planes.Matrices.AdditiveFunctor

noncomputable section
namespace RankTwoForms.Planes.Acts
open GaussianFoundations Maass Filter Matrix Topology Module
open GaussianFoundations.Motives (Qbar)
open Fintype (card)
variable {τ : Scale} {Q : Width τ} {ι ι' ι'' : τ → Type} {κ κ' κ'' : Type} [Finite κ] [Finite κ'] [Finite κ'']
  [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)] {R : (τ → Qbar) → Prop} [RingClosed R] {L L' : Lin} [Ranked L] [Ranked L']
  (𝒜 : Acts Q R L) [𝒜.Faithful] (A : Space Q ι κ) (B : Space Q ι' κ') (C : Space Q ι'' κ'')
  {a : ∀ i, Matrix (ι' i) (ι i) Qbar} {b : ∀ i, Matrix (ι'' i) (ι' i) Qbar} {c : ∀ i, Matrix (ι'' i) (ι i) Qbar} {s t : ℝ} {m n : τ → ℕ}

theorem ratio_mono (h : Q.Ratio m s) (h' : Q.Ratio n t) (l : ∀ᶠ i in τ.𝒰, m i ≤ n i) : s ≤ t :=
  le_of_tendsto_of_tendsto h h' (l.mono fun _ l => by dsimp only; gcongr)

instance (φ : Emb L L') : (𝒜.map φ.toHom).Faithful where
  ratio_rank A B _ h := by simpa [map_op, ← φ.rk_eq] using Faithful.ratio_rank (𝒜 := 𝒜) A B h

theorem ratio_rank (h : Entries R a) : Q.Ratio (fun i => (a i).rank) (rk (𝒜.op A B a).range) := Faithful.ratio_rank A B h

theorem rk_range (h : Entries R a) (r : Q.Ratio (fun i => (a i).rank) t) : rk (𝒜.op A B a).range = t := tendsto_nhds_unique (𝒜.ratio_rank A B h) r

theorem ratio_ker (h : Entries R a) : Q.Ratio (fun i => finrank Qbar (LinearMap.ker (a i).mulVecLin)) (rk (𝒜.sub A ⊓ (𝒜.op A B a).ker)) := by
  rw [eq_sub_of_add_eq ((𝒜.op A B a).rk_exact (𝒜.sub A)), 𝒜.image_sub A B h]
  refine ((𝒜.ratio_sub A).sub (𝒜.ratio_rank A B h)).congr fun i => ?_
  have := LinearMap.finrank_range_add_finrank_ker (a i).mulVecLin
  rw [finrank_fintype_fun_eq_card] at this
  simp [← this, Matrix.rank, add_div]

theorem range_eq_ker (h : Entries R a) (h' : Entries R b) (e : ∀ᶠ i in τ.𝒰, LinearMap.range (a i).mulVecLin = LinearMap.ker (b i).mulVecLin) :
    (𝒜.op A B a).range = 𝒜.sub B ⊓ (𝒜.op B C b).ker := by
  refine eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x _ => ?_) (ratio_mono (𝒜.ratio_ker B C h') (𝒜.ratio_rank A B h) (e.mono fun i e => by rw [← e]; rfl))
  have z : ∀ᶠ i in τ.𝒰, b i * a i = 0 := e.mono fun i e => ext_iff_mulVec.2 fun x => by simpa using e.le ⟨x, rfl⟩
  simp [𝒜.op_mem A B h, 𝒜.op_op A B C h' h, 𝒜.op_congr A C (h'.mul h B.poly) z]

theorem range_eq_sub (h : Entries R a) (e : ∀ᶠ i in τ.𝒰, Function.Surjective (a i).mulVec) : (𝒜.op A B a).range = 𝒜.sub B := by
  rw [𝒜.range_eq_ker A B B h .zero (e.mono fun i e => by simpa using! LinearMap.range_eq_top.2 (show Function.Surjective (a i).mulVecLin from e))]
  ext; simp

theorem ker_eq_bot (h : Entries R a) (e : ∀ᶠ i in τ.𝒰, Function.Injective (a i).mulVec) : 𝒜.sub A ⊓ (𝒜.op A B a).ker = ⊥ := by
  rw [← 𝒜.range_eq_ker A A B .zero h (e.mono fun i e => by simpa using! (LinearMap.ker_eq_bot.2 (show Function.Injective (a i).mulVecLin from e)).symm)]
  simp

theorem eq_zero_of_op (h : Entries R a) (e : ∀ᶠ i in τ.𝒰, Function.Injective (a i).mulVec) {x} (m : x ∈ 𝒜.sub A) (z : 𝒜.op A B a x = 0) : x = 0 :=
  Lin.Sub.mem_bot.1 ((𝒜.ker_eq_bot A B h e).le (by simp [m, z]))

theorem rk_image (h : Entries R a) (e : ∀ᶠ i in τ.𝒰, Function.Injective (a i).mulVec) {X} (l : X ≤ 𝒜.sub A) : rk ((𝒜.op A B a).image X) = rk X := by
  simpa [le_bot_iff.1 ((inf_le_inf_right _ l).trans_eq (𝒜.ker_eq_bot A B h e))] using (𝒜.op A B a).rk_exact X

theorem ker_le_ker (h : Entries R a) (h' : Entries R c) (e : ∀ᶠ i in τ.𝒰, ∀ x, a i *ᵥ x = 0 → c i *ᵥ x = 0) :
    𝒜.sub A ⊓ (𝒜.op A B a).ker ≤ (𝒜.op A C c).ker := by
  have k := ratio_mono (𝒜.ratio_ker A B h) (𝒜.ratio_ker A (B.sum C) (h.fromRows h'))
    (e.mono fun i e => Submodule.finrank_mono fun x (m : a i *ᵥ x = 0) => by simp [m, e x m])
  rw [𝒜.op_fromRows A B C h h', show ((𝒜.op A B a).pair (𝒜.op A C c)).ker = (𝒜.op A B a).ker ⊓ (𝒜.op A C c).ker by ext; simp [funext_iff], ← inf_assoc] at k
  exact inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left k)

theorem range_le_range (h : Entries R c) (h' : Entries R b) (e : ∀ᶠ i in τ.𝒰, LinearMap.range (c i).mulVecLin ≤ LinearMap.range (b i).mulVecLin) :
    (𝒜.op A C c).range ≤ (𝒜.op B C b).range := by
  have k := ratio_mono (𝒜.ratio_rank (A.sum B) C (h.fromCols h')) (𝒜.ratio_rank B C h') (e.mono fun i e => Submodule.finrank_mono <| by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, fromCols_mulVec]; exact add_mem (e ⟨_, rfl⟩) ⟨_, rfl⟩)
  rw [𝒜.op_fromCols A B C h h'] at k
  refine sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right ((rk_mono (sup_le ?_ ?_)).trans k)).symm <;> refine Lin.Map.image_le_iff.2 fun x _ => ?_ <;>
    rw [Lin.Map.mem_preimage, Lin.Map.mem_image]
  exacts [⟨Sum.elim x 0, trivial, by simp⟩, ⟨Sum.elim 0 x, trivial, by simp⟩]

theorem range_le_of_span (h : Entries R c) (h' : Entries R b) (e : ∀ᶠ i in τ.𝒰, ∀ v, (c i).col v ∈ Submodule.span Qbar (Set.range (b i).col)) :
    (𝒜.op A C c).range ≤ (𝒜.op B C b).range :=
  𝒜.range_le_range A B C h h' (e.mono fun i e => by rwa [range_mulVecLin, range_mulVecLin, Submodule.span_le, Set.range_subset_iff])

end RankTwoForms.Planes.Acts
