import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Defs
import Gln.GaussianModel.SteinbergForms.Frames.FrameInclusion
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.RationalQuotients.FlagPullback

namespace SteinbergForms.Thick
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Including
open SteinbergRankThree.Count (adjoint excess_top_sup_eq_mul₂ exc_eq_exc_top_mul_rk integral_le abs_excess_sub_le_dist_of_le)

variable {Ω : Lin} [Tensor Ω] {A B C Q Q' Y : Ω.Sub Unit} {U V W X : Set Site} {σ E E' : ℝ → Ω.Sub Unit} {f : Ω.Map Unit Unit} {δ K : ℝ} {w : Width}

variable [Complete Ω]

variable {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var} {T : Frame Ω G P} {β : Cell G}

theorem scale (h : v.KeepsShares δ U A C σ) (c : V.Countable) (s : U ⊆ V) (a : On V A) (o : ∀ τ, On V (σ τ)) (q : v.const Q)
    (oQ : On Vᶜ Q) (y : v.const Y) (l : Y ≤ Q) (oY : On Uᶜ Y) :
    |(∫ τ in 0..1, exc Y (σ τ)) - exc Y A * exc ⊤ C| ≤ δ * (exc ⊤ A * exc ⊤ C) * rk Q := by
  obtain ⟨Z, z, oZ, e⟩ := exists_spectator v.rich c q oQ y
  rw [inf_eq_left.2 l] at e
  have k {B} (b : On V B) : exc Y B = exc Z B * rk Q := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sub_mul, e B b]; simpa using (e ⊤ (Class.top _)).symm
  simp only [k a, k (o _), intervalIntegral.integral_mul_const]
  rw [mul_right_comm, ← sub_mul, abs_mul, abs_of_nonneg (rk_nonneg Q)]
  exact mul_le_mul_of_nonneg_right (h Z z (oZ U s oY)) (rk_nonneg Q)

variable (B Q Q' X f δ v T β) in
structure Includes : Prop where
  mem : T ∈ v.frames
  fits : S.Fits T β
  countable : X.Countable
  subset : T.sites ⊆ X
  const : v.const Q ∧ v.const Q' ∧ v.const f.graph
  on_source : On (X \ T.sites) Q
  on_target : On X Q'
  on_map : On X f.graph
  on_kernel : On X B
  rank : T.unit * β.area * rk Q = exc ⊤ B * rk Q'
  pos : 0 < rk Q'
  image : f.image (T.space ⊓ Q) ≤ Q'
  near : dist (T.space ⊓ Q ⊓ T.K v.pt β) (T.space ⊓ Q ⊓ f.preimage B) ≤ 3 * δ * (T.unit * β.area * rk Q)

theorem exists_includes [IsRich Ω] (h : v.Has δ w β (sys ⊤ B)) (p : 0 < δ) (u : U.Countable) (c : V.Countable) (d : Disjoint U V) (o : On V B) :
    ∃ T Q Q' f X, T.width = w ∧ Includes B Q Q' X f δ v T β ∧ V ⊆ X ∧ Disjoint X U ∧ On (U ∪ V)ᶜ Q' := by
  obtain ⟨T, m, e, fit, into, dT⟩ : ∃ T ∈ v.frames, T.width = w ∧ S.Fits T β ∧ Into v.const (5 / 4 * δ) (v.pad T β) (sys ⊤ B) ∧
      Disjoint T.sites (U ∪ V) := by
    obtain ⟨T, m, e, f, i⟩ := h.into (5 / 4 * δ) (by linarith)
    obtain ⟨g, d, -⟩ := Frame.exists_moves (u.union c) fun _ : Unit => T
    exact ⟨_, v.move_mem m (g ()), e, f.move _, by rwa [v.pad_move], d ()⟩
  obtain ⟨Q, Q', f, q, q', -, nz, oQ, oQ', eq, cf, of, im, -, -, near⟩ :=
    into.exists_spectators (δ := 3 * δ) v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) (v.over_pad m fit h.ne_zero) h.over (by linarith) u
      (T.countable.union c) (by sites) ⟨by sites [T.on_space], by sites [T.on_K v.pt β], Class.top _, by sites⟩
  rw [S.exc_K fit] at eq near
  obtain ⟨R₁, s₁, c₁, o₁⟩ := On.exists_countable of
  obtain ⟨R₂, s₂, c₂, o₂⟩ := On.exists_countable oQ
  obtain ⟨R₃, s₃, c₃, o₃⟩ := On.exists_countable oQ'
  exact ⟨T, Q, Q', f, T.sites ∪ V ∪ R₁ ∪ R₂ ∪ R₃, e, ⟨m, fit, by simp [T.countable, *], by sites, ⟨q, q', cf⟩, by sites, by sites, by sites, by sites,
    eq, (rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 nz), im.trans inf_le_right, near⟩, by sites, by sites, by sites⟩

namespace Includes
variable (h : Includes B Q Q' X f δ v T β)
include h

theorem apart (o : On Xᶜ A) : dist (T.space ⊓ Q ⊓ (T.K v.pt β ⊔ A)) (T.space ⊓ Q ⊓ f.preimage (B ⊔ A)) ≤
    3 * δ * (T.unit * β.area * rk Q) * exc ⊤ A := by
  have := exc_nonneg ⊤ A
  grw [SteinbergRankThree.Including.preimage_sup ⟨_, h.on_map, o⟩ ⟨_, h.on_kernel, o⟩, ← inf_top_eq (T.space ⊓ Q),
    dist_kernel_inf_sup (by sites [h.subset, T.on_space, h.on_source]) (On.mono (T.on_K ..) h.subset) (by sites [h.on_map, h.on_kernel]) (Class.top _) o,
    h.near]

theorem image_le (l : Y ≤ T.space ⊓ Q) : f.image Y ≤ Q' := ((adjoint f).monotone_l l).trans h.image

theorem integral_off_le (s : Monotone σ) (o : ∀ τ, On W (σ τ)) (q : On Wᶜ Q') (y : On Xᶜ Y) :
    ∫ τ in 0..1, exc (Y ⊓ T.space ⊓ Q) (f.preimage (σ τ)) ≤ (∫ τ in 0..1, exc Y (σ τ)) * rk Q' := by
  have e (τ) : exc (Y ⊓ Q') (σ τ) = exc Y (σ τ) * rk Q' := excess_inf_eq_mul_rk₂ (S := Xᶜ ∪ W) (by sites) (by sites [o τ]) (by sites [h.on_target])
  simp only [← excess_image_eq_excess_preimage₄, ← intervalIntegral.integral_mul_const, ← e, inf_assoc]
  exact integral_le fun τ => excess_mono₃ (le_inf ((adjoint f).l_le (inf_le_left.trans (le_preimage ⟨_, h.on_map, y⟩))) (h.image_le inf_le_right)) le_rfl

theorem keeps (k : v.KeepsShares δ U (A ⊔ B) C σ) (c : W.Countable) (s : U ⊆ W) (a : On W (A ⊔ B)) (o : ∀ τ, On W (σ τ)) (q : On Wᶜ Q')
    (d : Disjoint X U) (oA : On Xᶜ A) (l : Y ≤ T.space ⊓ Q) (y : v.const Y) (oY : On Uᶜ Y) :
    |(∫ τ in 0..1, exc Y (f.preimage (σ τ))) - exc Y (T.K v.pt β ⊔ A) * exc ⊤ C| ≤ 4 * δ * (exc ⊤ A * exc ⊤ B * exc ⊤ C * rk Q') := by
  have := exc_nonneg ⊤ C
  have a := scale (Y := f.image Y) k c s a o h.const.2.1 q (Class.HasMap.image h.const.2.2 y) (h.image_le l) (by sites [h.on_map])
  have s := (abs_excess_sub_le_dist_of_le l ..).trans (h.apart oA)
  simp only [excess_image_eq_excess_preimage₄, sup_comm A, excess_top_sup_eq_mul₂ h.on_kernel oA] at a
  rw [h.rank] at s; rw [abs_le] at a s ⊢
  exact ⟨by linear_combination a.1 + exc ⊤ C * s.2, by linear_combination a.2 + exc ⊤ C * s.1⟩

end Includes
end SteinbergForms.Thick
