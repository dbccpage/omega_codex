import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Defs

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand GaussianFoundations.Galois Filter Topology Far GaussianFoundations.Lin.Sub
open GaussianFoundations hiding red
open GaussianFoundations.Laurent (lin)
open QuaternionForms (VField)

variable {k K L : Lin} [Sited k] [Ranked K] [World L] {n : ℕ} {E ι κ : Type} [VField E] [Finite ι] [Finite κ] {θ : Pos}

theorem mapLoss_eq_loss (φ : Spec k K) (f : Mat ι κ) (X : k.Sub ι) : φ.mapLoss f X = φ.loss (X.map (.pair (1 : Mat ι ι) f)) (.prod ⊤ ⊥) := by
  have a {K : Lin} [Ranked K] (X : K.Sub ι) : rk (X.map (.pair (1 : Mat ι ι) f)) = rk X :=
    (rk_map_le ..).antisymm (le_of_eq_of_le (congrArg rk (by ext; simp)) (rk_map_le Mat.fst _))
  have b {K : Lin} [Ranked K] (X : K.Sub ι) : exc (X.map (.pair (1 : Mat ι ι) f)) (.prod ⊤ ⊥) = rk (X.map f) := by
    have := rk_exact .snd (X.map (.pair (1 : Mat ι ι) f))
    rw [show (X.map (.pair (1 : Mat ι ι) f)).map .snd = X.map f by ext; simp] at this
    rw [excess_eq_rank_sub_rank_inf₂, show (.prod ⊤ ⊥ : K.Sub (ι ⊕ κ)) = ker .snd by ext; simp]; linarith
  rw [φ.loss_eq_exc_sub_exc, ← eq_of_le_of_rk_le (φ.map_le X (.pair (1 : Mat ι ι) f)) (by simp [φ.rk_eq, a])]
  simp [b, Spec.mapLoss]

namespace Exact

variable {y : SitedFieldEmbedding k (lin E)} (h : Exact y)
include h

theorem loss (X Y : k.Sub ι) : (red θ).loss (y X) (y Y) = 0 := by simp [Spec.loss_eq_exc_sub_exc, h θ]

theorem mapLoss (f : Mat ι κ) (X : k.Sub ι) : (red θ).mapLoss f (y X) = 0 := by
  simpa [mapLoss_eq_loss] using h.loss (θ := θ) (X.map (.pair (1 : Mat ι ι) f)) (.prod ⊤ ⊥)

end Exact

variable {j : SitedFieldEmbedding (Const L) (lin E)} {T T' : FarModel (lin E) n}

variable (j T) in
def Lossless : Prop := ∀ t : FarTest L n, ∀ᶠ g in fresh t.Frames, ∀ θ, (red θ).loss (t.input T g) (j t.coeff) = 0

variable (T T') in
def Moves : Prop := ∀ θ w l, dist (red θ (T w l)) (red θ (T' w l)) ≤ 2 * θ * (bulk l.1 / w)

theorem Exact.lossless {y : SitedFieldEmbedding k (lin E)} (h : Exact y) (j : SitedFieldEmbedding (Const L) k) (T : FarModel k n) : Lossless (y.comp j) fun w l => y (T w l) :=
  fun t => .of_forall fun g θ => by simpa [Layout.input, spread, Layout.kernels, SitedFieldEmbedding.map_perm] using h.loss (θ := θ) (t.input T g) (j t.coeff)

namespace Moves

variable (m : Moves T T')
include m

theorem dist_input (P : Layout Pos (Cond n)) (θ g) : dist (red θ (P.input T g)) (red θ (P.input T' g)) ≤ θ * (2 * reach P) := by
  simp only [Layout.input, spread, map_directSumSub, dist_directSum₂, dist_red_perm, reach, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => (m θ _ _).trans_eq (by ring)

theorem value_add_le (h : Lossless j T') (t : FarTest L n) : ∀ᶠ g in fresh t.Frames, ∀ θ, t.value j T + (red θ).loss (t.input T g) (j t.coeff) ≤ t.value j T' := by
  filter_upwards [h t, t.eventually_value j T, t.eventually_value j T'] with g z a b θ
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨η, l, small⟩ := ((tendsto_shallow.eventually_le_const θ.2).and (eventually_mul_lt (2 * reach t.toLayout) p)).exists
  have := (red η).loss_le_of_near (t.input T g) (j t.coeff) (t.input T' g) (j t.coeff)
  rw [z, a, b, excess_self₃] at this
  linarith [loss_anti (t.input T g) (j t.coeff) (show η ≤ θ from l), (excess_le_dist₂ ..).trans (m.dist_input t.toLayout η g)]

theorem value_le (h : Lossless j T') (t : FarTest L n) : t.value j T ≤ t.value j T' :=
  let ⟨_, l⟩ := (m.value_add_le h t).exists; (le_add_of_nonneg_right (Spec.loss_nonneg ..)).trans (l 1)

theorem lossless (h : Lossless j T') (s : SameCounts j T j T') : Lossless j T :=
  fun t => (m.value_add_le h t).mono fun _ l θ => le_antisymm (by linarith [l θ, s t]) (Spec.loss_nonneg ..)

end Moves

namespace Lossless

variable (l : Lossless j T) (x : Exact j)
include l x

theorem relLoss (e : FarFormula L n ι) : ∀ᶠ g in fresh e.Frames, ∀ θ, (red θ).relLoss (j e.rel) (e.input T g) = 0 := by
  filter_upwards [l e.domain, l e.kernel] with g a b θ
  refine le_antisymm (((red θ).relLoss_le ..).trans ?_) (Spec.relLoss_nonneg ..)
  rw [x.mapLoss, x.mapLoss, ← Hom.map_map, ← Hom.map_comap]; exact (by rw [a, b]; simp)

variable [Arith L] [HasField n] (h : IsGeneric (matrices L) j T)

theorem exact : Exact h.emb := fun θ ι _ X Y => by
  suffices ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X), (red θ).mapLoss f (h.emb X) ≤ 0 by
    have := this (.fst + .snd) (X.prod Y)
    rw [Lax.map_prod, ← Spec.loss_eq_mapLoss, Spec.loss_eq_exc_sub_exc] at this
    exact (((red θ).excess_spec_le ..).antisymm (sub_nonpos.1 this)).trans (h.emb.excess_hom_eq X Y)
  intro ι κ _ _ f X
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨e, small⟩ := Sht.exists_gap_lt X (half_pos p)
  let R := e.rel.map ((1 : Mat e.Slots e.Slots).prod f)
  obtain ⟨g, d, a, b⟩ := ((e.eventually_gap j T (h.emb X)).and ((l.relLoss x e).and (l.relLoss x ⟨e.toLayout, R⟩))).exists
  have im {K : Lin} (R : K.Sub (e.Slots ⊕ ι)) Z : (R.map ((1 : Mat e.Slots e.Slots).prod f)).relImage Z = (R.relImage Z).map f := by
    ext y; simp only [mem_relImage, Lin.Sub.Rel, Lin.Sub.mem_map]
    refine ⟨fun ⟨z, m, u, r, q⟩ => ⟨u ∘ .inr, ⟨z, m, ?_⟩, by simpa [Function.comp_def] using congrArg (· ∘ Sum.inr) q⟩, fun ⟨u, ⟨z, m, r⟩, q⟩ => ⟨z, m, _, r, by simp [q]⟩⟩
    rwa [← show u ∘ .inl = z by simpa [Function.comp_def] using congrArg (· ∘ Sum.inl) q, Sum.elim_comp_inl_inr]
  have : red θ ((e.eval j T g).map f) = (red θ (e.eval j T g)).map f := by
    have b := dist_eq_zero.1 (b θ)
    simp only [R, Hom.map_map] at b
    rw [dist_eq_zero.1 (((red θ).dist_map_eq_mapLoss ..).trans (x.mapLoss _ e.rel)), im, im] at b
    rwa [Formula.eval, dist_eq_zero.1 (a θ)]
  have r := congrArg rk this
  rw [Spec.rk_eq] at r
  rw [h.gap_emb] at d
  have u := (abs_rk_sub_le ..).trans (dist_map_le f (h.emb X) (e.eval j T g))
  have w := (abs_rk_sub_le ..).trans ((dist_map_le f _ _).trans ((red θ).dist_le (h.emb X) (e.eval j T g)))
  rw [abs_le] at u w; rw [Spec.mapLoss]; linarith

theorem dist_le (l' : Lossless j T') (h' : IsGeneric (matrices L) j T') (m : Moves T T') (X : (Sht (matrices L) n).Sub ι) :
    dist (red θ (h.emb X)) (red θ (h'.emb X)) ≤ 2 * halfModulus₂ θ X := by
  refine (div_le_iff₀' two_pos).1 (le_modulus fun e => ?_)
  obtain ⟨g, ⟨d, d'⟩, a, b⟩ := (((e.eventually_gap j T (h.emb X)).and (e.eventually_gap j T' (h'.emb X))).and ((l.relLoss x e).and (l'.relLoss x e))).exists
  rw [IsGeneric.gap_emb] at d d'
  have : dist (red θ (e.eval j T g)) (red θ (e.eval j T' g)) ≤ _ := (red θ).dist_relImage_le (j e.rel) (e.input T g) (e.input T' g)
  rw [a, b] at this
  rw [dist_comm] at d'
  linarith [dist_triangle4 (red θ (h.emb X)) (red θ (e.eval j T g)) (red θ (e.eval j T' g)) (red θ (h'.emb X)), m.dist_input e.toLayout θ g,
    (red θ).dist_le (h.emb X) (e.eval j T g), (red θ).dist_le (e.eval j T' g) (h'.emb X)]

end Lossless

end FormsAsCovers.Blur.Contact
