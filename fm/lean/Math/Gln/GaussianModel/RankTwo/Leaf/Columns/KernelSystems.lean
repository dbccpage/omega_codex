import Gln.GaussianModel.RankTwo.Leaf.Columns.Laplacian
import Gln.GaussianModel.RankTwo.Leaf.Columns.PointLengths
import Gln.GaussianModel.RankTwo.Leaf.Tube.RandomTubePoint

noncomputable section
namespace RankTwoForms.Leaf.Column
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Congruence Rows
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A A' : G × Pt → K.Sub Unit}
  {L L' M M' N Λ : K.Mod Unit} {S : Set Site} {P : Ultrafilter Pt} {r r' n n' m : ℝ}

theorem tendsto_len (P) (A : G × Pt → K.Sub Unit) (L L' : K.Mod Unit) (g) (w : L ≲ L' := by within) :
    Tendsto (fun q => len L (L' ⊔ sub (A (g, q)))) (P : Ultrafilter Pt) (𝓝 (tubeLen P A L L' g)) :=
  tendsto_ultrafilterLimitMean _ _ (.of_mem fun _ => len_sup_sub_mem w _)

theorem len_values (L L' : K.Mod Unit) (a) : len (L ⊔ sub a) (L' ⊔ sub a) = len L (L' ⊔ sub a) := len_sup_of_le le_sup_right

theorem exp_of_le (l : L ≤ M) (g) : tubeExp P A L M g = tubeLen P A M L g := by
  simp [tubeExp, tubeLen, len_of_le (l.trans le_sup_left)]

@[simp] theorem exp_self (L : K.Mod Unit) : tubeExp P A L L = fun _ => 0 := by ext; simp [tubeExp]

theorem exp_swap (L M : K.Mod Unit) (g) : tubeExp P A L M g = -tubeExp P A M L g := by simp [tubeExp]

theorem exp_add (L M N : K.Mod Unit) (g) (w : L ≋ M := by within) (w' : M ≋ N := by within) :
    tubeExp P A L M g + tubeExp P A M N g = tubeExp P A L N g := by
  simp only [tubeExp, tubeLen, ← Weight.map_sub, ← Weight.map_add]
  refine Weight.congr _ fun q => ?_
  have := vol_add_vol (N ⊔ sub (A (g, q))) (M ⊔ sub (A (g, q))) (L ⊔ sub (A (g, q)))
  simp only [ValuedField.vol, len_values] at this; linarith

theorem len_perm (σ) (L L' : K.Mod Unit) : tubeLen P (fun z => perm σ (A z)) (move σ L) (move σ L') = tubeLen P A L L' := by
  ext g; exact Weight.congr _ fun q => by rw [← len_move σ L]; simp

theorem len_perm' (σ) (L L' : K.Mod Unit) : tubeLen P (fun z => perm σ (A z)) L L' = tubeLen P A (move σ⁻¹ L) (move σ⁻¹ L') := by
  rw [← len_perm σ⁻¹]; simp [← perm_mul]

theorem exp_perm (σ) (L L' : K.Mod Unit) : tubeExp P (fun z => perm σ (A z)) L L' = tubeExp P A (move σ⁻¹ L) (move σ⁻¹ L') := by
  ext; simp only [tubeExp, len_perm']

theorem len_mono_at (l : L ≤ M) (l' : M' ≤ L') (g) (w : M ≲ M' := by within) : tubeLen P A L L' g ≤ tubeLen P A M M' g :=
  le_of_tendsto_of_tendsto' (tendsto_len P A L L' g) (tendsto_len P A M M' g) fun _ => len_mono l (sup_le_sup_right l' _)

def rankAt (A : G × Pt → K.Sub Unit) (g : G) : ℝ := limUnder generic fun q => exc ⊤ (A (g, q))

theorem tendsto_tube (V : Place 𝓛.toFunctions K) (X : Marked 𝓛) (σ g) : Tendsto (fun q => exc ⊤ (perm σ (V.tube X (g, q)))) generic (𝓝 (X.r g)) := by
  simpa [exc, Place.tube] using (X.tendsto_rk g).const_sub 1

theorem rankAt_tube (V : Place 𝓛.toFunctions K) (X : Marked 𝓛) (σ) : rankAt (fun z => perm σ (V.tube X z)) = X.r :=
  funext fun g => (tendsto_tube V X σ g).limUnder_eq

@[fun_prop] theorem tame_r (X : Marked 𝓛) : Tame X.r := ⟨X.continuous_r.measurable, .of_mem X.r_mem, by simp⟩

namespace Setting

theorem Sized.tendsto {X r n} (h : T.Sized X r n) : Tendsto X.r (mean T.𝒰).ae (𝓝 r) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 ((Weight.eq_zero_iff _ (fun _ => abs_nonneg _) ((tame_r X).sub (.const r)).abs.2).1 h.rank)

theorem Sized.mean_mul {X r n} (h : T.Sized X r n) {f} (b : Bdd f) : (mean T.𝒰 fun g => X.r g * f g) = r * mean T.𝒰 f := by
  have := (mean T.𝒰).eq_of_tendsto ((tendsto_sub_nhds_zero_iff.2 h.tendsto).zero_mul_isBoundedUnder_le (g := f) (isBoundedUnder_of b))
    (((tame_r X).2.sub (.const r)).mul b)
  simpa [sub_mul, sub_eq_zero] using this

theorem Sized.mul {X Y n n'} (h : T.Sized X r n) (h' : T.Sized Y r' n') (d) : T.Sized (X.mul Y d) (r * r') fun g => n g + n' g :=
  ⟨mul_pos h.pos h'.pos, by simpa using
    (mean T.𝒰).eq_of_tendsto ((h.tendsto.mul h'.tendsto).sub_const (r * r')).abs ((tame_r (X.mul Y d)).sub (.const _)).abs.2, h.sharp.mul h'.sharp d⟩

theorem Sized.system' {X n} (h : T.Sized X r n) (t : Tame n) : T.System (T.V.tube X) r (mean T.𝒰 n) := ⟨X, 1, n, h, t, le_rfl, by simp⟩
theorem Sized.system {X} (h : T.Sized X r fun _ => n) : T.System (T.V.tube X) r n := by simpa using h.system' (.const n)

variable (T) in
theorem generic (t) : (T.S.point t : Filter Pt) ≤ Leaf.generic := (T.S.over t).generic

variable (T) in
def orderOf (A : G × Pt → K.Sub Unit) (Y : K.Sub Unit) (m : ℝ) (g : G) : ℝ :=
  m * rankAt A g - ultrafilterLimitMean T.O.𝒱 fun t => tubeLen (T.O.point t) A (lat Y) (ball (m * t)) g / t

theorem orderOf_tube (X σ Y m) : T.orderOf (fun z => perm σ (T.V.tube X z)) (perm σ (T.V.emb Y)) m = T.order X Y m := by
  have e (P s) := len_perm (P := P) (A := T.V.tube X) σ (lat (T.V.emb Y)) (ball s)
  simp only [move_lat, move_ball] at e
  ext g; simp only [orderOf, rankAt_tube, e]
  simp [order, Origin.short, Place.length, tubeLen, Place.tube, Prod.mk_zero_zero]

namespace System
variable (h : T.System A r n)
include h

theorem pos : 0 < r := have ⟨_, _, _, s, _⟩ := h; s.pos

theorem mono (l : n ≤ n') : T.System A r n' := have ⟨X, σ, ν, s, t, k, e⟩ := h; ⟨X, σ, ν, s, t, k.trans l, e⟩

theorem copy (g) : T.System (fun z => perm g (A z)) r n := have ⟨X, σ, ν, s, t, k, e⟩ := h; ⟨X, g * σ, ν, s, t, k, by simp only [e, perm_mul]⟩

theorem exists_on : ∃ S : Set Site, S.Countable ∧ ∀ z, On S (A z) := by
  obtain ⟨X, σ, _, -, -, -, rfl⟩ := h
  exact ⟨_, X.countable.image σ, fun z => On.image (T.V.on_tube X z) σ⟩

theorem sup (h' : T.System A' r' n') (o : ∀ z, On S (A z)) (o' : ∀ z, On Sᶜ (A' z)) : T.System (fun z => A z ⊔ A' z) (r * r') (n + n') := by
  obtain ⟨X, σ, ν, s, t, l, rfl⟩ := h
  obtain ⟨Y, σ', ν', s', t', l', rfl⟩ := h'
  obtain ⟨k, f, d⟩ := Y.exists_fresh X.countable
  change Disjoint _ (Y.copy k f).sites at d
  have e (X σ g) {S} (o : ∀ z, On S (perm σ (T.V.tube X z))) (e : ∀ x ∈ X.sites ∩ σ ⁻¹' S, (g : Equiv.Perm Site) x = σ x) (z) :
      perm g (T.V.tube X z) = perm σ (T.V.tube X z) :=
    On.congr (On.inter (T.V.on_tube X z) (by simpa [← perm_mul, Equiv.image_eq_preimage_symm] using On.image (o z) σ⁻¹)) e
  obtain ⟨g, g₁, g₂⟩ := Site.exists_glue₂ (X.countable.mono (Set.inter_subset_left (t := σ ⁻¹' S)))
    ((Y.copy k f).countable.mono (Set.inter_subset_left (t := ⇑(σ' * k⁻¹) ⁻¹' Sᶜ))) σ (σ' * k⁻¹) (d.mono Set.inter_subset_left Set.inter_subset_left)
    (by rw [Set.image_inter_preimage, Set.image_inter_preimage]; exact disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
  have c (z) : perm σ' (T.V.tube Y z) = perm (σ' * k⁻¹) (T.V.tube (Y.copy k f) z) := by simp [← perm_mul]
  simp only [c] at o' ⊢
  exact ⟨X.mul (Y.copy k f) d, g, _, s.mul (Y := Y.copy k f) ⟨s'.pos, s'.rank, s'.sharp.copy k f⟩ d, t.add t', by simpa using add_le_add l l',
    by simp only [Place.tube_mul, Hom.map_sup, e _ _ _ o g₁, e _ _ _ o' g₂]⟩

theorem tendsto (l : (P : Filter Pt) ≤ Leaf.generic) (g) : Tendsto (fun q => exc ⊤ (A (g, q))) P (𝓝 (rankAt A g)) := by
  obtain ⟨X, σ, _, -, -, -, rfl⟩ := h
  rw [rankAt_tube]; exact (tendsto_tube _ X σ g).mono_left l

theorem rank_nonneg (g) : 0 ≤ rankAt A g := ge_of_tendsto' (h.tendsto (T.generic 0) g) fun _ => exc_nonneg _ _

theorem tame_rank : Tame (rankAt A) := by
  obtain ⟨X, σ, _, -, -, -, rfl⟩ := h
  rw [rankAt_tube]; exact tame_r X

theorem mean_mul (f) (b : Bdd f := by fun_prop) : (mean T.𝒰 fun g => rankAt A g * f g) = r * mean T.𝒰 f := by
  obtain ⟨X, σ, _, s, -, -, rfl⟩ := h
  rw [rankAt_tube]; exact s.mean_mul b

theorem mean_rank : (mean T.𝒰 fun g => |rankAt A g - r|) = 0 := by
  obtain ⟨X, σ, _, s, -, -, rfl⟩ := h
  rw [rankAt_tube]; exact s.rank

theorem mean_abs_mul (f) (b : Bdd f := by fun_prop) : (mean T.𝒰 fun g => |rankAt A g * f g - r * f g|) = 0 := by
  have := h.tame_rank
  obtain ⟨X, σ, _, s, -, -, rfl⟩ := h
  rw [rankAt_tube] at this ⊢
  simpa [sub_mul] using (mean T.𝒰).eq_of_tendsto ((tendsto_sub_nhds_zero_iff.2 s.tendsto).zero_mul_isBoundedUnder_le (g := f) (isBoundedUnder_of b)).abs

theorem len_twist (t) (b : M ≋ ball 0) (p : 0 ≤ m) (g) : tubeLen (T.S.point t) A M (twist m M) g = m * rankAt A g :=
  ultrafilterLimitMean_eq (((h.tendsto (T.generic t) g).const_mul m).congr fun q => by rw [len_twist_values _ _ p b.1, b.span_eq, span_ball])

theorem above_mul (U f) (b : Bdd f := by fun_prop) : (T.above U fun g => rankAt A g * f g) = r * T.above U f := by
  simp only [Weight.restrict_apply, ← h.mean_mul _ (b.indicator _), ← Set.indicator_mul_right]

theorem tame_len (t) (L L' : K.Mod Unit) (w : L ≲ L' := by within) : Tame (tubeLen (T.S.point t) A L L') := by
  obtain ⟨X, σ, _, -, -, -, rfl⟩ := h
  exact ⟨(continuous_tubeLen _ ((Tube.tubeContinuous T.V X (T.generic t)).perm σ) w).measurable, bdd_tubeLen _ _ w, by simp [tubeLen]⟩

theorem tame_exp (t) (L L' : K.Mod Unit) (w : L ≋ L' := by within) : Tame (tubeExp (T.S.point t) A L L') := (h.tame_len t L' L).sub (h.tame_len t L L')

theorem tame_order (Y) (p : 0 ≤ m) : Tame (T.orderOf A (T.V.emb Y) m) := by
  obtain ⟨X, σ, _, -, -, -, rfl⟩ := h
  have : T.V.emb Y = perm σ (T.V.emb (perm σ⁻¹ Y)) := by simp [← perm_mul]
  rw [this, orderOf_tube]
  exact ((Tame.const m).mul (tame_r X)).sub ⟨(Tube.continuous_short_fn (p := p) ..).measurable, Tube.bdd_short_fn (p := p) .., by simp⟩

theorem len_mul (l : (P : Filter Pt) ≤ Leaf.generic) (o : ∀ z, On S (A' z)) (o' : ∀ z, On Sᶜ (A z)) (k : Lies Sᶜ Λ) (b : Λ ≋ ball 0) (L L' : K.Mod Unit) (g)
    (x : Lies S L := by sites) (y : Lies S L' := by sites) (w : L ≲ L' := by within) :
    tubeLen P (fun z => A' z ⊔ A z) (L * Λ) (L' * Λ) g = rankAt A g * tubeLen P A' L L' g :=
  ultrafilterLimitMean_eq (((h.tendsto l g).mul (tendsto_len P A' L L' g)).congr fun q => by
    dsimp only
    rw [mul_comm L, mul_comm L', sup_comm (A' _), len_mul_values k (o' _) x y (o _) b.1 (by within), b.span_eq, span_ball])

theorem exp_mul (t) (o : ∀ z, On S (A' z)) (o' : ∀ z, On Sᶜ (A z)) (k : Lies Sᶜ Λ) (b : Λ ≋ ball 0) (L L' : K.Mod Unit) (g)
    (x : Lies S L := by sites) (y : Lies S L' := by sites) (w : L ≋ L' := by within) :
    tubeExp (T.S.point t) (fun z => A' z ⊔ A z) (L * Λ) (L' * Λ) g = rankAt A g * tubeExp (T.S.point t) A' L L' g := by
  rw [tubeExp, h.len_mul (T.generic t) o o' k b L L' g, h.len_mul (T.generic t) o o' k b L' L g, ← mul_sub, tubeExp]

theorem rank_sup (h' : T.System A' r' n') (o : ∀ z, On S (A z)) (o' : ∀ z, On Sᶜ (A' z)) (g) :
    rankAt (fun z => A z ⊔ A' z) g = rankAt A' g * rankAt A g :=
  tendsto_nhds_unique ((h.sup h' o o').tendsto (T.generic 0) g) (((h'.tendsto (T.generic 0) g).mul (h.tendsto (T.generic 0) g)).congr fun q => by
    simp [exc, (On.indep_compl (o _) (o' _)).rk_sup, mul_comm])

end System
end Setting
end RankTwoForms.Leaf.Column
