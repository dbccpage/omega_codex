import Gln.GaussianModel.RankTwo.MainComponent.Basic.Dimension
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Copies
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {κ : I → ℝ} {N V : Fam K P I}
  {Y Z J : I → K.Mod Unit} {m m' : Level} {c k k' : ℝ} {S : I → Set Site} {E : I → K.Sub Unit}

namespace Fam

theorem lat_mul : (N * V).lat = N.lat ⊓ V.lat := funext fun _ => lat_inf ..

theorem lat_times : (N.times E).lat = N.lat ⊓ fun i => ValuedField.lat (E i) := funext fun _ => lat_inf ..

theorem inf_le_lat (l : Y ≤ N.lat) (V : Fam K P I) : Y ⊓ V.lat ≤ (N * V).lat := lat_mul (N := N) ▸ inf_le_inf_right _ l

theorem IsSupportedOn.inf_lat (v : V.IsSupportedOn Sᶜ) {i} {Y : K.Mod Unit} (y : Lies (S i) Y) (l : Y ≤ N.lat i) : Y ⊓ V.lat i = V.lat i • Y := by
  rw [Fam.lat, lat_smul (Apart.symm ⟨_, y, lies_sub.2 (v.source i)⟩), Lin.Sub.pow_unit, ValuedField.lat, ← inf_assoc, inf_right_comm,
    inf_of_le_left (l.trans (N.lat_le_ball i))]

theorem IsSupportedOn.inf_lat_eq_mul (v : V.IsSupportedOn Sᶜ) (y : ∀ i, Lies (S i) (Y i)) (l : Y ≤ N.lat) : Y ⊓ V.lat = Y * V.lat :=
  funext fun i => (v.inf_lat (y i) (l i)).trans (mul_comm (V.lat i) (Y i))

theorem IsSupportedOn.lat_mul (o : N.IsSupportedOn S) (v : V.IsSupportedOn Sᶜ) (i) : (N * V).lat i = V.lat i • N.lat i := (lat_inf ..).trans (v.inf_lat (o.lies i) le_rfl)

theorem IsSupportedOn.mul_le_lat (o : N.IsSupportedOn S) (v : V.IsSupportedOn Sᶜ) (y : ∀ i, Lies (S i) (Y i)) (z : ∀ i, Lies (S i)ᶜ (Z i)) (l : Y ≤ N.lat) (l' : Z ≤ V.lat) :
    Y * Z ≤ (N * V).lat := fun i => by
  have := y i; have := z i; have := o.lies i; have : Lies (S i)ᶜ _ := v.lies i
  rw [o.lat_mul v, Pi.mul_apply, mul_comm]; exact smul_le_smul_of_apart (l' i) (l i)

end Fam

namespace Surface

theorem even_spectator (p : ∀ i, 0 < rk (E i)) : 𝓢.Even (Fam.constantFactorSystem P E).familySample := by
  constructor <;> simp [Fam.familySample, Fam.constantFactorSystem, Weight.share, p]

theorem mean_rank_spectator (i) : 𝓢.w ((Fam.constantFactorSystem P E).familySample i).rank = rk (E i) := by simp [Fam.familySample, Fam.constantFactorSystem, Weight.share]

namespace Even
variable (e : 𝓢.Even V.familySample) (o : N.IsSupportedOn S) (v : V.IsSupportedOn Sᶜ)
include e o v

theorem rank_mul (i) : 𝓢.w ((N * V).familySample i).rank = 𝓢.w (V.familySample i).rank * 𝓢.w (N.familySample i).rank := by
  rw [o.familySample_mul v, Pi.mul_apply, mul_comm, e.mean_rank_mul]

theorem lenShare_mul {i} {Y : K.Mod Unit} (y : Lies (S i) Y) (l : Y ≤ N.lat i) (w : Weight P) (f) :
    w.lenShare (vanish ((N * V).lat i) ((N * V).kernel i) f) (Y ⊓ V.lat i) = 𝓢.w (V.familySample i).rank * w.lenShare (vanish (N.lat i) (N.kernel i) f) Y := by
  rw [o.lat_mul v, v.inf_lat y l]
  simpa [e.excess_kernel_eq_weight_rank, Weight.lenShare] using
    w.lenShare_smul_vanish (o.kernel i) (v.kernel i) (V.lat i) (N.lat i) Y f (V.lat_le_ball i).within l.within (o.lies i) y (v.lies i)

variable (y : ∀ i, Lies (S i) (Y i)) (l : Y ≤ N.lat)
include y l

theorem shareOn_mul (w f) : 𝓢.shareOn 𝒰 (N * V) (Y ⊓ V.lat) w f = 𝓢.shareOn 𝒰 N Y w f := by
  simp only [shareOn, Pi.inf_apply, e.lenShare_mul o v (y _) (l _), e.rank_mul o v, mul_div_mul_left _ _ (e.rank_pos _).ne']

theorem share_mul (m) : 𝓢.share 𝒰 (N * V) (Y ⊓ V.lat) m = 𝓢.share 𝒰 N Y m := e.shareOn_mul o v y l ..

theorem gaussShare_mul (k) : 𝓢.gaussShare 𝒰 (N * V) (Y ⊓ V.lat) k = 𝓢.gaussShare 𝒰 N Y k := e.shareOn_mul o v y l ..

theorem shareOn_mul_le (n : 𝓢.Even N.familySample) (z : ∀ i, Lies (S i)ᶜ (Z i)) (l' : Z ≤ V.lat) (w) (f f' : P → ℝ) (d : Bdd f := by fun_prop) (d' : Bdd f' := by fun_prop) :
    (𝓢.shareOn 𝒰 (N * V) (Y * Z) w fun x => f x + f' x) ≤ 𝓢.shareOn 𝒰 N Y w f + 𝓢.shareOn 𝒰 V Z w f' := by
  refine le_of_tendsto_of_tendsto' (tendsto_shareOn (o.familySample_mul v ▸ n.mul e) (o.mul_le_lat v y z l l') w _)
    ((n.tendsto_shareOn l w f).add (e.tendsto_shareOn l' w f')) fun i => ?_
  have := n.rank_pos i; have := e.rank_pos i
  have h := w.lenShare_smul_vanish_le (o.kernel i) (v.kernel i) (l' i).within (l i).within f f' (V.lat_le_ball i).within
    ((l i).trans (N.lat_le_ball i)).within (o.lies i) (y i) (v.lies i) (z i)
  have := bdd_len _ _ (V.withinAll i (l' i) f')
  grw [w.mono fun x => mul_le_mul_of_nonneg_left (n.rankModulo_span_kernel_le (l i) x) (len_nonneg (Z i) (vanish (V.lat i) (V.kernel i) f' x))] at h
  simp only [V.span_lat, e.excess_kernel_eq_weight_rank, Weight.mul_const, Lin.Sub.pow_unit, ← Weight.lenShare_def] at h
  rw [e.rank_mul o v, div_le_iff₀ (by positivity), o.lat_mul v, Pi.mul_apply, mul_comm (Y i)]
  exact h.trans_eq (by field_simp; ring)

end Even

theorem Has.mul_lat (h : 𝓢.Has 𝒰 N Y m k) (e : 𝓢.Even V.familySample) (o : N.IsSupportedOn S) (v : V.IsSupportedOn Sᶜ) (y : ∀ i, Lies (S i) (Y i)) : 𝓢.Has 𝒰 (N * V) (Y ⊓ V.lat) m k :=
  ⟨Fam.inf_le_lat h.le V, (e.share_mul o v y h.le m).trans h.points, (e.gaussShare_mul o v y h.le k).trans h.gauss⟩

protected theorem Has.mul (h : 𝓢.Has 𝒰 N Y m k) (h' : 𝓢.Has 𝒰 V Z m' k') (n : 𝓢.Even N.familySample) (e : 𝓢.Even V.familySample) (o : N.IsSupportedOn S) (v : V.IsSupportedOn Sᶜ)
    (y : ∀ i, Lies (S i) (Y i)) (z : ∀ i, Lies (S i)ᶜ (Z i)) : 𝓢.Has 𝒰 (N * V) (Y * Z) (m + m') (k + k') :=
  .of_le_zero (o.familySample_mul v ▸ n.mul e) (o.mul_le_lat v y z h.le h'.le)
    ((e.shareOn_mul_le o v y h.le n z h'.le _ (fun z => m (𝓢.plane z)) fun z => m' (𝓢.plane z)).trans (add_nonpos h.points.le h'.points.le))
    ((e.shareOn_mul_le o v y h.le n z h'.le _ (fun _ => k) fun _ => k').trans (add_nonpos h.gauss.le h'.gauss.le))

protected theorem Scaled.mul (n : 𝓢.Scaled N.familySample κ) (e : 𝓢.Even V.familySample) (o : N.IsSupportedOn S) (v : V.IsSupportedOn Sᶜ) : 𝓢.Scaled (N * V).familySample κ :=
  ⟨o.familySample_mul v ▸ n.toEven.mul e, n.unit_pos⟩

namespace Sized
variable (n : 𝓢.Sized 𝒰 κ N) (l : Y ≤ N.lat)
include n l

theorem price_exists_le_share_add_gaussShare (h : c < 𝓢.dim 𝒰 κ N Y m k) : ∃ Λ > 0, ∀ ⦃S V J x⦄, 𝓢.Even V.familySample → N.IsSupportedOn S → V.IsSupportedOn Sᶜ → (∀ i, Lies (S i) (Y i)) → J ≤ (N * V).lat →
    𝓢.LengthLe 𝒰 κ (N * V) (Y ⊓ V.lat) J x → c ≤ x + Λ * (𝓢.share 𝒰 (N * V) J m + 𝓢.gaussShare 𝒰 (N * V) J k) := by
  obtain ⟨Λ, q, h⟩ := ((eventually_gt_atTop 0).and (n.le_bothHull l h)).exists
  refine ⟨Λ, q, fun S V J x e o v y j w => le_of_forall_pos_le_add fun ε p => ?_⟩
  have s := n.toScaled.mul e o v
  refine ge_of_tendsto (((((s.tendsto_share j m).add (s.tendsto_gaussShare j k)).const_mul Λ).const_add x).add_const ε) ?_
  filter_upwards [h, w ε p] with i h ⟨w, u⟩
  have := n.unit_pos i; have := n.rank_pos i; have := e.rank_pos i
  have : HasLim fun z : P ⊕ P => N.kernel i (z.elim id id) := .comp (N.kernel i) _
  have a := 𝓢.both.mul_lenHull_le_smul (A := fun z => N.kernel i (z.elim id id)) (A' := fun z => V.kernel i (z.elim id id)) (fun _ => o.kernel i _)
    (fun _ => v.kernel i _) (𝓢.w (V.familySample i).rank) (Λ * κ i) (l i) (.refl (V.lat i)) (𝓢.depth m k) (fun _ => 0) (V.lat_le_ball i).within
    (N.lat_le_ball i).within (o.lies i) (y i) (v.lies i) (v.lies i)
  simp only [V.span_lat, e.excess_kernel_eq_weight_rank, sub_self, posPart_zero, zero_mul, twist_zero, fun Z => len_of_le (le_sup_left (a := V.lat i) (b := Z)), Weight.const, mul_zero, add_zero, Lin.Sub.pow_unit,
    ← o.lat_mul v, ← v.inf_lat (y i) (l i)] at a
  have b := 𝓢.both.lenHull_le_inf (Λ * κ i) _ (𝓢.cond (N * V) m k i) _ w (withinAll_cond (Fam.inf_le_lat l V i))
  grw [u, 𝓢.both.lenShare_le_lenShare _ inf_le_right (withinAll_cond (j i)), lenShare_cond] at b
  replace a := a.trans b
  grw [← h] at a
  refine le_of_mul_le_mul_right ?_ (s.pos i)
  rw [e.rank_mul o v] at a ⊢
  convert a using 1 <;> field_simp; ring

theorem dim_le_of_mul (h : ∀ ε > 0, ∃ S V J, 𝓢.Even V.familySample ∧ N.IsSupportedOn S ∧ V.IsSupportedOn Sᶜ ∧ (∀ i, Lies (S i) (Y i)) ∧ J ≤ (N * V).lat ∧ 𝓢.share 𝒰 (N * V) J m ≤ ε ∧
    𝓢.gaussShare 𝒰 (N * V) J k ≤ ε ∧ 𝓢.LengthLe 𝒰 κ (N * V) (Y ⊓ V.lat) J (c + ε)) : 𝓢.dim 𝒰 κ N Y m k ≤ c := by
  refine le_of_forall_lt_imp_le_of_dense fun x u => le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨Λ, q, H⟩ := n.price_exists_le_share_add_gaussShare l u
  obtain ⟨S, V, J, e, o, v, y, j, s, g, w⟩ := h (ε / (1 + 2 * Λ)) (by positivity)
  grw [H e o v y j w, s, g]; apply le_of_eq; field_simp; ring

theorem dim_le_dim_mul (n' : 𝓢.Sized 𝒰 κ (N * V)) (e : 𝓢.Even V.familySample) (o : N.IsSupportedOn S) (v : V.IsSupportedOn Sᶜ) (y : ∀ i, Lies (S i) (Y i)) (m k) :
    𝓢.dim 𝒰 κ N Y m k ≤ 𝓢.dim 𝒰 κ (N * V) (Y ⊓ V.lat) m k :=
  have h := n'.has_largest m k
  n.dim_le_of_mul l fun _ p => ⟨S, V, _, e, o, v, y, h.le, h.points.trans_le p.le, h.gauss.trans_le p.le,
    (n'.lengthLe_dim (Fam.inf_le_lat l V) m k).weaken n'.toScaled (by linarith)⟩

theorem dim_le_of_times (h : ∀ ε > 0, ∃ S E J, (∀ i, 0 < rk (E i)) ∧ N.IsSupportedOn S ∧ (∀ i, On (S i)ᶜ (E i)) ∧ (∀ i, Lies (S i) (Y i)) ∧ J ≤ (N.times E).lat ∧
    𝓢.share 𝒰 (N.times E) J m ≤ ε ∧ 𝓢.gaussShare 𝒰 (N.times E) J k ≤ ε ∧ 𝓢.LengthLe 𝒰 κ (N.times E) (Y ⊓ fun i => lat (E i)) J (c + ε)) :
    𝓢.dim 𝒰 κ N Y m k ≤ c := n.dim_le_of_mul l fun ε p => by
  obtain ⟨S, E, J, r, o, v, h⟩ := h ε p
  rw [Fam.times_eq_mul] at h
  exact ⟨S, _, J, even_spectator r, o, Fam.on_constantFactorSystem v, h⟩

end Sized

section
variable (r : ∀ i, 0 < rk (E i)) (o : N.IsSupportedOn S) (v : ∀ i, On (S i)ᶜ (E i))
include r o v

theorem rank_times (i) : 𝓢.w ((N.times E).familySample i).rank = rk (E i) * 𝓢.w (N.familySample i).rank := by
  rw [Fam.times_eq_mul, (even_spectator r).rank_mul o (Fam.on_constantFactorSystem v), mean_rank_spectator]

protected theorem Even.times (n : 𝓢.Even N.familySample) : 𝓢.Even (N.times E).familySample := by
  rw [Fam.times_eq_mul, o.familySample_mul (Fam.on_constantFactorSystem v)]; exact n.mul (even_spectator r)

variable (y : ∀ i, Lies (S i) (Y i))
include y

theorem share_times (l : Y ≤ N.lat) (m) : 𝓢.share 𝒰 (N.times E) (Y ⊓ fun i => lat (E i)) m = 𝓢.share 𝒰 N Y m :=
  Fam.times_eq_mul (N := N) ▸ (even_spectator r).share_mul o (Fam.on_constantFactorSystem v) y l m

theorem gaussShare_times (l : Y ≤ N.lat) (k) : 𝓢.gaussShare 𝒰 (N.times E) (Y ⊓ fun i => lat (E i)) k = 𝓢.gaussShare 𝒰 N Y k :=
  Fam.times_eq_mul (N := N) ▸ (even_spectator r).gaussShare_mul o (Fam.on_constantFactorSystem v) y l k

protected theorem Has.times (h : 𝓢.Has 𝒰 N Y m k) : 𝓢.Has 𝒰 (N.times E) (Y ⊓ fun i => lat (E i)) m k :=
  Fam.times_eq_mul (N := N) ▸ h.mul_lat (even_spectator r) o (Fam.on_constantFactorSystem v) y

protected theorem LengthLe.times (j : ∀ i, Lies (S i) (J i)) (l : Y ≤ N.lat) (l' : J ≤ N.lat) (h : 𝓢.LengthLe 𝒰 κ N Y J c) :
    𝓢.LengthLe 𝒰 κ (N.times E) (Y ⊓ fun i => lat (E i)) (J ⊓ fun i => lat (E i)) c := fun ε p => (h ε p).mono fun i ⟨w, h⟩ => by
  have e {Y} (y : Lies (S i) Y) (l : Y ≤ N.lat i) : Y ⊓ lat (E i) = lat (E i) • Y := Fam.IsSupportedOn.inf_lat (Fam.on_constantFactorSystem (P := P) (S := Sᶜ) v) y l
  have := y i; have := j i; have := v i; have := r i
  rw [Pi.inf_apply, Pi.inf_apply, e (y i) (l i), e (j i) (l' i), len_smul_right .., freeRk_lat, rank_times r o v]
  exact ⟨Within.smul .rfl w, by grw [h]; linarith⟩

omit y in
protected theorem Sized.times (n : 𝓢.Sized 𝒰 κ N) : 𝓢.Sized 𝒰 κ (N.times E) :=
  ⟨⟨n.toEven.times r o v, n.unit_pos⟩, n.unbounded, fun s _ => ⟨_, _, (n.has_largest s s).times r o v (n.lies_largest o _ _),
    Fam.lat_times (N := N) ▸ (n.lengthLe_dim le_rfl s s).times r o v o.lies (n.lies_largest o _ _) le_rfl (n.largest_le _ _)⟩⟩

theorem Sized.dim_times (n : 𝓢.Sized 𝒰 κ N) (l : Y ≤ N.lat) (m k) : 𝓢.dim 𝒰 κ (N.times E) (Y ⊓ fun i => lat (E i)) m k = 𝓢.dim 𝒰 κ N Y m k := by
  have n' := n.times r o v
  refine (n'.dim_le ((n.has_largest m k).times r o v (n.lies_largest o _ _))
    ((n.lengthLe_dim l m k).times r o v y (n.lies_largest o _ _) l (n.largest_le _ _))).antisymm ?_
  rw [Fam.times_eq_mul] at n' ⊢
  exact n.dim_le_dim_mul l n' (even_spectator r) o (Fam.on_constantFactorSystem v) y m k

end
end Surface
end RankTwoForms.Component
