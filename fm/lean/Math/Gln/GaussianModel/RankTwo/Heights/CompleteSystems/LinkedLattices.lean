import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.FillingLattices
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.HullBaseInvariance

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Filter Topology Complete.Frame Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {𝒱 : Set (Space K P)} {L : Set ℝ} {T : Set Site} {τ σ : Kind} {θ e δ H M : ℝ}

variable (𝓢) in
def Linked (T : Set Site) (𝒱 : Set (Space K P)) (L : Set ℝ) (l l' e δ : ℝ) (y y' : Frame K P × K.Mod Unit) : Prop :=
  ∃ (Z : Frame K P) (Y k : _), Disjoint T Z.sites ∧ Nonempty (Fills 𝓢 𝒱 L y.1 Z y.2 Y l k e δ) ∧ Nonempty (Fills 𝓢 𝒱 L y'.1 Z y'.2 Y l' k e δ)

theorem eventually_small (C : ℝ) (p : 0 < e) : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ C * δ ≤ e :=
  eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds <| ((continuous_const_mul C).tendsto 0).eventually (ge_mem_nhds (by simpa))

theorem Frame.Carries.padHull_le {X Z : Frame K P} {V F : Space K P} {U Y Y' : K.Mod Unit} {l l' Λ : ℝ} (c : (V • X).Carries 𝓢 (V • Z) F U l l' 1 1 δ)
    (v : V.Valid) (x : X.Valid) (z : Z.Valid) (o : Off V.sites (X, Y)) (o' : Off V.sites (Z, Y')) (i : Y ≤ X.lat) (i' : Y' ≤ Z.lat) (le : U * Y ≤ Y')
    (p : 0 ≤ Λ) : padHull 𝓢 V l Λ (X, Y) ≤ padHull 𝓢 V l' Λ (Z, Y') + Λ * δ := by
  have : Disjoint F.sites (V.sites ∪ X.sites) := c.disjoint
  obtain ⟨d, y⟩ := o; obtain ⟨d', y'⟩ := o'; have := v.lies; have := c.lies; dsimp only at *
  have h := c.hull _ (Space.mul_le_lat v x.1 d le_rfl i v.lies y) (by sites) Λ p
  rw [one_mul, one_mul, mul_left_comm] at h
  exact h.trans (add_le_add (c.valid'.hull_le_of_le 𝓢 l' le_rfl (by gcongr) (.of_le (Space.mul_le_lat v z.1 d' le_rfl i' v.lies y')) p) le_rfl)

theorem Frame.defect_sup_twist {X : Frame K P} {m : Level} {k Y} (hm : m ≤ H) (hk : k ≤ H) : X.defect 𝓢 m k (Y ⊔ twist H X.lat) = X.defect 𝓢 m k Y := by
  unfold defect Space.share
  rw [𝓢.w.lenShare_sup_of_le (B := X.vanish fun z => m (𝓢.plane z)) fun z => twist_le_vanish (t := H) (hm _),
    𝓢.g.lenShare_sup_of_le (Z := twist H X.lat) fun _ => twist_le_vanish hk]

theorem Frame.IsUnit.mul_spec {W X O : Frame K P} {g m k c ε Y} (u : W.IsUnit 𝓢 W.sites H δ g) (w : W.Valid) (x : X.Valid) (t : O.Valid) (d : Disjoint X.sites O.sites)
    (d' : Disjoint W.sites (X.sites ∪ O.sites)) (y : X.Holds 𝓢 m k c ε Y) (o : Lies X.sites Y) :
    letI N := W.toSpace • X.toSpace • O; letI J := ValuedField.lat g * (Y * O.lat); letI G := ValuedField.lat g * (X.toSpace • O).lat
    J ≤ G ∧ G ≤ N.lat ∧ Lies N.sites J ∧ N.defect 𝓢 m k J ≤ ε := by
  have z := t.smul x.1 d; have := u.lies; have := w.lies; have := u.lat_le; have := y.le; have := t.lies
  have : Lies (X.sites ∪ O.sites) (X.toSpace • O).lat := z.lies
  have i : Y * O.lat ≤ (X.toSpace • O).lat := Space.mul_le_lat x.1 t.1 d y.le le_rfl o t.lies
  have l : Lies (X.sites ∪ O.sites) (Y * O.lat) := by sites
  refine ⟨by gcongr, Space.mul_le_lat w.1 z.1 d' u.lat_le le_rfl u.lies z.lies, Lies.mul (Lies.inl u.lies) (Lies.inr l),
    ((z.smul w.1 d').defect_mono 𝓢 (by gcongr) le_rfl le_rfl (.of_le (Space.mul_le_lat w.1 z.1 d' le_rfl i w.lies l))).trans ?_⟩
  rw [defect_left w.1 z d' (Lies.compl l d'), defect_right x t d (by sites)]; exact y.defect

namespace Frames
variable (𝓕 : Frames 𝓢) (v : τ.Valid)
include v

theorem exists_complete_off {p : Frame K P × K.Mod Unit → Prop} (h : ∀ᶠ y in 𝓕.complete τ, p y) (c : T.Countable) : ∃ y, Off T y ∧ p y :=
  have := 𝓕.neBot_frames v.a v.b
  have ⟨_, _, d, _, o, h⟩ := exists_off (𝓕.eventually_exists v h) c
  ⟨_, ⟨d, o⟩, h⟩

variable (p : 0 ≤ θ)
include p

theorem hull_le_of_unit (hm : τ.m ≤ H) (hk : τ.k + θ ≤ H) (q : 0 ≤ M) (pos : 0 < e) : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ Z in 𝓕.frames τ.a τ.b, ∀ (W : Frame K P) g, W.Valid →
    W.IsUnit 𝓢 W.sites H η g → Disjoint W.sites Z.sites → letI N := W.toSpace • Z
    ∀ J ≤ N.lat, ∀ R ≤ N.lat, N.lat ≲ R → N.defect 𝓢 τ.m τ.k J ≤ 2 * η → N.defect 𝓢 H H R ≤ η → N.len J (lat g * Z.lat ⊔ R) ≤ η →
      N.hull 𝓢 (τ.k + θ) M J ≤ θ * 𝓕.dim τ θ + e := by
  obtain ⟨δ, δ0, low⟩ := 𝓕.colength_le v (half_pos pos)
  have k : τ.k ≤ τ.k + θ := le_add_of_nonneg_right p
  filter_upwards [eventually_small 6 δ0, eventually_small (2 + 2 * M) (half_pos pos)] with η ⟨η0, η₁⟩ ⟨_, η₂⟩
  filter_upwards [low, 𝓕.eventually_exists (τ := τ.raise θ) (v.raise p) (𝓕.eventually_holds _ η0)] with Z low ⟨Q, o, z, a, b, deep, short⟩ W g w u d J j R r r' small rel near
  simp only [Kind.raise_m, Kind.raise_k] at z a b deep short
  have n := z.smul w.1 d; have := u.lies; have := w.lies; have := z.lies; have := u.lat_le
  have top : lat g * Z.lat ≤ (W.toSpace • Z).lat := Space.mul_le_lat w.1 z.1 d u.lat_le le_rfl u.lies z.lies
  have le : W.lat * Q ≤ (W.toSpace • Z).lat := Space.mul_le_lat w.1 z.1 d le_rfl a w.lies o
  replace rel := (n.defect_sup_le 𝓢 τ.m (τ.k + θ) (W.lat * Q) R).trans
    (add_le_add ((defect_left w.1 z d (by sites)).trans_le deep) ((n.defect_mono 𝓢 (le_refl R) hm hk).trans rel))
  replace near := (n.len_mono (le_refl J) (sup_le_sup_left (le_sup_right (a := W.lat * Q) (b := R)) (lat g * Z.lat))).trans near
  rw [← u.len_mul w (by sites) (by sites) b, colength_raise] at short
  replace short := (n.len_mono le_rfl (le_sup_of_le_left (by gcongr) : lat g * Q ≤ W.lat * Q ⊔ R) (Within.mul (.refl _) b)).trans short
  replace r' := r'.trans (.of_le (le_sup_right (a := W.lat * Q))); replace r := sup_le le r
  generalize W.lat * Q ⊔ R = R' at *
  obtain ⟨Y, y, y', eq, share⟩ := u.exists_div w z d (sup_le j r) (by within) (v.k.trans (k.trans hk))
  specialize low Y y y' <| by
    have := (n.defect_sup_le 𝓢 τ.m τ.k J R').trans (add_le_add small ((n.defect_mono 𝓢 (le_refl R') le_rfl k).trans rel))
    unfold defect at this ⊢
    linarith [share _ (fun z => τ.m (𝓢.plane z)) (.inl rfl) fun _ => ⟨v.m _, hm _⟩, share _ (fun _ => τ.k) (.inr rfl) fun _ => ⟨v.k, k.trans hk⟩]
  have swap : (W.toSpace • Z).len (lat g * Z.lat) (J ⊔ R') + (W.toSpace • Z).len J R' =
      (W.toSpace • Z).len J (lat g * Z.lat ⊔ R') + (W.toSpace • Z).len (lat g * Z.lat) R' := by
    simp only [Frame.len, ← add_div]; rw [← len_sup_eq _ J R', ← len_sup_eq J _ R', sup_comm]
  linarith [n.hull_le 𝓢 (τ.k + θ) M J R', mul_le_mul_of_nonneg_left ((n.gauss_le 𝓢 _ _ R').trans rel) q]

variable [Counted 𝓢]

theorem exists_fills (pos : 0 < e) : ∃ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ y in 𝓕.complete τ, ∀ {𝒱 L} {Z : Frame K P} {Y F U l D}, Lies y.1.sites y.2 → Y ≤ Z.lat →
    Z.lat ≲ Y → Lies Z.sites Y → U * y.2 ≤ Y → (1 : Space K P) ∈ 𝒱 → (∀ V ∈ 𝒱, (V • y.1).Carries 𝓢 (V • Z) F U (τ.k + θ) l (1 - s) s δ) →
    (∀ V ∈ 𝒱, ∀ Λ ∈ L, padHull 𝓢 V (τ.k + θ) Λ y ≤ padHull 𝓢 V l Λ (Z, Y) + 2 * e) → θ * 𝓕.dim τ θ ≤ D → Z.hull 𝓢 l (max ((D + e) / δ) 1) Y ≤ D + e →
    Nonempty (Fills 𝓢 𝒱 L y.1 Z y.2 Y (τ.k + θ) l (D - θ * 𝓕.dim τ θ + 2 * e) δ) := by
  obtain ⟨Λ, h⟩ := exists_gt (max 0 (𝓕.vol (τ.raise θ))); obtain ⟨Λ0, h⟩ := max_lt_iff.1 h
  obtain ⟨s, ⟨s0, hs⟩, o⟩ := ((eventually_small (θ * 𝓕.dim τ θ) (half_pos (half_pos pos))).and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨s, o, (eventually_small (Λ / s * 7) (half_pos pos)).mono fun δ ⟨δ0, hδ⟩ => ?_⟩
  filter_upwards [((𝓕.tendsto_hull v p Λ0 h.le).const_mul (1 - s)).eventually (le_mem_nhds (by linarith : θ * 𝓕.dim τ θ - e / 2 < _)), 𝓕.eventually_holds τ one_pos]
  rintro ⟨X, Y₀⟩ low ⟨x, i₀, -⟩ 𝒱 L Z Y F U l D o₀ i w y mul one c sharp hD top
  dsimp only at *
  have b := c 1 one; rw [one_smul, one_smul] at b
  have z := b.valid'; have M0 : 0 < max ((D + e) / δ) 1 := by positivity
  have hM := (div_le_iff₀ δ0).1 (le_max_left ((D + e) / δ) 1)
  generalize max ((D + e) / δ) 1 = M at *
  have ⟨r, r', _⟩ := z.isLenMinimiser 𝓢 l M Y
  rw [z.hull_eq_rel 𝓢 l M Y] at top
  refine ⟨F, U, Z.rel 𝓢 l M Y, _, _, i₀, o₀, i, w, y, mul, b, c, fun V m Λ k => by linarith [sharp V m Λ k],
    ⟨r, r', z.lies_rel 𝓢 l M y, le_of_mul_le_mul_left (by linarith [z.len_nonneg Y (Z.rel 𝓢 l M Y)]) M0⟩, fun R ⟨lo, hi⟩ small J j u k => ?_⟩
  have := b.lies; have := b.disjoint
  have le : U * J ≤ Y := le_trans (by gcongr) mul
  have hall := b.hall i₀ j u k ⟨sub_nonneg.2 o.2.le, sub_le_self _ s0.le⟩ s0.le R (Λ / s)
  rw [mul_div_cancel₀ _ s0.ne'] at hall
  linarith [z.len_mono (le_refl Y) lo, mul_nonneg M0.le (z.share_nonneg 𝓢.g (fun _ => l) (Z.rel 𝓢 l M Y)), mul_le_mul_of_nonneg_left small (div_pos Λ0 s0).le]

theorem exists_multiple (w : σ.Valid) (gen : 0 < 𝓕.vol σ) (cT : T.Countable) (pos : 0 < δ) {q : Frame K P × K.Mod Unit → Prop}
    (h : ∀ᶠ z in 𝓕.complete (σ + τ), q z) :
    ∀ᶠ y in 𝓕.complete τ, Off T y → ∃ z F U, q z ∧ Off T z ∧ U * y.2 ≤ z.2 ∧
      ∀ V : Space K P, V.Valid → V.sites ⊆ T → (V • y.1).Carries 𝓢 (V • z.1) F U (τ.k + θ) ((σ + τ).k + θ) 1 1 δ := by
  obtain ⟨ε, e0, h⟩ := 𝓕.eventually_complete.1 h
  obtain ⟨η, ⟨η0, η₁⟩, -, η₂⟩ := ((eventually_small 3 e0).and (eventually_small 2 pos)).exists
  have l0 := add_nonneg v.k p
  have late := eventually_curry_iff.1 <| (𝓕.mul w.a w.b v.a v.b).eventually <| eventually_copies.1 <| h.and (𝓕.eventually_exists (w.add v) (𝓕.eventually_holds _ η0))
  have := 𝓕.neBot_complete w
  obtain ⟨⟨W₀, U₀⟩, late, ⟨w₀, u₀⟩, gen⟩ := (((tendsto_pair.comp (𝓕.tendsto_frames σ)).eventually late).and ((𝓕.eventually_holds σ η0).and (𝓕.generates w l0 gen η0))).exists
  filter_upwards [(tendsto_pair.comp (𝓕.tendsto_frames τ)).eventually late, 𝓕.eventually_holds τ η0] with ⟨X, Y⟩ late ⟨x, y⟩ ⟨dT, o⟩
  dsimp only [Function.comp] at *
  obtain ⟨W, U, f, same, d, u, i, -, -, sh⟩ := w₀.exists_copy U₀ (cT.union x.countable)
  specialize i u₀.le
  have ⟨d₁, d₂⟩ := disjoint_union_right.1 d.symm
  obtain ⟨mem, J, k, z, j⟩ := late (W.toSpace • X) (Prod.ext (same ▸ Space.toSample_mul f.1 x.1 d₂) rfl) (x.smul f.1 d₂)
  have le : U * Y ≤ (W.toSpace • X).lat := Space.mul_le_lat f.1 x.1 d₂ i y.le u o
  have := j.le; have := j.within; have small := u₀.defect; simp only [defect, ← sh] at small gen
  refine ⟨(W.toSpace • X, U * Y ⊔ J), W.toSpace, U, mem _ ⟨sup_le le j.le, by within, (z.defect_sup_le 𝓢 ..).trans ?_,
    (z.len_mono le_rfl le_sup_right j.within).trans (by linarith [j.len])⟩, ⟨d₁.symm.union_right dT, Class.sup _ (Lies.mul (Lies.inl u) (Lies.inr o)) k⟩, le_sup_left, fun V c s => ?_⟩
  · have : (W.toSpace • X).defect 𝓢 (σ + τ).m (σ + τ).k (U * Y) ≤ _ :=
      add_le_add (share_mul_le x f.1 d₂ i y.le u (by sites) 𝓢.w (fun z => σ.m (𝓢.plane z)) fun z => τ.m (𝓢.plane z))
        (share_mul_le x f.1 d₂ i y.le u (by sites) 𝓢.g (fun _ => σ.k) fun _ => τ.k)
    have own := y.defect; rw [defect] at own
    linarith [j.defect]
  rw [smul_comm, Kind.add_k, add_assoc]
  exact (carries_smul (x.smul c (dT.mono_left s)) f.1 ((d₁.mono_right s).union_right d₂) i u l0 ((f.gauss_le 𝓢 _ _ U).trans small) gen).mono (by simp) (by simp) η₂

omit p in
theorem dim_le_add (w : σ.Valid) (gen : 0 < 𝓕.vol σ) (p : 0 < θ) : 𝓕.dim τ θ ≤ 𝓕.dim (σ + τ) θ := by
  refine le_of_mul_le_mul_left (le_of_forall_pos_le_add fun ε e => ?_) p
  obtain ⟨Λ, h⟩ := exists_gt (max 0 (𝓕.vol (τ.raise θ))); obtain ⟨Λ0, h⟩ := max_lt_iff.1 h
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt e (Λ + 2)
  obtain ⟨⟨X, Y⟩, o, mul, ⟨-, y⟩, low⟩ := 𝓕.exists_complete_off v ((𝓕.exists_multiple v p.le w gen countable_empty δ0
    ((𝓕.hull_le_dim (w.add v) p.le Λ0.le δ0).and (𝓕.eventually_holds _ one_pos))).and ((𝓕.eventually_holds _ one_pos).and
    ((𝓕.tendsto_hull v p.le Λ0 h.le).eventually (le_mem_nhds (sub_lt_self _ δ0))))) countable_empty
  obtain ⟨⟨Z, J⟩, F, U, ⟨top, z, j⟩, -, le, c⟩ := mul o
  specialize c 1 .one le_rfl; simp only [one_smul] at *
  have := c.hull Y y.le (Lies.compl o.2 c.disjoint) Λ Λ0.le; rw [one_mul, one_mul] at this
  linarith [z.hull_le_of_le 𝓢 ((σ + τ).k + θ) (le_refl Λ) le (.of_le j.le)]

variable (cT : T.Countable) (pads : ∀ V ∈ 𝒱, V.Valid ∧ V.sites ⊆ T ∧ 𝓕.Pad V.toSample₂) (one : 1 ∈ 𝒱) (fL : L.Finite) (prices : ∀ Λ ∈ L, 0 < Λ) (pos : 0 < e)
include cT pads one fL prices pos

theorem linked_add (w : σ.Valid) (gen : 0 < 𝓕.vol σ) {E : ℝ} (E0 : 0 ≤ E) (hE : θ * 𝓕.dim (σ + τ) θ ≤ θ * 𝓕.dim τ θ + E) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ 𝒵 ∈ 𝓕.complete (σ + τ), ∀ᶠ y in 𝓕.complete τ, Off T y → ∃ z ∈ 𝒵, Off T z ∧ Linked 𝓢 T 𝒱 L (τ.k + θ) ((σ + τ).k + θ) (E + 2 * e) δ y z := by
  obtain ⟨s, m, fills⟩ := 𝓕.exists_fills v p pos; obtain ⟨s', m', fills'⟩ := 𝓕.exists_fills (w.add v) p pos
  filter_upwards [fills, fills', self_mem_nhdsWithin, fL.eventually_all.2 fun Λ _ => eventually_small Λ pos] with δ fills fills' δ0 small 𝒵 late
  have top (D) := 𝓕.hull_le_dim (w.add v) p (Λ := max ((D + E + e) / δ) 1) (by positivity) pos
  filter_upwards [fills, 𝓕.eventually_holds _ one_pos, 𝓕.exists_multiple v p w gen cT δ0
    (((top (θ * 𝓕.dim τ θ)).and (top (θ * 𝓕.dim (σ + τ) θ))).and (fills'.and ((𝓕.eventually_holds _ one_pos).and late)))] with y fills ⟨x, i⟩ mul o
  obtain ⟨z, F, U, ⟨⟨t, t'⟩, fills', ⟨n, j⟩, mem⟩, o', le, c⟩ := mul o
  have a := fills (D := θ * 𝓕.dim τ θ + E) (L := L) o.2 j.le j.within o'.2 le one
    (fun V k => (c V (pads V k).1 (pads V k).2.1).mono (by simp [m.1.le, m.2.le]) (Ioo_subset_Icc_self m) le_rfl)
    (fun V k Λ l => have ⟨a, s, _⟩ := pads V k
      ((c V a s).padHull_le a x n (o.mono s) (o'.mono s) i.le j.le le (prices Λ l).le).trans (by linarith [(small Λ l).2])) (by linarith) (by linarith)
  have b := fills' (D := θ * 𝓕.dim (σ + τ) θ + E) (L := L) (F := 1) (U := Space.lat (1 : Space K P)) (l := (σ + τ).k + θ) o'.2 j.le j.within o'.2 (by simp [Space.lat]) one
    (fun V k => by
      have ⟨a, s, _⟩ := pads V k; have l0 := add_nonneg (w.add v).k p
      have := carries_smul (𝓢 := 𝓢) (k := 0) (η := 0) (n.smul a (o'.mono s).1) .one (by simp) le_rfl Space.Valid.one.lies l0
        (by simp [Space.Valid.one.share_self]) (by rw [zero_add, Space.Valid.one.share_self _ fun _ => l0]; simp)
      rw [zero_add, one_smul] at this
      exact this.mono (by simp [m'.1.le, m'.2.le]) (Ioo_subset_Icc_self m') (by simpa using le_of_lt δ0))
    (fun _ _ _ _ => by simp [pos.le]) (by linarith) (by linarith)
  rw [add_sub_cancel_left] at a b
  exact ⟨z, mem, o', _, _, _, o'.1, a, b⟩

omit cT in
theorem fills_of_unit (f : 𝒱.Finite) (hk : τ.k + θ ≤ H) {E : ℝ} (E0 : 0 ≤ E) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ η in 𝓝[>] 0, ∃ 𝒴 ∈ 𝓕.complete τ, ∀ᶠ q in 𝓕.pairs τ.a τ.b,
    ∀ Y, (q.1, Y) ∈ 𝒴 → Lies q.1.sites Y → ∀ (W N : Frame K P) g, W.Valid → W.IsUnit 𝓢 W.sites H η g → Disjoint W.sites (q.1.sites ∪ q.2.sites) →
      Disjoint T (W.sites ∪ (q.1.sites ∪ q.2.sites)) → N = W.toSpace • q.1.toSpace • q.2 → ∀ J ≤ N.lat, N.lat ≲ J → Lies N.sites J → lat g * (Y * q.2.lat) ≤ J →
      N.hull 𝓢 (τ.k + θ) (max ((θ * 𝓕.dim τ θ + E + e) / δ) 1) J ≤ θ * 𝓕.dim τ θ + e → Nonempty (Fills 𝓢 𝒱 L q.1 N Y J (τ.k + θ) (τ.k + θ) (E + 2 * e) δ) := by
  obtain ⟨s, m, fills⟩ := 𝓕.exists_fills v p pos
  have l0 := add_nonneg v.k p
  have sharp (V) (k : V ∈ 𝒱) (Λ) (l : Λ ∈ L) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ q in 𝓕.pairs τ.a τ.b, Disjoint V.sites (q.1.sites ∪ q.2.sites) →
      ∀ Y, q.1.Holds 𝓢 τ.m τ.k (𝓕.colength τ) η Y → Lies q.1.sites Y → padHull 𝓢 V (τ.k + θ) Λ (q.1, Y) ≤ padHull 𝓢 V (τ.k + θ) Λ (q.1.toSpace • q.2, Y * q.2.lat) + e := by
    obtain ⟨η, η0, h⟩ := 𝓕.sharp v p (prices Λ l) (pads V k).1 (pads V k).2.2 pos
    filter_upwards [Ioo_mem_nhdsGT η0] with ε m
    exact h.mono fun q h d Y y o => by simpa only [padHull, toSpace_smul, mul_smul, mul_assoc] using h d Y (y.mono m.2.le (by linarith [m.2])) o
  filter_upwards [fills, self_mem_nhdsWithin] with δ fills δ0
  filter_upwards [f.eventually_all.2 fun V k => fL.eventually_all.2 (sharp V k), eventually_small 3 δ0, fL.eventually_all.2 fun Λ _ => eventually_small (2 * Λ) pos]
    with η sharp ⟨η0, hη⟩ small
  refine ⟨_, fills.and (𝓕.eventually_holds τ η0), ?_⟩
  filter_upwards [f.eventually_all.2 fun V k => fL.eventually_all.2 (sharp V k), 𝓕.valid_pairs τ.a τ.b, f.eventually_all.2 fun V k =>
    𝓕.keeps_gauss v.a v.b (τ.k + θ) ⟨sub_pos.2 m.2, sub_lt_self _ m.1⟩ η0 (pads V k).1 (pads V k).2.2]
  rintro ⟨X, B⟩ sharp ⟨x, b, d⟩ keeps Y ⟨fills, -, y⟩ o W _ g w u d' dT rfl J j j' oJ le top
  dsimp only at *
  have z := b.smul x.1 d; have ⟨d₁, d₂⟩ := disjoint_union_right.1 dT
  have unit (V) (k : V ∈ 𝒱) : (V • X.toSpace • B).Carries 𝓢 (V • W.toSpace • X.toSpace • B) W.toSpace (lat g) (τ.k + θ) (τ.k + θ) 1 1 (2 * η) := by
    have ⟨a, s, _⟩ := pads V k
    have := carries_smul (𝓢 := 𝓢) (k := 0) (η := η) (z.smul a (d₂.mono_left s)) w.1 ((d₁.mono_left s).symm.union_right d') u.lat_le u.lies l0
      ((w.share_le _ u.lat_le fun _ => le_rfl).trans (by simp [η0.le])) (by simpa using u.le_share w (e := fun _ => τ.k + θ) (.inr rfl) (fun _ => ⟨l0, hk⟩) (l0.trans hk))
    rwa [zero_add, smul_comm W.toSpace V] at this
  rw [← add_sub_cancel_left (θ * 𝓕.dim τ θ) E]
  refine fills (F := W.toSpace * B.toSpace) (U := lat g * B.lat) o j j' oJ (by rwa [mul_assoc, mul_comm B.lat]) one (fun V k => ?_) (fun V k Λ l => ?_) (by linarith) (by linarith)
    <;> have ⟨a, s, _⟩ := pads V k
  · have ⟨d₃, d₄⟩ := disjoint_union_right.1 (d₂.mono_left s)
    have c := (keeps V k d₃).carries (x.smul a d₃) b (d₄.union_left d) (Ioo_subset_Icc_self m)
    rw [toSpace_smul, mul_smul, max_eq_left η0.le] at c
    exact (c.trans (unit V k) (by simp) (by simp)).mono (by simp [m.2.le]) (by simp [m.1.le]) (by linarith)
  linarith [sharp V k Λ l (d₂.mono_left s) Y y o, (small Λ l).2, (unit V k).padHull_le (Y := Y * B.lat) (Y' := J) a z (z.smul w.1 d')
    ⟨d₂.mono_left s, Lies.mul (Lies.inl o) (Lies.inr b.lies)⟩ ⟨dT.mono_left s, oJ⟩ (Space.mul_le_lat x.1 b.1 d y.le le_rfl o b.lies) j le (prices Λ l).le]

theorem linked_same (f : 𝒱.Finite) {E : ℝ} (E0 : 0 ≤ E) : ∀ᶠ δ in 𝓝[>] 0, ∃ 𝒴 ∈ 𝓕.complete τ, ∀ y ∈ 𝒴, ∀ y' ∈ 𝒴, Off T y → Off (T ∪ y.1.sites) y' →
    Linked 𝓢 T 𝒱 L (τ.k + θ) (τ.k + θ) (E + 2 * e) δ y y' := by
  obtain ⟨H, H0, hm, hk⟩ := exists_height τ.m (τ.k + θ)
  filter_upwards [𝓕.fills_of_unit v p pads one fL prices pos f hk E0] with δ fills
  obtain ⟨η, η0, ⟨𝒴, late, fills⟩, top⟩ := (eventually_mem_nhdsWithin.and
    (fills.and (𝓕.hull_le_of_unit v p hm hk (M := max ((θ * 𝓕.dim τ θ + E + e) / δ) 1) (by positivity) pos))).exists
  obtain ⟨ζ, ζ0, h, 𝒳, highIterateCombination_smul, units⟩ := (eventually_mem_nhdsWithin.and
    ((𝓕.eventually_pairs.1 (fills.and (𝓕.eventually_base v.a v.b top))).and (𝓕.units v.a v.b H0 η0))).exists
  have := 𝓕.neBot_frames ζ0 ζ0
  refine ⟨_, ((𝓕.tendsto_frames τ).eventually (h.and highIterateCombination_smul)).and ((𝓕.eventually_holds τ η0).and late), ?_⟩
  clear h fills top late highIterateCombination_smul
  rintro ⟨X, Y⟩ ⟨⟨h, m⟩, ⟨x, y⟩, mem⟩ ⟨X', Y'⟩ ⟨⟨h', m'⟩, ⟨x', y'⟩, mem'⟩ ⟨dT, o⟩ ⟨d, o'⟩
  dsimp only at *
  obtain ⟨B, g, g', b, dB, u, u', link⟩ := units X m X' m' (disjoint_union_left.1 d).2 T cT
  obtain ⟨O, t, dO, h, h', link⟩ := exists_off (h.and (h'.and link)) (cT.union (b.countable.union (x.countable.union x'.countable)))
  have d₁ : Disjoint X.sites O.sites := by sites
  have d₂ : Disjoint X'.sites O.sites := by sites
  have d₃ : Disjoint (B.sites ∪ X.sites) (X'.sites ∪ O.sites) := by sites
  have d₄ : Disjoint (B.sites ∪ X'.sites) (X.sites ∪ O.sites) := by sites
  have d₅ : Disjoint T (B.sites ∪ X.sites ∪ (X'.sites ∪ O.sites)) := by sites
  have d₆ : Disjoint T (B.sites ∪ X'.sites ∪ (X.sites ∪ O.sites)) := by sites
  have w := x.smul b (by sites); have w' := x'.smul b (by sites)
  obtain ⟨R, r, r', rel, -, near⟩ := link (disjoint_union_left.1 dO).2
  rw [mul_smul, ← toSpace_smul] at r r' rel near; rw [← lat_smul x'.1 t d₂, ← lat_smul x.1 t d₁] at near
  have swap : (B • X').toSpace • X.toSpace • O = (B • X).toSpace • X'.toSpace • O := by simp only [toSpace_smul, smul_smul]; rw [mul_right_comm]
  have a := u'.mul_spec w' x t d₁ d₄ y o; rw [swap] at a
  obtain ⟨a₁, a₂, a₃, a₄⟩ := a; obtain ⟨b₁, b₂, b₃, b₄⟩ := u.mul_spec w x' t d₂ d₃ y' o'
  have n := (t.smul x'.1 d₂).smul w.1 d₃
  have top := (h' d₂).2 _ g w u d₃; have fills := (h d₁).1 Y mem o _ _ g' w' u' d₄ d₆ swap.symm; have fills' := (h' d₂).1 Y' mem' o' _ _ g w u d₃ d₅ rfl
  replace d₅ : Disjoint T ((B • X).toSpace • X'.toSpace • O).sites := d₅
  clear h h' link units swap
  generalize (B • X).toSpace • X'.toSpace • O = N at *; generalize lat g' * (Y * O.lat) = A at *; generalize lat g * (Y' * O.lat) = A' at *
  have tw := twist_le N.lat H0.le
  have j := sup_le (sup_le (a₁.trans a₂) (b₁.trans b₂)) tw
  have oJ : Lies N.sites (A ⊔ A' ⊔ twist H N.lat) := by sites [n.lies]
  specialize top _ j _ (sup_le r tw) (by within)
    ((defect_sup_twist hm (by linarith)).trans_le ((n.defect_sup_le 𝓢 _ _ A A').trans (by linarith))) ((defect_sup_twist le_rfl le_rfl).trans_le rel) <| by
      rw [Frame.len, len_sup_of_le (le_sup_of_le_right le_sup_right), len_sup_of_le (le_sup_of_le_left b₁)]
      exact (n.len_mono a₁ (sup_le_sup_left le_sup_left _)).trans near
  exact ⟨N, _, _, d₅, fills _ j (by within) oJ (le_sup_of_le_left le_sup_left) top, fills' _ j (by within) oJ (le_sup_of_le_left le_sup_right) top⟩

end Frames
end RankTwoForms.Heights.Complete
