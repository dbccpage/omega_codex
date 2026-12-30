import Gln.GaussianModel.RankTwo.SignComparison.Twist.Defs
import Gln.GaussianModel.RankTwo.SignComparison.Twist.MainComponentPart
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.FrameIndependence

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Heights Heights.Complete Component ValuedField Filter Topology Finset
variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Fintype ι] {𝓢 : Component.Surface K P} (𝓕 : Frames 𝓢) (τ : Kind) (T : Set Site) (Γ : K.Sub Unit)
  (B : P → K.Sub Unit) (η d : ℝ)

def Often (θ Λ ε : ℝ) : Prop := ∃ᶠ y in 𝓕.complete τ, Off T y ∧
  𝓢.g.lenHull (Λ * y.1.κ) (lat Γ * y.2) (solutions Γ B y.1 (τ.k + θ)) ≤ θ * (𝓕.dim τ θ * rk Γ - d + Λ * η + ε) * (y.1.κ * y.1.rank)

variable {𝓕 τ T Γ B η d} {X : Complete.Frame K P} {Y Z : K.Mod Unit} {J : K.Sub Unit} {τ' : Kind} {θ Λ Λ₀ Λ₁ ε : ℝ}

theorem lenHull_solutions_le (x : X.Valid) (o : On X.sitesᶜ Γ) (j : J ≤ Γ) (y : X.IsFull Y) (z : X.IsFull Z) (k : ℝ) (p : 0 ≤ θ) (l : 0 ≤ Λ) :
    𝓢.g.lenHull Λ (lat Γ * Y) (solutions Γ B X (k + θ)) ≤ rk Γ * len Y Z - len (sub J ⊓ Y) Z + Λ *
      (𝓢.g.lenShare (X.vanish fun _ => k) Y + θ * 𝓢.g.share (fun z => B z ⊔ X.kernel z) J + 𝓢.g.lenShare (X.vanish fun _ => k + θ) Z) := by
  have := y.le; have := z.le; have := z.within; have := y.on_sites; have := z.on_sites; have := x.source_on
  have e : len (sub Γ ⊓ Y) Z = rk Γ * len Y Z := by rw [inf_comm, Complete.len_inf_sub _ _]
  have i : sub J ⊓ Y ≤ sub Γ ⊓ Y := by gcongr
  have top : sub Γ ⊓ Y ≤ lat Γ * X.lat := by rw [ValuedField.lat_mul]; gcongr
  have s (t) {L M} (a : L ≤ sub Γ ⊓ Y) (b : L ≤ M) (c : M ≤ X.lat) : 𝓢.g.lenShare (solutions Γ B X t) L ≤ 𝓢.g.lenShare (X.vanish fun _ => t) M := by
    grw [← 𝓢.g.lenShare_le_lenShare _ b, ← 𝓢.g.lenShare_inf_kernel (a.trans inf_le_left) (X.vanish _)]
    have e : (fun z => sub Γ ⊓ X.vanish (fun _ => t) z) = vanish (lat Γ * X.lat) (Γ ⊓ X.kernel ·) fun _ => t := funext fun z => by
      have := x.kernel_on z
      rw [inf_comm, Space.vanish, vanish, sup_inf_sub _ _ _, ValuedField.lat_mul]; simp [vanish, inf_comm]
    have := a.trans top
    rw [e]; exact 𝓢.g.lenShare_mono (fun z => vanish_mono le_rfl (fun _ => inf_le_right.trans le_sup_right) fun _ => le_rfl) le_rfl
  have a : sub J ⊓ Y ≤ _ := i.trans top
  have b : Z ⊓ (sub Γ ⊓ Y) ≤ _ := inf_le_right.trans top
  rw [ValuedField.lat_mul (I := Y), ← e, len_eq_of_le_left i Z, add_sub_cancel_right]
  grw [𝓢.g.lenHull_le_inf _ _ _ (sub J ⊓ Y ⊔ Z), inf_comm (sub Γ ⊓ Y), sup_inf_assoc_of_le _ i, 𝓢.g.lenShare_sup_le _ _ _, s _ inf_le_right inf_le_left z.le,
    lenShare_le_share 𝓢.g _ (fun _ => k) (inf_le_left (b := Y)) p, s _ i inf_le_right y.le]

theorem Survives.often {𝓖 M x} {c : ι → ℝ} (h : Survives 𝓕 𝓖 τ c M x Λ₀ Λ₁ ε θ) (v : τ.Valid) (le : 𝓖 ≤ 𝓕.pairs τ.a τ.b) (c0 : ∀ i, 0 ≤ c i)
    (r : ∀ i, 0 < x i ∧ ∀ z, (M i).rank z = x i) (o : On T Γ) (p₀ : 0 ≤ Λ₀) (p₁ : 0 ≤ Λ₁) (e : 0 < ε) (θ0 : 0 < θ) (Λ0 : 0 ≤ Λ)
    (f : ∃ᶠ y in 𝓖, Disjoint T y.1.sites ∧ ∃ J ≤ Γ ⊓ y.1.source, 𝓢.g.share (fun z => B z ⊔ y.1.kernel z) J ≤ η * y.1.rank ∧
      d ≤ (1 + ∑ i, c i) * (𝓢.w.hull (τ.a * τ.b * y.1.κ) J y.1.kernel / (y.1.κ * y.1.rank)) - ∑ i, c i * genericHull 𝓢 y J (M i) (x i) Λ₁) :
    Often 𝓕 τ T Γ B η d θ Λ (2 * ε) := by
  obtain ⟨δ₀, q, h⟩ := h
  obtain ⟨δ, ⟨δ0, hδ⟩, -, l⟩ := ((eventually_small (rk Γ + Λ₀ + Λ * (2 + θ) + θ * ((1 + ∑ i, c i) * (τ.a * τ.b) + (∑ i, c i) * Λ₁)) (mul_pos e θ0)).and
    (eventually_small 1 q)).exists
  rw [one_mul] at l
  refine frequently_iff.2 fun {𝒴} late => ?_
  obtain ⟨y, ⟨off, J, j, share, count⟩, h, ⟨a, b, -⟩, ⟨R, rel⟩, Y, lies, mem, ⟨-, holds⟩, Z, lies', z, dim⟩ := (f.and_eventually <| h.and <| le <| (𝓕.valid_pairs ..).and <|
    𝓕.eventually_fst <| (exists_relations 𝓕 v.a v.b δ0).and <| 𝓕.eventually_exists v <| Eventually.and late <|
      (𝓕.eventually_holds τ δ0).and (𝓕.exists_len_le v θ0.le δ0)).exists
  refine ⟨_, mem, ⟨off, lies⟩, ?_⟩
  dsimp only at *
  have := rk_nonneg Γ; have := a.κ_pos; have := a.rank_pos; have := v.a; have := v.b; have := holds.le; have := z.le; have := z.within
  have C0 := sum_nonneg fun i (_ : i ∈ univ) => c0 i
  have i : J ⊔ Γ ⊓ R ≤ Γ ⊓ y.1.source := sup_le j (inf_le_inf_left _ rel.le)
  replace h := h (holds.mono l) lies (rel.mono a l) (On.compl o off.symm) le_sup_right i
  have w : 𝓢.w.share y.1.kernel R ≤ _ := (le_add_of_nonneg_right (𝓢.g.share_nonneg y.1.kernel R)).trans rel.share
  have g : 𝓢.g.share (fun z => B z ⊔ y.1.kernel z) (Γ ⊓ R) ≤ _ := (𝓢.g.share_mono (fun _ => le_sup_right) inf_le_right).trans
    ((le_add_of_nonneg_left (𝓢.w.share_nonneg y.1.kernel R)).trans rel.share)
  have lo : 𝓢.w.hull (τ.a * τ.b * y.1.κ) J y.1.kernel / (y.1.κ * y.1.rank) ≤ exc (J ⊔ Γ ⊓ R) R / (y.1.κ * y.1.rank) + τ.a * τ.b * δ := by
    grw [𝓢.w.hull_le _ _ _ R, w, ← le_sup_left (a := J)]; exact le_of_eq (by field_simp)
  have hi (i) : genericHull 𝓢 y (J ⊔ Γ ⊓ R) (M i) (x i) Λ₁ ≤ genericHull 𝓢 y J (M i) (x i) Λ₁ + Λ₁ * δ := by
    grw [genericHull_sup_le 𝓢 a b (r i) p₁, inf_le_right (a := Γ), (div_le_iff₀ a.rank_pos).2 rel.share]
  replace hi := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hi i) (c0 i)
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hi
  grw [hi, a.hull_le 𝓢 _ Λ₀ _ Z, (a.gauss_le 𝓢 _ _ _).trans z.defect] at h
  grw [lo] at count
  grw [lenHull_solutions_le a (On.compl o off.symm) (i.trans inf_le_left) ⟨a.toValid, holds.le, holds.within, lies⟩ ⟨a.toValid, z.le, z.within, lies'⟩ _ θ0.le
    (by positivity), a.len_eq, a.len_eq, a.lenShare_eq, a.lenShare_eq, (a.gauss_le 𝓢 _ _ _).trans z.defect, (a.gauss_le 𝓢 _ _ _).trans holds.defect,
    𝓢.g.share_sup_le, share, g, dim]
  linear_combination y.1.κ * y.1.rank * (h + θ * count + hδ)

theorem lenHull_le_of_excess {B' : P → K.Sub Unit} (h : (𝓢.g fun z => exc (B' z) (B z)) ≤ 0) (A : P → K.Sub Unit) (i : Y ≤ Z) (w : Z ≲ ball 0) (p : 0 ≤ θ) (l : 0 ≤ Λ) :
    𝓢.g.lenHull Λ Y (vanish Z (fun z => B z ⊔ A z) fun _ => θ) ≤ 𝓢.g.lenHull Λ Y (vanish Z (fun z => B' z ⊔ A z) fun _ => θ) := by
  refine (𝓢.g.lenHull_le_add_kernel Λ Y _ (vanish Z (fun z => B' z ⊔ A z) fun _ => θ)).trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos l ?_))
  refine le_trans ?_ (mul_nonpos_of_nonneg_of_nonpos p h)
  rw [← 𝓢.g.const_mul]
  refine 𝓢.g.mono (fun z => ?_) (bdd_len_of_le (M := Y) (fun _ => inf_le_left) _)
  simp only [vanish_apply]
  grw [len_mono_left (inf_le_inf_right _ i) _]
  rw [inf_comm, sup_inf_assoc_of_le _ (twist_le _ p), sup_comm, len_sup_of_le le_sup_left]
  refine (len_le_of_sub_le p ((twist_le_twist le_rfl inf_le_right).trans le_sup_left) le_sup_right).trans ?_
  grw [span_le_iff.2 inf_le_left, excess_sup_right_le]

theorem solutions_le {B' : P → K.Sub Unit} (o : On T Γ) (off : Off T (X, Y)) (x : X.Valid) (i : Y ≤ X.lat) (h : (𝓢.g fun z => exc (B' z) (B z)) ≤ 0)
    (p : 0 ≤ θ) (l : 0 ≤ Λ) : 𝓢.g.lenHull (Λ * X.κ) (lat Γ * Y) (solutions Γ B X θ) ≤ 𝓢.g.lenHull (Λ * X.κ) (lat Γ * Y) (solutions Γ B' X θ) := by
  have ⟨_, _⟩ := off; have := x.source_on; have := x.κ_pos
  exact lenHull_le_of_excess h _ (mul_le_mul_of_apart le_rfl i) (by rw [ValuedField.lat_mul]; within) p (by positivity)

theorem eventually_off {U : Set Site} (t : T.Countable) (u : U.Countable) (o : On T Γ) (o' : ∀ z, On T (B z))
    (h : ∀ᶠ y in 𝓕.complete τ, Off U y → 𝓢.g.lenHull (Λ * y.1.κ) (lat Γ * y.2) (solutions Γ B y.1 θ) ≤ d * (y.1.κ * y.1.rank)) :
    ∀ᶠ y in 𝓕.complete τ, Off T y → 𝓢.g.lenHull (Λ * y.1.κ) (lat Γ * y.2) (solutions Γ B y.1 θ) ≤ d * (y.1.κ * y.1.rank) := by
  obtain ⟨δ, δ0, h⟩ := 𝓕.eventually_complete.1 h
  filter_upwards [(𝓕.tendsto_frames τ).eventually (eventually_all h), 𝓕.eventually_holds τ δ0] with ⟨X, Y⟩ h ⟨x, z⟩ off
  obtain ⟨g, fix, new⟩ := GaussianFoundations.exists_copy t x.countable u off.1
  have := x.hasLim
  let X' : Complete.Frame K P := ⟨⟨g '' X.sites, perm g X.source, fun z => perm g (X.kernel z), X.rank⟩, X.κ⟩
  have x' : X'.Valid := ⟨⟨x.countable.image g, On.image x.source_on g, fun z => On.image (x.kernel_on z) g, by simpa [X'] using x.rank_eq, x.rank_pos⟩, x.κ_pos⟩
  have e : X'.lat = move g X.lat := by simp [X']
  have s (v m) : X'.share v m (move g Y) = X.share v m Y := by
    rw [Space.share, Space.share, ← v.lenShare_move g _ Y, Space.vanish, e]; simp only [move_vanish, X']
  have := h X' (by simp [Frame.pair, Space.toSample₂, X']) x' (move g Y)
    ⟨e ▸ (move g).mono z.le, e ▸ z.within.move g, by rw [Frame.defect, s, s]; exact z.defect, by rw [Frame.len, e, len_move]; exact z.len⟩ ⟨new, Lies.image off.2 g⟩
  rw [← 𝓢.g.lenHull_move g]
  simpa [solutions, X', On.fixed o fix, On.fixed (o' _) fix] using this

theorem lenHull_eq_padHull {V : Space K P} (u : V.Valid) (x : X.Valid) (d : Disjoint V.sites X.sites) :
    𝓢.g.lenHull (Λ * X.κ) (V.lat * Y) (solutions V.source V.kernel X θ) = V.rank * padHull 𝓢 V θ Λ (X, Y) * (X.κ * X.rank) := by
  have := u.rank_pos; have := x.rank_pos; have := x.κ_pos
  have e : (V • X).vanish (fun _ => θ) = solutions V.source V.kernel X θ := by rw [Space.vanish, Frame.lat_smul u x d]; rfl
  rw [padHull, Frame.hull, e]; simp only [κ_smul, toSpace_smul, Space.mul_rank]; field_simp

variable [Counted 𝓢] (v : τ.Valid) (b : 𝓕.Below τ τ') (t : T.Countable) (o : On T Γ)
  (h : ∀ U ⊇ T, U.Countable → ∀ θ > 0, ∀ Λ > 0, ∀ ε > 0, Often 𝓕 τ U Γ B η d θ Λ ε)
include v b t o h

theorem solves_of_zero (zero : 𝓢.g.share B Γ ≤ 0) : Solves 𝓕 τ' T Γ B η d := by
  refine ⟨fun {θ Λ ε} θ0 Λ0 e => ?_⟩
  obtain ⟨y, ⟨⟨_, _⟩, h⟩, x, z⟩ := ((h T le_rfl t θ θ0 Λ Λ0 ε e).and_eventually (𝓕.eventually_holds τ one_pos)).exists
  have := x.source_on; have := x.κ_pos
  have : lat Γ * y.2 ≤ lat Γ * y.1.lat := mul_le_mul_of_apart le_rfl z.le
  replace h := nonneg_of_mul_nonneg_left ((𝓢.g.lenHull_nonneg _ _).trans h) x.unit_pos
  have := rk_nonneg Γ
  grw [b.dim_le v θ0] at h
  filter_upwards [𝓕.eventually_holds τ' one_pos] with y ⟨x, z⟩ off
  have ⟨_, _⟩ := off; have := x.κ_pos
  refine (solutions_le (B' := fun _ => Γ) o off x z.le zero (add_nonneg (b.valid v).k θ0.le) Λ0.le).trans (le_trans ?_ (mul_nonneg h x.unit_pos.le))
  rw [ValuedField.lat_mul (I := y.2)]
  exact (𝓢.g.lenHull_le_len _ _ fun _ => le_sup_of_le_right (inf_le_left.trans (sub.mono le_sup_left))).trans (len_self _).le

theorem solves_of_pad (o' : ∀ z, On T (B z)) {V : Space K P} (u : V.Valid) (pad : 𝓕.Pad V.toSample₂) (e : V.source = Γ)
    (near : (𝓢.g fun z => dist (B z) (V.kernel z)) ≤ 0) : Solves 𝓕 τ' T Γ B η d := by
  subst e
  have n₁ : (𝓢.g fun z => exc (B z) (V.kernel z)) ≤ 0 := le_trans (𝓢.g.mono fun z => excess_le_dist₂ (B z) (V.kernel z)) near
  have n₂ : (𝓢.g fun z => exc (V.kernel z) (B z)) ≤ 0 := le_trans (𝓢.g.mono fun z => (excess_le_dist₂ (V.kernel z) (B z)).trans_eq (dist_comm ..)) near
  refine ⟨fun {θ Λ ε} θ0 Λ0 e => eventually_off t u.countable o o' ?_⟩
  have small : V.rank * 𝓕.hull τ θ V Λ ≤ θ * (𝓕.dim τ θ * rk V.source - d + Λ * η + ε / 2) := by
    refine le_of_tendsto_of_frequently ((𝓕.tendsto_padHull v θ0 u pad Λ0).const_mul _) (frequently_inf_principal.2 ?_)
    refine ((h _ Set.subset_union_left (t.union u.countable) θ θ0 Λ Λ0 _ (half_pos e)).and_eventually (𝓕.eventually_holds τ one_pos)).mono fun ⟨X, Y⟩ ⟨⟨off, h⟩, x, z⟩ => ?_
    replace off := off.mono Set.subset_union_right
    replace h := (solutions_le (B := V.kernel) u.source_on off x z.le n₁ (add_nonneg v.k θ0.le) Λ0.le).trans h
    rw [lenHull_eq_padHull u x off.1] at h
    exact ⟨off, le_of_mul_le_mul_right h x.unit_pos⟩
  have large : V.rank * 𝓕.hull τ' θ V Λ < θ * (𝓕.dim τ' θ * rk V.source - d + Λ * η + ε) := by
    have := u.rank_pos
    grw [(b.hull_mem v θ0 u pad Λ0).2, mul_add, small, girth, ← mul_assoc V.rank, mul_div_cancel₀ _ this.ne']
    linarith [mul_pos θ0 e]
  filter_upwards [eventually_inf_principal.1 (((𝓕.tendsto_padHull (b.valid v) θ0 u pad Λ0).const_mul _).eventually_le_const large),
    𝓕.eventually_holds τ' one_pos] with ⟨X, Y⟩ h ⟨x, z⟩ off
  refine (solutions_le (B' := V.kernel) u.source_on off x z.le n₂ (add_nonneg (b.valid v).k θ0.le) Λ0.le).trans ?_
  rw [lenHull_eq_padHull u x off.1]
  exact mul_le_mul_of_nonneg_right (h off) x.unit_pos.le

end RankTwoForms.Same.Twist
