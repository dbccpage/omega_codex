import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.AmbientSystem
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Multiplicities

noncomputable section
namespace RankTwoForms.Component.Ruzsa
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology MeasureTheory Heights Heights.Complete

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {a b k δ ε Λ H : ℝ}

namespace AmbientSystem.Valid
variable (w g : Weight P) {X Z : AmbientSystem K P} {L J M Y : K.Mod Unit} {f : P → ℝ} (x : X.Valid)
include x

theorem count (z : Z.Valid) (d : Disjoint X.sites Z.sites) (l : L ≤ X.lat) (j : J ≤ L) (o : Lies Z.sitesᶜ L) (o' : Lies Z.sitesᶜ J) (p : 0 < δ) (q : 0 ≤ Λ)
    (h0 : 0 ≤ H) (hk : k + δ ≤ H) (hf : ∀ u, f u + δ ≤ H) (b : Bdd f := by fun_prop) :
    (X * Z).hull g (fun _ => k + δ) Λ (L * Z.lat) + X.hull w (f · + δ) Λ J ≤
      δ * (w + g).hull (Λ * H / δ) (span (X * Z).lat) (X * Z).kernel / (X * Z).rank +
        Λ * (X.share g (fun _ => k + δ) J + X.share g (fun _ => k) L + X.share w f L) := by
  have v := x.mul z d; have := v.pos; have := v.bounded; have := z.lies
  have i := x.mul_le z d l o; have i' : J * Z.lat ≤ L * Z.lat := by gcongr
  obtain ⟨R, m⟩ : ∃ R, (w + g).IsMinimiser (Λ * H / δ) (span (X * Z).lat) (X * Z).kernel R := ⟨_, Weight.isMinimiser_least ..⟩
  grw [← m.eq, x.hull_le_mul w z d (j.trans l) o' q, ← x.share_mul g z d l.within o, ← x.share_mul w z d l.within o,
    ← x.share_mul g z d (j.trans l).within o']
  generalize L * Z.lat = L, J * Z.lat = J, X * Z = X at *
  have small (w : Weight P) {f : P → ℝ} (hf : ∀ u, f u + δ ≤ H) (b : Bdd f) :
      X.share w (f · + δ) (twist δ L ⊔ L ⊓ sub R) ≤ X.share w f L + H * w.share X.kernel R / X.rank := by
    grw [v.share_sup_le w (by within) (by within), share, share, w.lenShare_vanish_twist .., w.lenShare_vanish_le (inf_le_left.trans i) _ hf,
      w.share_le_share _ (span_le_iff.2 inf_le_right)]
    simp [share]
  have total : len L (twist δ L ⊔ L ⊓ sub R) ≤ δ * exc (span X.lat) R := by
    rw [inf_comm, ← sup_inf_assoc_of_le _ (twist_le L p.le), len_inf', len_target _ _ p.le]; gcongr
  rw [len_eq_of_le_left i' _] at total
  grw [v.hull_le g (Y := L) (J := J ⊔ (twist δ L ⊔ L ⊓ sub R)) (by within) (by within) q, v.share_sup_le g (by within) (by within),
    v.hull_le w (Y := J) (J := twist δ L ⊔ L ⊓ sub R) (by within) (by within) q, small w hf b, small g (fun _ => hk) (by fun_prop),
    show (w + g).share X.kernel R = w.share X.kernel R + g.share X.kernel R from rfl]
  have : δ * (Λ * H / δ) = Λ * H := by field_simp
  linear_combination (total - (w.share X.kernel R + g.share X.kernel R) * this) / X.rank

omit x in
@[simps] def _root_.RankTwoForms.Component.Ruzsa.AmbientSystem.at (X : AmbientSystem K P) (M : K.Mod Unit) : AmbientSystem K P := { X with lat := M }

protected theorem «at» (l : M ≤ X.lat) (v : X.lat ≲ M) (o : Lies X.sites M) : (X.at M).Valid :=
  ⟨x.countable, o, x.on, l.trans_within x.bounded, by simpa [le_antisymm l.within.span_le v.span_le] using x.rank_eq, x.pos⟩

theorem hull_le_at (l : M ≤ X.lat) (y : Y ≤ M) (q : 0 ≤ Λ) :
    X.hull g (fun _ => k + δ) Λ Y ≤ (X.at M).hull g (fun _ => δ) Λ Y + Λ * X.share g (fun _ => k) M := by
  have := x.pos
  have i : g.lenHull Λ Y (vanish X.lat X.kernel (fun _ => k + δ) · ⊔ twist δ M) ≤ g.lenHull Λ Y (vanish M X.kernel fun _ => δ) :=
    g.lenHull_mono le_rfl le_rfl fun _ => by unfold vanish; order
  grw [hull, g.lenHull_le_quot_add Λ Y (twist δ M) _, i, g.lenShare_vanish_twist ..]
  simp [hull, share, AmbientSystem.at, add_div, mul_div_assoc]

theorem hull_at_le (l : twist k X.lat ≤ M) (y : Y ≤ X.lat) (q : 0 ≤ Λ) : (X.at M).hull g (fun _ => δ) Λ Y ≤ X.hull g (fun _ => k + δ) Λ Y :=
  div_le_div_of_nonneg_right (g.lenHull_mono le_rfl le_rfl fun _ => by grw [vanish, vanish, at_lat, ← l, twist_twist, add_comm]; rfl) x.pos.le

end AmbientSystem.Valid

@[simps] def _root_.RankTwoForms.Heights.Space.plainLattice (N : Space K P) : AmbientSystem K P := ⟨N.sites, N.lat, N.kernel, N.rank⟩

variable {N V : Space K P} {𝓢 : Surface K P} (𝓕 : Complete.Frames 𝓢) {m : Component.Level}

theorem valid_plainLattice (n : N.Valid) : N.plainLattice.Valid := ⟨n.countable, n.lies, n.kernel_on, by simp, by simpa using n.rank_eq, n.rank_pos⟩

theorem plainLattice_is_samp (n : N.Valid) : N.plainLattice.IsPlainLatticeOf N.toSample₂ := (valid_plainLattice n).is_plain rfl

theorem plainLattice_mul (n : N.Valid) (v : V.Valid) (d : Disjoint N.sites V.sites) : (N * V).plainLattice = N.plainLattice * V.plainLattice := AmbientSystem.ext rfl (Space.lat_mul n v d) rfl rfl

theorem plainLattice_smul {X : Complete.Frame K P} (v : V.Valid) (x : X.Valid) (d : Disjoint V.sites X.sites) : (V • X).plainLattice = V.plainLattice * X.plainLattice := plainLattice_mul v x.1 d

variable [Counted 𝓢] (b0 : 0 < b) (m0 : 0 ≤ m) (mean : ∫ Λ, m Λ ≤ b) (p : 0 < δ)
include b0 m0 mean p

theorem le_colength (a0 : 0 < a) :
    δ * (a * b - (a + b) * (b + δ - ∫ Λ, m Λ)) ≤ 𝓕.colength ⟨a, b, m + δ, b + δ⟩ - 𝓕.colength ⟨a, b, m, b + δ⟩ := by
  obtain ⟨I, 𝒰, u, X, x, l, f : 𝓢.IsFrame 𝒰 (fam x).familySample _ _ _⟩ := 𝓕.exists_isFrame a0 b0
  obtain ⟨-, _, _⟩ := Counted.out (𝓢 := 𝓢) 𝒰
  have s := f.sized; have y := s.has_largest m b
  have e {m} (h : 0 ≤ m) := (𝓕.tendsto_complete (τ := ⟨a, b, m, b + δ⟩) ⟨a0, b0, h, by positivity⟩ x l s (s.isLargest ..)).1
  have up := Lines.dim_le (k := b + δ) f y.fst m0 (fun Λ => (sub_nonpos.2 mean).trans (m0 Λ)) (by linarith)
  have : 0 ≤ b + δ - ∫ Λ, m Λ := by linarith
  rw [← s.dim_of_has y, sup_of_le_right m0, max_eq_left (by linarith)] at up
  grw [s.dim_largest le_rfl (by linarith), s.gaussShare_le_add y.le _ b, y.gauss, add_sub_cancel_left, max_eq_left p.le] at up
  rw [← e m0, ← e (m := m + δ) fun Λ => add_nonneg (m0 Λ) p.le]
  linarith [f.flat.dim_add_const m0 b0.le p.le]

theorem le_hull_points (e : 0 < ε) : ∀ᶠ C in atTop, ∀ᶠ a in atTop, ∀ᶠ y in 𝓕.complete ⟨a, b, m, b + δ⟩,
    a * (δ * ((∫ Λ, m Λ) - δ) - 5 * ε) * y.1.κ ≤ y.1.plainLattice.hull 𝓢.w (fun z => m (𝓢.plane z) + δ) (a * C * y.1.κ) y.2 := by
  obtain ⟨H, H0, top, -⟩ := exists_height (m + δ) 0
  have m1 : (0 : Component.Level) ≤ m + δ := fun Λ => add_nonneg (m0 Λ) p.le
  obtain ⟨s, s0, small⟩ := Degree.exists_small (fun s => max s (10 * (b + H) * H * s / ε)) (b := 1) (by simp)
  rw [max_lt_iff, div_lt_one e] at small
  have d0 : 0 < s ^ 2 * H := by positivity
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.atTop_mul_const d0).eventually_ge_atTop (δ * b)] with C C0 (large : _ ≤ C * _)
  filter_upwards [eventually_ge_atTop H, (tendsto_id.atTop_mul_const e).eventually_ge_atTop (δ * b * (b + δ - ∫ Λ, m Λ))] with a le (err : _ ≤ a * ε)
  have a0 := H0.trans_le le; have ae := mul_pos a0 e
  obtain ⟨η, h0, low⟩ := 𝓕.colength_le (τ := ⟨a, b, m + δ, b + δ⟩) ⟨a0, b0, m1, by positivity⟩ ae
  have v : Kind.Valid ⟨a, b, m + δ, 0⟩ := ⟨a0, b0, m1, le_rfl⟩
  filter_upwards [𝓕.eventually_holds _ (lt_min ae (half_pos h0)), (𝓕.tendsto_frames ⟨a, b, m, b + δ⟩).eventually <|
    low.and (𝓕.eventually_exists v ((𝓕.len_le_rate v rfl top H0.le d0 ⟨s0, small.1⟩).and (𝓕.eventually_holds _ (half_pos h0))) :)]
  intro ⟨X, Y⟩ ⟨x, i, w, d, len⟩ ⟨low, Z, _, rate, _, i', w', d', _⟩
  dsimp only at *
  have k0 := x.κ_pos
  obtain ⟨J, j, u, eq, -⟩ := (valid_plainLattice x.1).exists_min 𝓢.w (fun z => m (𝓢.plane z) + δ) i.within (Λ := a * C * X.κ) (by positivity)
  have same : X.defect 𝓢 (m + δ) 0 J = X.plainLattice.share 𝓢.w (fun z => m (𝓢.plane z) + δ) J :=
    add_eq_left.2 (by rw [Space.share, 𝓢.g.lenShare_vanish_of_nonpos (j.trans i) _ fun _ => le_rfl, zero_div])
  rw [← eq, ← same, x.len_eq, Space.plainLattice_rank, mul_right_comm _ X.rank, mul_div_cancel_right₀ _ x.rank_pos.ne']
  suffices a * (δ * ((∫ Λ, m Λ) - δ) - 5 * ε) ≤ X.len Y J + a * C * X.defect 𝓢 (m + δ) 0 J by linear_combination X.κ * this
  obtain h | h := le_total (s ^ 2 * H) (X.defect 𝓢 (m + δ) 0 J)
  · linear_combination a * C * h + a * large + a * δ * mean + x.len_nonneg Y J + 5 * ae + a * δ * p
  have low := low (J ⊓ Z) (by order) (by within) <| (add_le_add
    ((x.share_mono 𝓢.w inf_le_right fun _ => le_rfl).trans ((x.points_le 𝓢 (m + δ) 0 Z).trans d'))
    ((x.share_mono 𝓢.g (inf_le_left.trans j) fun _ => le_rfl).trans ((x.gauss_le 𝓢 m (b + δ) Y).trans (d.trans (min_le_right ..))))).trans (by simp)
  have rate := rate J (j.trans i) h
  grw [show s * H + 4 * (s ^ 2 * H) / s = 5 * s * H by field_simp; ring, show a + H ≤ 2 * a by linarith] at rate
  grw [x.len_triangle X.lat Y _, x.len_triangle Y J _, len, min_le_left, show X.len J (J ⊓ Z) = X.len J Z by rw [Frame.len, len_inf, Frame.len]] at low
  linear_combination low + rate + ae + a * small.2 + err + le_colength 𝓕 b0 m0 mean p a0 + a * C * x.defect_nonneg 𝓢 (m + δ) 0 J

theorem curve_hull_le (e : 0 < ε) (l : 0 ≤ Λ) : ∃ C > 0, ∀ᶠ a in atTop, ∃ η > 0, ∀ᶠ X in 𝓕.frames a b, ∀ (Z : Space K P) Y d, Z.Valid →
    Disjoint X.sites Z.sites → Y ≤ X.lat → Lies Z.sitesᶜ Y → X.defect 𝓢 m b Y ≤ η →
      (X.toSample₂ * Z.toSample₂).hull (𝓢.w + 𝓢.g) (a * C * X.κ) ≤ a * (b + d) * (X.κ * (X.rank * Z.rank)) →
      (X.plainLattice * Z.plainLattice).hull 𝓢.g (fun _ => b + δ) (a * Λ * X.κ) (Y * Z.lat) ≤ a * δ * (b + δ - (∫ Λ, m Λ) + d + ε) * X.κ := by
  obtain ⟨C, le, h⟩ := ((eventually_gt_atTop Λ).and (le_hull_points 𝓕 b0 m0 mean p (ε := δ * ε / 8) (by positivity))).exists
  obtain ⟨H, H0, hm, hk⟩ := exists_height (m + δ) (b + δ)
  have C0 := l.trans_lt le; have h0 : 0 < δ * ε / 8 / C := by positivity
  refine ⟨C * H / δ, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with a h a0
  refine ⟨_, h0, (𝓕.eventually_exists ⟨a0, b0, m0, by positivity⟩ (h.and (𝓕.eventually_holds _ h0))).mono ?_⟩
  intro X ⟨J, oj, low, x, j, _, dj, _⟩ Z Y D z d i oy dy generic
  dsimp only at *
  have k0 := x.κ_pos; have x' := valid_plainLattice x.1; have z' := valid_plainLattice z; have v := x'.mul z' d; have := v.hasLim; have := z.lies
  have o : Lies Z.sitesᶜ (Y ⊔ J) := by sites
  have main := x'.count 𝓢.w 𝓢.g (f := fun u => m (𝓢.plane u)) (Λ := a * C * X.κ) z' d (sup_le i j) le_sup_right o (Lies.compl oj d.symm) p
    (by positivity) H0.le hk fun _ => hm _
  rw [(((plainLattice_is_samp x.1).mul x' (plainLattice_is_samp z) z' d).iso v).hull_eq _, Samp.hull_sampled .., ← mul_assoc _ X.κ, ← div_le_iff₀ (mul_pos x.rank_pos z.rank_pos),
    show a * (C * H / δ) * X.κ = a * C * X.κ * H / δ by ring] at generic
  have s₁ : X.plainLattice.share 𝓢.g _ J ≤ _ := (x.gauss_le 𝓢 m _ J).trans dj
  have s₂ : X.plainLattice.share _ _ _ + X.plainLattice.share _ _ _ ≤ _ := (x.defect_sup_le 𝓢 m b Y J).trans <|
    add_le_add dy ((x.defect_mono 𝓢 le_rfl le_rfl (le_add_of_nonneg_right p.le) j.within).trans dj)
  refine (v.hull_mono 𝓢.g (mul_le_mul_of_apart (le_sup_left (b := J)) (le_refl Z.lat)) (x'.mul_le z' d (sup_le i j) o).within (Λ' := a * C * X.κ)
    (by positivity) (by gcongr)).trans ?_
  have : C * (δ * ε / 8 / C) = δ * ε / 8 := by field_simp
  simp only [AmbientSystem.mul_rank, Space.plainLattice_rank, Space.plainLattice_lat] at main
  linear_combination main + low + δ * generic + a * C * X.κ * (s₁ + s₂) + 3 * a * X.κ * this

end RankTwoForms.Component.Ruzsa
