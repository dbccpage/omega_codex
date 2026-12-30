import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.DivisionByUnit

noncomputable section
namespace RankTwoForms.Heights.Complete.Frames
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} (𝓕 : Frames 𝓢) {a b c ε η H : ℝ} {τ : Kind}
  {p : Frame K P × K.Mod Unit → Prop}

theorem colength_multiples_le_of_auxiliary_factor {q : Frame K P × Frame K P → Prop} (pa : 0 < a) (pb : 0 < b) (p : 0 < H) (e : 0 < η) (h : ∀ᶠ y in 𝓕.pairs a b, q y) :
    ∃ 𝒳 ∈ 𝓕.frames a b, ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳, ∀ Y' ≤ X'.lat, X'.lat ≲ Y' → ∃ (T W : Frame K P) (Y g : _), T.Valid ∧ Disjoint X.sites T.sites ∧ q (X, T) ∧
      W.Valid ∧ Y ≤ W.lat ∧ Lies W.sites Y ∧ (∀ v e, W.share v e Y = X'.share v e Y') ∧
      (∀ k ≥ 0, ∃ c, Tendsto (fun z => len Y (W.vanish (fun _ => k) z)) 𝓢.g.ae (𝓝 c)) ∧ W.IsUnit 𝓢 W.sites H η g ∧
      letI Z := X.toSpace • T; letI N := W.toSpace • Z
      Disjoint W.sites Z.sites ∧ ∃ R ≤ N.lat, N.lat ≲ R ∧ N.defect 𝓢 H H R ≤ 2 * η ∧ N.len (lat g * Z.lat) (Y * Z.lat ⊔ R) ≤ X'.len X'.lat Y' + 2 * η := by
  obtain ⟨ζ, ζ0, h, spans, 𝒳, late, units⟩ := (eventually_mem_nhdsWithin.and <| (𝓕.eventually_pairs.1 h).and <|
    (𝓕.eventually_pairs.1 (𝓕.spans pa pb p e)).and (𝓕.units pa pb p e)).exists
  have := 𝓕.neBot_frames ζ0 ζ0
  refine ⟨_, (h.and (eventually_all (spans.and ((𝓕.rigid pa pb).and late)))).and (eventually_valid.and late), fun X ⟨⟨h, _⟩, x, m⟩ X₀ ⟨⟨_, all⟩, x₀, _⟩ Y₀ i₀ w₀ => ?_⟩
  obtain ⟨X', Y, x', same, d, y, j, v, ln, sh⟩ := x₀.exists_copy Y₀ x.countable
  obtain ⟨spans, rigid, m'⟩ := all X' same x'
  specialize j i₀; specialize v w₀
  obtain ⟨B, g, g', b, dB, u, u', link⟩ := units X m X' m' d ∅ Set.countable_empty
  obtain ⟨T, t, dT, h, spans, link⟩ := exists_off (h.and (spans.and link)) (b.countable.union (x.countable.union x'.countable))
  have := u.lies; have := u'.lies; have := x.lies; have := x'.lies; have := t.lies; have := b.lies
  have d₁ : Disjoint X.sites T.sites := by sites
  have d₂ : Disjoint X'.sites T.sites := by sites
  have d₃ : Disjoint (B.sites ∪ X.sites) (X'.sites ∪ T.sites) := by sites
  have d₄ : Disjoint (B.sites ∪ X'.sites) (X.sites ∪ T.sites) := by sites
  have d₅ : Disjoint B.sites X.sites := by sites
  have d₆ : Disjoint B.sites X'.sites := by sites
  obtain ⟨R', s : T.Spans 𝓢 X' H η R'⟩ := spans d₂
  obtain ⟨R, i, w, small, -, near⟩ := link dT
  have z := t.smul x'.1 d₂; have bx := x.smul b d₅; have n := z.smul bx.1 d₃
  have o : Lies (X'.sites ∪ T.sites) R' := s.lies
  have : Lies (X'.sites ∪ T.sites) (X'.toSpace • T).lat := z.lies
  have : Lies (B.sites ∪ X.sites) (B • X).lat := bx.lies
  have := s.le; have := s.within; have := u.lat_le
  have swap : (B • X').toSpace • X.toSpace • T = (B • X).toSpace • X'.toSpace • T := by simp only [toSpace_smul, smul_smul]; rw [mul_right_comm]
  rw [mul_smul, ← toSpace_smul] at i w small near
  have i' : (B • X).lat * R' ≤ ((B • X).toSpace • X'.toSpace • T).lat := Space.mul_le_lat bx.1 z.1 d₃ le_rfl s.le bx.lies o
  have top : lat g' * (X.toSpace • T).lat ≤ ((B • X).toSpace • X'.toSpace • T).lat :=
    swap ▸ Space.mul_le_lat (b.mul x'.1 d₆) (x.mul t.1 d₁) d₄ u'.lat_le le_rfl u'.lies (x.mul t.1 d₁).lies
  have top' : lat g * (X'.toSpace • T).lat ≤ ((B • X).toSpace • X'.toSpace • T).lat := Space.mul_le_lat bx.1 z.1 d₃ u.lat_le le_rfl u.lies z.lies
  refine ⟨T, B • X', B.lat * Y, g', t, d₁, h d₁, x'.smul b d₆, Space.mul_le_lat b x'.1 d₆ le_rfl j b.lies y, Lies.mul (Lies.inl b.lies) (Lies.inr y),
    fun v e => (Space.share_mul_left b x'.1 d₆ v e (by sites)).trans (sh v e), fun k p => ?_, u', d₄, (B • X).lat * R' ⊔ R, ?_⟩
  · obtain ⟨c, h⟩ := rigid k p Y j
    refine ⟨_, (h.const_mul B.rank).congr fun z => ?_⟩
    have : len _ _ / (B.rank * X'.rank) = len _ _ / X'.rank := Space.share_mul_left b x'.1 d₆ (.dirac z) (fun _ => k) (X := Y) (by sites)
    have r := x'.rank_pos
    exact (((div_eq_iff (mul_pos b.rank_pos r).ne').1 this).trans (by field_simp)).symm
  rw [swap]
  refine ⟨sup_le i' i, by within, (n.defect_sup_le 𝓢 ..).trans ?_, ?_⟩
  · rw [Frame.defect_left bx.1 z d₃ (Lies.compl o d₃)]; linarith [s.defect]
  have le : lat g * (Y * T.lat ⊔ R') ≤ B.lat * Y * (X.toSpace • T).lat ⊔ (B • X).lat * R' := by
    rw [mul_sup_eq, Frame.lat_smul x.1 t d₁, mul_mul_mul_comm, ← Frame.lat_smul b x d₅]; gcongr
  have up := s.len Y j v (by sites)
  rw [← u.len_mul bx (by sites) (by sites) (by within), ln] at up
  rw [← Frame.lat_smul x'.1 t d₂, ← Frame.lat_smul x.1 t d₁] at near
  rw [← sup_assoc]
  refine (n.len_triangle _ (lat g * (X'.toSpace • T).lat ⊔ R) _).trans ((add_le_add near (le_trans ?_ up)).trans_eq (by ring))
  rw [Frame.len, len_sup_of_le le_sup_right]
  exact n.len_mono le_rfl (le.trans le_sup_left) (Within.mul (.refl _) (by within))

theorem tendsto_complete_iff {α : Type*} {l : Filter α} {y : α → Frame K P × K.Mod Unit} : Tendsto y l (𝓕.complete τ) ↔
    Tendsto (fun i => (y i).1) l (𝓕.frames τ.a τ.b) ∧ ∀ ε > 0, ∀ᶠ i in l, (y i).1.Holds 𝓢 τ.m τ.k (𝓕.colength τ) ε (y i).2 := by
  simp only [complete, tendsto_inf (y₁ := comap _ _), tendsto_comap_iff, tendsto_iInf, tendsto_principal]; rfl

theorem tendsto_frames (τ : Kind) : Tendsto Prod.fst (𝓕.complete τ) (𝓕.frames τ.a τ.b) := (𝓕.tendsto_complete_iff.1 tendsto_id).1

theorem eventually_holds (τ : Kind) (p : 0 < ε) : ∀ᶠ y in 𝓕.complete τ, y.1.Valid ∧ y.1.Holds 𝓢 τ.m τ.k (𝓕.colength τ) ε y.2 :=
  ((𝓕.tendsto_frames τ).eventually eventually_valid).and ((𝓕.tendsto_complete_iff.1 tendsto_id).2 ε p)

theorem eventually_complete :
    (∀ᶠ y in 𝓕.complete τ, p y) ↔ ∃ ε > 0, ∀ᶠ X in 𝓕.frames τ.a τ.b, ∀ Y, X.Holds 𝓢 τ.m τ.k (𝓕.colength τ) ε Y → p (X, Y) := by
  refine ⟨fun h => ?_, fun ⟨ε, e, h⟩ => (((𝓕.tendsto_frames τ).eventually h).and (𝓕.eventually_holds τ e)).mono fun y h => h.1 _ h.2.2⟩
  have b := hasBasis_biInf_principal' (p := fun ε : ℝ => ε > 0) (s := fun ε => {y : Frame K P × _ | y.1.Holds 𝓢 τ.m τ.k (𝓕.colength τ) ε y.2})
    (fun x p y q => ⟨min x y, lt_min p q, fun _ h => Frame.Holds.mono h (min_le_left x y) (by simp), fun _ h => Frame.Holds.mono h (min_le_right x y) (by simp)⟩)
    ⟨1, one_pos⟩
  rw [complete, (((basis_sets _).comap _).inf b).eventually_iff] at h
  obtain ⟨⟨S, ε⟩, ⟨s, e⟩, h⟩ := h
  exact ⟨ε, e, mem_of_superset s fun X m Y y => h ⟨m, y⟩⟩

theorem nonneg_of_frequently (h : ∀ ε > 0, ∃ᶠ X in 𝓕.frames τ.a τ.b, ∃ Y, X.Holds 𝓢 τ.m τ.k c ε Y) : 0 ≤ c := le_of_forall_pos_le_add fun ε e =>
  have ⟨_, ⟨_, h⟩, x⟩ := ((h ε e).and_eventually eventually_valid).exists
  (x.len_nonneg ..).trans h.len

variable (v : τ.Valid)
include v

theorem transfer {s} (o : s ∈ Set.Ioo (0 : ℝ) 1) (e : 0 < ε) : ∃ 𝒳 ∈ 𝓕.frames τ.a τ.b, ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳, ∀ J ≤ X'.lat, X'.lat ≲ J →
    ∃ Y ≤ X.lat, X.lat ≲ Y ∧ s * X.defect 𝓢 τ.m τ.k Y ≤ X'.defect 𝓢 τ.m τ.k J + ε ∧ (1 - s) * X.len X.lat Y ≤ X'.len X'.lat J + ε := by
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt e 6
  obtain ⟨H, H0, hm, hk⟩ := exists_height τ.m τ.k
  obtain ⟨𝒳, late, twins⟩ := 𝓕.colength_multiples_le_of_auxiliary_factor v.a v.b H0 η0 (𝓕.descends v.a v.b τ.m τ.k o η0)
  refine ⟨_, eventually_valid.and late, fun X ⟨x, m⟩ X₀ m₀ Y₀ i₀ w₀ => ?_⟩
  obtain ⟨T, X', Y, g, t, dT, down, x', i, o, sh, -, u, d', R, r, r', small, near⟩ := twins X m X₀ m₀.2 Y₀ i₀ w₀
  have z := t.smul x.1 dT; have n := z.smul x'.1 d'
  have le : Y * (X.toSpace • T).lat ≤ (X'.toSpace • X.toSpace • T).lat := Space.mul_le_lat x'.1 z.1 d' i le_rfl o z.lies
  obtain ⟨J, j, j', eq, share⟩ := u.exists_div x' z d' (sup_le le r) (by within) H0.le
  obtain ⟨Z, z₁, z₂, hd, hl⟩ := down J j j'
  refine ⟨Z, z₁, z₂, ?_, by linarith⟩
  have sum := n.defect_sup_le 𝓢 τ.m τ.k (Y * (X.toSpace • T).lat) R
  rw [Frame.defect_right x' z d' (Lies.compl o d'.symm)] at sum
  have rel := (n.defect_mono 𝓢 (le_refl R) hm hk).trans small
  simp only [Frame.defect, sh] at sum rel hd ⊢
  linarith [share _ (fun z => τ.m (𝓢.plane z)) (.inl rfl) fun _ => ⟨v.m _, hm _⟩, share _ (fun _ => τ.k) (.inr rfl) fun _ => ⟨v.k, hk⟩]

theorem eventually_of_frequently (h : ∀ ε > 0, ∃ᶠ X in 𝓕.frames τ.a τ.b, ∃ Y, X.Holds 𝓢 τ.m τ.k c ε Y) (e : 0 < ε) :
    ∀ᶠ X in 𝓕.frames τ.a τ.b, ∃ Y, X.Holds 𝓢 τ.m τ.k c ε Y := by
  have := 𝓕.nonneg_of_frequently h
  obtain ⟨s, s0, hs⟩ := exists_pos_mul_lt e (c + ε + 2)
  have s1 : s < 1 := by nlinarith
  obtain ⟨𝒳, late, transfer⟩ := 𝓕.transfer v ⟨s0, s1⟩ (mul_pos s0 s0)
  obtain ⟨X', ⟨J, j⟩, m'⟩ := ((h _ (mul_pos s0 s0)).and_eventually late).exists
  filter_upwards [late] with X m
  obtain ⟨Y, i, w, d, l⟩ := transfer X m X' m' J j.le j.within
  exact ⟨Y, i, w, le_of_mul_le_mul_left (by linarith [j.defect, mul_le_mul_of_nonneg_left (by nlinarith : 2 * s ≤ ε) s0.le]) s0,
    le_of_mul_le_mul_left (by linarith [j.len, mul_pos s0 (sub_pos.2 s1)]) (sub_pos.2 s1)⟩

theorem isLeast_colength : IsLeast {c | ∀ ε > 0, ∀ᶠ X in 𝓕.frames τ.a τ.b, ∃ Y, X.Holds 𝓢 τ.m τ.k c ε Y} (𝓕.colength τ) := by
  have := 𝓕.neBot_frames v.a v.b
  refine ⟨fun ε e => ?_, fun c h => csInf_le ⟨0, fun c h => 𝓕.nonneg_of_frequently fun ε e => (h ε e).frequently⟩ h⟩
  obtain ⟨H, H0, hm, hk⟩ := exists_height τ.m τ.k
  obtain ⟨c, h, l⟩ := exists_lt_of_csInf_lt (s := {c | ∀ ε > 0, ∀ᶠ X in 𝓕.frames τ.a τ.b, ∃ Y, X.Holds 𝓢 τ.m τ.k c ε Y})
    ⟨τ.a * τ.b * H, fun ε e => ((𝓕.exists_relations v.a v.b H0.le e).and eventually_valid).mono
    fun X ⟨⟨R, _, h⟩, x⟩ => ⟨R, h.lower x hm hk⟩⟩ (lt_add_of_pos_right (𝓕.colength τ) (half_pos e))
  exact (h _ (half_pos e)).mono fun X ⟨Y, h⟩ => ⟨Y, h.mono (by linarith)⟩

theorem colength_le (e : 0 < ε) :
    ∃ η > 0, ∀ᶠ X in 𝓕.frames τ.a τ.b, ∀ Y ≤ X.lat, X.lat ≲ Y → X.defect 𝓢 τ.m τ.k Y ≤ η → 𝓕.colength τ ≤ X.len X.lat Y + ε := by
  by_contra! n
  exact (sub_lt_self _ e).not_ge <| (𝓕.isLeast_colength v).2 fun _ => 𝓕.eventually_of_frequently v fun η p =>
    (n η p).mono fun X ⟨Y, i, w, d, l⟩ => ⟨Y, i, w, d, by linarith⟩

theorem len_le (e : 0 < ε) : ∃ η > 0, ∀ᶠ y in 𝓕.complete τ, ∀ J ≤ y.1.lat, y.1.defect 𝓢 τ.m τ.k J ≤ η → y.1.len J y.2 ≤ ε := by
  obtain ⟨η, p, h⟩ := 𝓕.colength_le v (half_pos e)
  refine ⟨η / 2, half_pos p, ?_⟩
  filter_upwards [(𝓕.tendsto_frames τ).eventually h, 𝓕.eventually_holds τ (half_pos p), 𝓕.eventually_holds τ (half_pos e)] with ⟨X, Y⟩ h ⟨x, y⟩ y' J j d
  have := y.le; have := y.within; have l := y'.2.len
  dsimp only at *
  linarith [x.len_sup_add j y.le y.within, h _ (sup_le j y.le) (by within) ((x.defect_sup_le 𝓢 ..).trans (by linarith [y.defect]))]

theorem eventually_exists (h : ∀ᶠ y in 𝓕.complete τ, p y) : ∀ᶠ X in 𝓕.frames τ.a τ.b, ∃ Y, Lies X.sites Y ∧ p (X, Y) := by
  obtain ⟨ε, e, h⟩ := 𝓕.eventually_complete.1 h
  obtain ⟨Λ, Λ0, hΛ⟩ := exists_pos_lt_mul e (𝓕.colength τ + ε)
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt e (1 + Λ)
  filter_upwards [h, (𝓕.isLeast_colength v).1 η η0, eventually_valid] with X h ⟨Y, y⟩ x
  have := x.κ_pos
  let W : Weight (P ⊕ P) := 𝓢.w.map (Sum.inl (β := P)) + 𝓢.g.map (Sum.inr (α := P))
  let B := Sum.elim (X.vanish fun z => τ.m (𝓢.plane z)) (X.vanish fun _ => τ.k)
  obtain ⟨H, -, hm, hk⟩ := exists_height τ.m τ.k
  have u : X.lat ≲ᵤ B := ⟨H, by
    rintro (z | z) <;> dsimp only [B, Sum.elim_inl, Sum.elim_inr]
    exacts [twist_le_vanish (hm _), twist_le_vanish hk]⟩
  have m := W.isLenMinimiser (Λ * X.κ) X.lat B u
  have cost (J) : len X.lat J + Λ * X.κ * W.lenShare B J = X.κ * X.rank * (X.len X.lat J + Λ * X.defect 𝓢 τ.m τ.k J) := by
    rw [show W.lenShare B J = 𝓢.w.lenShare (X.vanish fun z => τ.m (𝓢.plane z)) J + 𝓢.g.lenShare (X.vanish fun _ => τ.k) J from rfl,
      x.len_eq, x.lenShare_eq, x.lenShare_eq, Frame.defect]; ring
  have le := m.cost_minimiser_length_le y.le y.within u
  rw [cost, cost, mul_le_mul_iff_right₀ x.unit_pos] at le
  replace le := le.trans (by linarith [y.len, mul_le_mul_of_nonneg_left y.defect Λ0.le] : _ ≤ 𝓕.colength τ + ε)
  refine ⟨_, W.lies_lenMinimiser _ x.countable x.lies (by rintro (z | z) <;> dsimp only [B, Sum.elim_inl, Sum.elim_inr] <;> exact Lies.vanish x.lies (x.kernel_on z)) u,
    h _ ⟨m.le, m.within, le_of_mul_le_mul_left ((le_add_of_nonneg_left (x.len_nonneg ..)).trans (le.trans hΛ.le)) Λ0, le.trans' ?_⟩⟩
  exact le_add_of_nonneg_right (mul_nonneg Λ0.le (x.defect_nonneg 𝓢 _ _ _ (by within [m.le])))

theorem neBot_complete : (𝓕.complete τ).NeBot := ⟨fun e =>
  have := 𝓕.neBot_frames v.a v.b
  have ⟨_, _, _, h⟩ := (𝓕.eventually_exists (p := fun _ => False) v (by simp [e])).exists
  h⟩

end RankTwoForms.Heights.Complete.Frames
