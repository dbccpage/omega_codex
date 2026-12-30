import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.MinimiserStability
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.LatticeInOwnTarget
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.ColengthBaseInvariance

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component

attribute [-instance] instSMulOfMul

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {X T F : Frame K P} {W : Space K P} {C M Y : K.Mod Unit} {l μ η ε Λ : ℝ}

theorem exists_flat_relations (f : F.Valid) (m : F.IsFull M) (l0 : 0 < l) (μ0 : 0 < μ) (η0 : 0 < η) (η1 : η ≤ 1)
    (flat : 𝓢.g.lengthDeficit (μ * F.κ) M (F.own M l) ≤ η * μ * (F.κ * F.rank)) (total : l * F.toSample₂.hull 𝓢.g (μ / η * F.κ) ≤ (l + η) * μ * (F.κ * F.rank)) :
    letI σ S := 𝓢.g.lenShare (F.own M l) S / F.rank
    ∃ R ≤ M, M ≲ R ∧ σ R ≤ η * (l + η) ∧ ∀ S ≤ M, len S R ≤ (σ S + 2 * η) * (μ * (F.κ * F.rank)) ∧
      (σ S - σ R) * (μ * (F.κ * F.rank)) ≤ len S R + 𝓢.g.lengthDeficit (μ * F.κ) S (F.own M l) := by
  have κ := f.κ_pos; have r := f.rank_pos; have := f.hasLim; have := m.le
  have u : M ≲ᵤ F.own M l := .vanish (.const l) (.refl _)
  obtain ⟨R, h : 𝓢.g.IsLenMinimiser _ _ _ R, -⟩ := 𝓢.g.exists_isLenMinimiser (μ / η * F.κ) M (F.own M l)
  have cost := mul_le_mul_of_nonneg_left (𝓢.g.hullAt_le_hull l (μ / η * F.κ) M F.kernel) l0.le
  rw [Space.toSample₂, Samp.hull_sampled ..] at total; rw [𝓢.g.mul_hullAt _ _ _ _ l0, m.span_eq, ← h.eq] at cost
  replace cost := cost.trans total
  have e (x : ℝ) : x / F.rank * (μ * (F.κ * F.rank)) = μ * F.κ * x := by field_simp
  have := h.le; have := h.within
  refine ⟨R, h.le, h.within, ?_, fun S i => ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ r]
    exact le_of_mul_le_mul_left (((le_add_of_nonneg_left (len_nonneg ..)).trans cost).trans_eq (by field_simp)) (by positivity)
  · have a := 𝓢.g.lenHull_le (μ * F.κ) (F.own M l) (sup_le i h.le)
    have b := len_add le_sup_right (sup_le i h.le) h.within
    have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_div_self μ0.le η0 η1) κ.le) (𝓢.g.lenShare_nonneg (F.own M l) R)
    rw [len_sup] at b; rw [Weight.lengthDeficit, m.lenShare_self_eq_mul_rank _ l0.le] at flat; rw [add_mul, e]
    linarith [mul_le_mul_of_nonneg_left (𝓢.g.lenShare_sup_le (F.own M l) S R) (mul_pos μ0 κ).le]
  · rw [sub_mul, e, e, Weight.lengthDeficit]
    linarith [𝓢.g.lenHull_le_add_len (μ * F.κ) S R (F.own M l), 𝓢.g.lenHull_le_mul (μ * F.κ) R (F.own M l)]

variable (𝓢) in
def Frame.Stable (T X : Frame K P) (l η : ℝ) (Y : K.Mod Unit) : Prop := letI N := X.toSpace • T
  ∃ R, N.IsFull R ∧ N.share 𝓢.g (fun _ => l) R ≤ η ∧ ValuedField.len (T.lat • Y) R ≤ hallLen T.sites T.lat (T.κ * T.rank / X.κ) Y R + η * (N.κ * N.rank)

variable (𝓢) in
structure Frame.Ample (T : Frame K P) (W : Space K P) (k l μ η : ℝ) (C : K.Mod Unit) : Prop where
  full : W.IsFull C
  exponent : W.share 𝓢.g (fun _ => k) C ≤ η
  generates : l - η ≤ W.share 𝓢.g (fun _ => k + l) C
  flat : 𝓢.g.lengthDeficit (μ * T.κ) (C * T.lat) ((W * T.toSpace).own (C * T.lat) l) ≤ η * μ * (T.κ * (W.rank * T.rank))

theorem exists_crossed {k s ρ : ℝ} (a : T.Ample 𝓢 W k l μ (s * s) C) (l0 : 0 < l) (s0 : 0 < s) (s1 : s ≤ 1 / 2) (x : X.Valid) (t : T.Valid)
    (d : Disjoint X.sites T.sites) (dW : Disjoint W.sites (X.sites ∪ T.sites)) (μ0 : 0 < μ) (y : Y ≤ X.lat) (oY : Lies X.sites Y)
    (stable : T.Stable 𝓢 X l (s * s) Y) (keeps : T.Keeps (W • X) 𝓢.g (fun _ => k + l) (1 - s) (s * s)) (hρ : T.κ * T.rank / X.κ = ρ)
    (total : letI F := (W • X).toSpace • T; l * F.toSample₂.hull 𝓢.g (μ / (s * s) * F.κ) ≤ (l + s * s) * μ * (F.κ * F.rank)) :
    letI u := X.κ * X.rank; letI v := ρ * u * (μ * W.rank)
    ∃ R₀ R₁ R, Crossed W.sites T.sites C T.lat Y R₀ R₁ R ∧ ρ * len (C • Y) R₀ ≤ 2 * (l + 1) * v ∧
      len (T.lat • Y) R₁ ≤ hallLen T.sites T.lat ρ Y R₁ + s * s * (ρ * u) ∧
      ρ * len (C • Y) R₀ ≤ hallLen T.sites T.lat ρ (C • Y) R + s * (3 * l + 12) * v ∧
      (∀ Z ≤ Y, Lies W.sitesᶜ Z → Lies T.sitesᶜ Z → (X.share 𝓢.g (fun _ => l) Z - s * (2 * l + 12)) * v ≤ len (T.lat • C • Z) R) ∧
      ∀ J ≤ T.lat • Y, Lies W.sitesᶜ J → len (C • J) R ≤ ((X.toSpace • T).share 𝓢.g (fun _ => l) J + 2 * (s * s)) * v := by
  have ss : s * s ≤ s := mul_le_of_le_one_left s0.le (by linarith only [s1])
  have small : s * s * (l + s * s) ≤ s * (s * (l + 1)) := by linear_combination s * s * (ss.trans s1) + 1 / 2 * mul_pos s0 s0
  obtain ⟨R₁, r₁, share₁, onto⟩ := stable
  have c := a.full
  have ⟨d₁, d₂⟩ := Set.disjoint_union_right.1 dW
  have d₃ : Disjoint (W • X).sites T.sites := d₂.union_left d
  have d₄ : Disjoint (W * T.toSpace).sites X.sites := d₁.union_left d.symm
  have n := t.smul x.1 d; have b := x.smul c.1 d₁; have f := t.smul b.1 d₃; have z := c.mul t.1 d₂
  have := x.lies; have := t.lies; have := c.lies; have := c.on_sites; have := c.le; have o₁ : Lies (X.sites ∪ T.sites) R₁ := r₁.on_sites
  have := x.κ_pos; have := t.κ_pos; have := x.rank_pos; have := t.rank_pos; have := c.rank_pos
  have eN : (X.toSpace • T).lat = T.lat • X.lat := (Frame.lat_smul x.1 t d).trans (mul_comm ..)
  set F := (W • X).toSpace • T
  have e₁ : W * T.toSpace * X.toSpace = F.toSpace := mul_right_comm ..
  have e₂ (J : K.Mod Unit) : C * T.lat * J = T.lat • C • J := by rw [mul_comm C]; exact mul_assoc ..
  have m : F.IsFull (T.lat • C • X.lat) := e₁ ▸ e₂ _ ▸ z.mul x.1 d₄
  have flat {J} (i : J ≤ X.lat) (o : Lies (W.sites ∪ T.sites)ᶜ J) :
      𝓢.g.lengthDeficit (μ * F.κ) (T.lat • C • J) (F.own (T.lat • C • X.lat) l) ≤ s * s * μ * (F.κ * F.rank) := by
    rw [← e₁, ← e₂, ← e₂]
    exact (z.deficit_mul 𝓢.g x.1 d₄ i o l0 (mul_pos μ0 t.κ_pos).le).trans ((mul_le_mul_of_nonneg_left a.flat x.rank_pos.le).trans_eq (by simp only [F, κ_smul, Space.mul_rank]; ring))
  obtain ⟨R, r, w, σR, rel⟩ := exists_flat_relations f m l0 μ0 (mul_pos s0 s0) (by linarith) (flat le_rfl (by sites)) total
  beta_reduce at σR rel
  have σC {J} (i : J ≤ (X.toSpace • T).lat) (o : Lies W.sitesᶜ J) :
      len (C • J) R ≤ ((X.toSpace • T).share 𝓢.g (fun _ => l) J + 2 * (s * s)) * (μ * (F.κ * F.rank)) := by
    rw [← c.lenShare_mul_div_rank_eq_share 𝓢.g n.1 dW i o, eN, mul_eq_smul C, smul_comm C, toSpace_smul, ← mul_assoc W]
    exact (rel _ (by rw [smul_comm]; exact smul_le_right (eN ▸ i))).1
  have exponent (e) : F.share 𝓢.g e (T.lat • C • X.lat) = W.share 𝓢.g e C := by
    rw [← e₁, ← e₂, Space.share_mul_right z.1 x.1 d₄ _ _ (by sites) z.le.within, Space.share_mul_right c.1 t.1 d₂ _ _ (by sites)]
  have leC : C • Y ≤ C • X.lat := smul_le_right y
  have leW : C • X.lat ≤ (W • X).lat := (c.mul x.1 d₁).le
  have leT : T.lat • C • Y ≤ T.lat • C • X.lat := smul_le_right leC
  have pen : IsPencil T.sites T.lat (C • Y) R := ⟨t.countable, leT.trans_within w, t.lies, by sites⟩
  obtain ⟨S, min⟩ := pen.exists_isHallMin (T.κ * T.rank / X.κ)
  obtain ⟨R₀, i₀, w₀, o₀, share₀, len₀⟩ := keeps d₃ S (min.le.trans (leC.trans leW)) min.off R (Frame.lat_smul b.1 t d₃ ▸ r.trans m.le)
    (Frame.lat_smul b.1 t d₃ ▸ m.within.trans w)
  have le₀ : T.lat • R₀ ≤ T.lat • C • X.lat := smul_le_right (i₀.trans (min.le.trans leC))
  have le₁ : C • R₁ ≤ T.lat • C • X.lat := by rw [smul_comm]; exact smul_le_right (eN ▸ r₁.le)
  have σ₀ : 𝓢.g.lenShare (F.own (T.lat • C • X.lat) l) (T.lat • R₀) / F.rank ≤ s * (l + 5) := by
    have up := m.lenShare_div_rank_le_share_add 𝓢.g k l0.le le₀; have down := m.share_le_lenShare_div_rank_add 𝓢.g k l r
    have eq : F.share 𝓢.g (fun _ => k + l) (T.lat • R₀) = (W • X).share 𝓢.g (fun _ => k + l) R₀ := by
      rw [← mul_eq_smul, mul_comm]; exact Space.share_mul_right b.1 t.1 d₃ _ _ o₀ (i₀.trans (min.le.trans (leC.trans leW))).within
    simp only [exponent] at up down
    have : (W • X).share 𝓢.g (fun _ => k + l) R₀ ≤ s * (l + 3) := le_of_mul_le_mul_left (by linarith only [share₀, down, a.exponent, σR, small]) s0
    linarith only [up, eq, this, a.exponent, a.generates, ss]
  have ρ0 : 0 < ρ := by rw [← hρ]; positivity
  have uN : (X.toSpace • T).κ * (X.toSpace • T).rank = ρ * (X.κ * X.rank) := by simp only [← hρ, κ_smul, toSpace_smul, Space.mul_rank]; field_simp
  have uF : F.κ * F.rank = ρ * ((W • X).κ * (W • X).rank) := by simp only [F, ← hρ, κ_smul, toSpace_smul, Space.mul_rank]; field_simp
  have uC : μ * (F.κ * F.rank) = ρ * (X.κ * X.rank) * (μ * W.rank) := by rw [uF]; simp only [κ_smul, toSpace_smul, Space.mul_rank]; ring
  have u0 := mul_pos μ0 f.unit_pos
  rw [hρ] at onto min
  have inj : (1 - s) * (ρ * len (C • Y) R₀) ≤ hallLen T.sites T.lat ρ (C • Y) R := by
    have tri := len_triangle _ _ _ min.within w₀
    have s2 : 0 ≤ 1 - s := by linarith only [s1]
    replace len₀ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (f.len_nonneg ..)).trans len₀) f.unit_pos.le
    rw [← f.len_eq, uF, mul_comm S, mul_eq_smul T.lat] at len₀; rw [b.len_eq S] at tri
    linarith only [mul_le_mul_of_nonneg_left tri (mul_nonneg s2 ρ0.le), len₀, min.eq, mul_nonneg (mul_pos s0 ρ0).le (len_nonneg (C • Y) S)]
  have whole := (pen.hallLen_le_len ρ).trans ((len_mono_left leT R w).trans (rel _ le_rfl).1)
  rw [m.lenShare_self_eq_mul_rank _ l0.le, mul_div_cancel_right₀ _ f.rank_pos.ne'] at whole
  have bound : ρ * len (C • Y) R₀ ≤ 2 * (l + 1) * (μ * (F.κ * F.rank)) := by
    linarith only [inj, whole, mul_le_mul_of_nonneg_right (ss.trans s1) u0.le, mul_le_mul_of_nonneg_right s1 (mul_nonneg ρ0.le (len_nonneg (C • Y) R₀))]
  obtain ⟨R', cross, le, v, extra⟩ : ∃ R', Crossed W.sites T.sites C T.lat Y R₀ R₁ R' ∧ R ≤ R' ∧ R' ≲ R ∧ len R' R ≤ s * (l + 10) * (μ * (F.κ * F.rank)) := by
    refine ⟨T.lat • R₀ ⊔ C • R₁ ⊔ R, ⟨⟨c.countable, min.within.trans w₀, c.on_sites, Lies.compl oY d₁⟩,
      ⟨t.countable, (smul_le_right y (Lies.apart t.lies oY d.symm) (Lies.apart t.lies x.lies d.symm)).trans_within (eN ▸ r₁.within), t.lies, Lies.compl oY d.symm⟩, d₂, by simp, c.le.trans_within (by simp), o₀, Lies.compl o₁ dW,
      le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left⟩, le_sup_right, (sup_le (sup_le le₀ le₁) r).trans_within w, ?_⟩
    refine (len_sup ..).trans_le (((len_sup_le _ _ _ ((sup_le le₀ le₁).trans_within w)).trans (add_le_add (rel _ le₀).1 (σC r₁.le (Lies.compl o₁ dW)))).trans ?_)
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [σ₀, share₁, ss]) u0.le
  simp only [← uC]
  refine ⟨R₀, R₁, R', cross, bound, uN ▸ onto, ?_, fun Z i o o' => ?_, fun J i o => ?_⟩
  · linarith only [inj, pen.hallLen_le_add_kernel ρ cross.base.within, len_mono_left (inf_le_right (a := T.lat • C • Y)) R v, extra,
      mul_le_mul_of_nonneg_left bound s0.le]
  · have off : Lies (W.sites ∪ T.sites)ᶜ Z := Set.compl_union .. ▸ Lies.inter o o'
    have leZ := pen.smul_le (cross.fst.smul_le i o) (Lies.smul (Lies.compl c.on_sites d₂.symm) o')
    have low := (rel _ (leZ.trans leT)).2.trans (add_le_add (len_triangle _ R' R (leZ.trans_within cross.base.within) v) (flat (i.trans y) off))
    have σZ := z.lenShare_mul_div_rank_eq_share 𝓢.g x.1 d₄ (i.trans y) off l
    rw [e₁, e₂, e₂] at σZ; rw [σZ] at low
    linear_combination low + extra + μ * (F.κ * F.rank) * (σR + small + (l + 2) * ss)
  · exact (len_mono_right _ le ((cross.pencil.of_le i o).within.trans v)).trans
      (σC (i.trans ((mul_comm ..).trans_le (Space.mul_le_lat x.1 t.1 d y le_rfl oY t.lies))) o)

theorem hull_le_of_stable (l0 : 0 < l) (Λ0 : 0 < Λ) (ε0 : 0 < ε) : ∃ η > 0, η < 1 ∧ ∀ ⦃X T : Frame K P⦄ ⦃W C Y k μ⦄, X.Valid → T.Valid →
    Disjoint X.sites T.sites → T.Ample 𝓢 W k l μ η C → Disjoint W.sites (X.sites ∪ T.sites) → 0 < μ → Y ≤ X.lat → Lies X.sites Y →
    T.Stable 𝓢 X l η Y → T.Keeps (W • X) 𝓢.g (fun _ => k + l) (1 - √η) η → letI F := (W • X).toSpace • T
    l * F.toSample₂.hull 𝓢.g (μ / η * F.κ) ≤ (l + η) * μ * (F.κ * F.rank) → X.hull 𝓢 l Λ Y ≤ (X.toSpace • T).hull 𝓢 l Λ (Y * T.lat) + ε := by
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt ε0 (2 * Λ)
  obtain ⟨e, e0, main⟩ := exists_stable (K := K) (ι := Unit) (inv_pos.2 Λ0) (by positivity : 0 < 2 * (l + 1)) δ0
  obtain ⟨s, s0, hs⟩ := exists_pos_mul_lt (lt_min one_pos (lt_min e0 δ0)) (3 * l + 14)
  simp only [lt_min_iff] at hs
  have ls := mul_pos l0 s0
  have ss : s * s ≤ s := mul_le_of_le_one_left s0.le (by linarith)
  refine ⟨_, mul_pos s0 s0, by linarith, fun X T W C Y k μ x t d a dW μ0 y oY stable keeps total => ?_⟩
  have n := t.smul x.1 d; have := x.κ_pos; have u0 := x.unit_pos; have v0 := mul_pos μ0 a.full.rank_pos
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ > 0, T.κ * T.rank / X.κ = ρ := ⟨_, div_pos t.unit_pos x.κ_pos, rfl⟩
  have uN : (X.toSpace • T).κ * (X.toSpace • T).rank = ρ * (X.κ * X.rank) := by simp only [← hρ, κ_smul, toSpace_smul, Space.mul_rank]; field_simp
  have pos := mul_pos (mul_pos ρ0 u0) v0
  rw [Real.sqrt_mul_self s0.le] at keeps
  obtain ⟨R₀, R₁, R, cross, bound, onto, inj, low, high⟩ := exists_crossed a l0 s0 (by linarith) x t d dW μ0 y oY stable keeps hρ total
  obtain ⟨Z, i, wZ, o, o', cost⟩ := main cross ρ0 u0 v0 (le_of_mul_le_mul_left (by linarith only [bound]) ρ0)
    (onto.trans_lt (by gcongr; linarith)) (inj.trans_lt (by gcongr; linarith))
  have u : T.lat • Y ≲ᵤ (X.toSpace • T).vanish fun _ => l := .vanish (.const l) ((mul_comm ..).trans_le (Space.mul_le_lat x.1 t.1 d y le_rfl oY t.lies)).within
  have price := (mul_pos Λ0 t.κ_pos).le
  have best := 𝓢.g.isLenMinimiser (Λ * T.κ) _ _ u
  have oJ := Lies.compl (𝓢.g.lies_lenMinimiser (Λ * T.κ) n.countable (Lies.smul (Lies.inr t.lies) (Lies.inl oY)) (fun z => Lies.vanish n.lies (n.kernel_on z)) u) dW
  generalize 𝓢.g.lenMinimiser (Λ * T.κ) (T.lat • Y) _ = J at best oJ
  replace high := (cross.pencil.hallLen_le (Λ⁻¹ * (μ * W.rank)) best.le best.within oJ).trans (add_le_add le_rfl (high J best.le oJ))
  have key : Λ⁻¹ * X.len Y Z + X.share 𝓢.g (fun _ => l) Z ≤ Λ⁻¹ * (X.toSpace • T).len (T.lat • Y) J + (X.toSpace • T).share 𝓢.g (fun _ => l) J + 2 * δ := by
    rw [x.len_eq Y] at cost; rw [n.len_eq, uN] at high
    refine le_of_mul_le_mul_right ?_ pos
    linarith only [high, low Z i o o', cost, mul_le_mul_of_nonneg_right (by linarith only [hs.2.2, ls, ss] : s * (2 * l + 12) + 2 * (s * s) ≤ δ) pos.le]
  calc X.hull 𝓢 l Λ Y ≤ X.len Y Z + Λ * X.share 𝓢.g (fun _ => l) Z := (div_le_iff₀ x.unit_pos).2 <|
        (𝓢.g.lenHull_le _ _ i wZ (.vanish (.const l) y.within)).trans_eq (by rw [x.len_eq, x.lenShare_eq]; ring)
    _ ≤ (X.toSpace • T).len (T.lat • Y) J + Λ * (X.toSpace • T).share 𝓢.g (fun _ => l) J + ε := by
      have := mul_le_mul_of_nonneg_left key Λ0.le; simp only [mul_add, mul_inv_cancel_left₀ Λ0.ne'] at this; linarith only [this, hδ]
    _ = _ := by
      rw [add_left_inj, Frame.hull, mul_comm Y, eq_div_iff n.unit_pos.ne']
      exact .trans (by rw [n.len_eq, n.lenShare_eq, κ_smul]; ring) best.eq

end RankTwoForms.Heights.Complete
