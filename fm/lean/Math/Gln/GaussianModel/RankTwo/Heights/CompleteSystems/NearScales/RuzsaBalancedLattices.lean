import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.RuzsaMinimiser
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.HarmonicMean

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {ε η η' μ μ' : ℝ}

def Samp.AtMost (X : Samp K P) (w : Weight P) (η μ : ℝ) : Prop := X.hull w (μ / η) ≤ (1 + η) * (μ * w X.rank)

theorem Samp.AtMost.hull_le {X : Samp K P} {Λ} (h : X.AtMost w η μ) (l : Λ ≤ μ / η) (p : 0 ≤ Λ := by positivity) : X.hull w Λ ≤ (1 + η) * (μ * w X.rank) :=
  (w.hull_mono_left _ l le_rfl).trans h

theorem Samp.AtMost.mono {X : Samp K P} (h : X.AtMost w η μ) (l : η ≤ η') (e : 0 < η := by positivity) (p : 0 ≤ μ := by positivity) : X.AtMost w η' μ :=
  have := e.trans_le l
  have : 0 ≤ w X.rank := w.share_nonneg ..
  (h.hull_le (by gcongr)).trans (by gcongr)

namespace Heights.Complete.Near
variable (w) [w.IsMean]

theorem lenHull_le {N D : Space K P} {M Y θ} (n : N.Valid) (d : D.Valid) (o : Disjoint D.sites N.sites) (h : (N.toSample₂ * D.toSample₂).AtMost w η μ) (i : Y ≤ M)
    (v : M ≲ N.lat) (t : 0 < θ) (l : 0 ≤ μ / η) (off : Lies D.sitesᶜ (Y.prod M) := by sites) :
    w.lenHull (μ / η) (D.lat * Y) (van (D * N) (D.lat * M) θ) ≤ θ * ((1 + η) * (μ * (D.rank * N.rank))) := by
  have := d.lies
  rw [mul_comm, ← Space.toSample_mul d n o] at h
  grw [lenHull_le_hull w (d.mul n o) (mul_le_mul_of_apart (le_refl D.lat) i) (mul_within n d o v (by sites)) t l, h.hull_le le_rfl]
  simp [(d.mul n o).rank_toSample]

theorem lenHull_le_at {N D : Space K P} {θ} (n : N.Valid) (d : D.Valid) (o : Disjoint D.sites N.sites) (t : 0 < θ)
    (h : (N.toSample₂ * D.toSample₂).hullAt w θ (μ / η) ≤ (1 + η) * (μ * w (N.toSample₂ * D.toSample₂).rank)) :
    w.lenHull (μ / η) (D.lat * N.lat) (van (D * N) (D.lat * N.lat) θ) ≤ θ * ((1 + η) * (μ * (D.rank * N.rank))) := by
  have := (d.mul n o).hasLim
  rw [mul_comm N.toSample₂, ← Space.toSample_mul d n o, (d.mul n o).rank_toSample, Space.toSample₂, Samp.hullAt_sampled, Weight.hullAt, div_le_iff₀' t] at h
  exact Space.lat_mul d n o ▸ h.trans (by simp)

theorem balancedAt_iff {N : Space K P} {θ} (n : N.Valid) (t : 0 < θ) :
    N.toSample₂.BalancedAt w θ η μ ↔ (1 - η) * (μ * (θ * N.rank)) ≤ w.lenHull μ N.lat (van N N.lat θ) := by
  rw [n.balancedAt_iff, Weight.lengthDeficit, n.lenShare_eq, n.share_self w fun _ => t.le, Weight.const, Weight.IsMean.mass_eq]
  constructor <;> intro <;> linarith

variable (K)

theorem ruzsa_lattice (e : 0 < ε) : ∃ η > 0, ∀ {N D B : Space K P} {M Y} {θ α β δ : ℝ}, 0 < θ → 0 < α → 0 < β → 0 < δ → N.Valid → D.Valid → B.Valid →
    Disjoint D.sites N.sites → Disjoint B.sites D.sites → Disjoint B.sites N.sites → Y ≤ M → M ≲ N.lat → Lies (B.sites ∪ D.sites)ᶜ (Y.prod M) →
    (1 - η) * (α * (θ * N.rank)) ≤ w.lenHull α Y (van N M θ) → (B.toSample₂ * D.toSample₂).BalancedAt w θ η (β * δ / α) →
    w.lenHull (β / η) (B.lat * Y) (van (B * N) (B.lat * M) θ) ≤ θ * ((1 + η) * (β * (B.rank * N.rank))) →
    w.lenHull (δ / η) (D.lat * Y) (van (D * N) (D.lat * M) θ) ≤ θ * ((1 + η) * (δ * (D.rank * N.rank))) →
    (1 - ε) * (δ * (θ * (D * N).rank)) ≤ w.lenHull δ (D.lat * Y) (van (D * N) (D.lat * M) θ) := by
  obtain ⟨γ, g0, main⟩ := exists_slopes e
  obtain ⟨η, h0, h1, hg⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ γ / 3 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨η, h0, fun {N D B M Y θ α β δ} t a0 b0 d0 n d b o bd bn i v off low flat cost high => ?_⟩
  obtain ⟨T, sub, c, on⟩ := Lies.exists_countable off
  have lb := b.lies; have ld := d.lies; have rn := n.rank_pos; have rd := d.rank_pos; have rb := b.rank_pos
  rw [← Space.toSample_mul b d bd, (b.mul d bd).balancedAt_iff] at flat
  have ib : B.lat * Y ≤ B.lat * M := mul_le_mul_of_apart le_rfl i
  have id : D.lat * Y ≤ D.lat * M := mul_le_mul_of_apart le_rfl i
  obtain ⟨J, min, j⟩ : ∃ J, w.IsLenMinimiser (β / η) (B.lat * Y) (van (B * N) (B.lat * M) θ) J ∧ Lies D.sitesᶜ J := by
    refine ⟨_, w.isLenMinimiser _ _ _, Lies.mono (w.lies_lenMinimiser _ (c.union (b.countable.union n.countable)) (by sites) fun z => ?_) (by sites)⟩
    exact Lies.vanish (by sites) (On.inr ((b.mul n bn).kernel_on z))
  rw [← min.eq] at cost
  simp only [Space.mul_rank] at flat ⊢
  have lo := min.le
  have share : w.lenShare (van (B * N) (B.lat * M) θ) J ≤ 2 * η * (θ * (B.rank * N.rank)) := by
    refine le_of_mul_le_mul_left (((le_add_of_nonneg_left (len_nonneg ..)).trans cost).trans ?_) (div_pos b0 h0)
    field_simp; linarith
  replace cost := (le_add_of_nonneg_right (mul_nonneg (by positivity) (w.lenShare_nonneg _ _))).trans cost
  have p : IsPencil B.sites B.lat Y J := { countable := b.countable, within := min.within }
  rw [← le_div_iff₀ (by positivity)]
  refine (main (h := fun u => w.lenHull (u * δ) (D.lat * Y) (van (D * N) (D.lat * M) θ) / (δ * (θ * (D.rank * N.rank))))
    (G := fun u => hallLen B.sites B.lat (u * (β * B.rank / α)) Y J / (β * (θ * (B.rank * N.rank)))) (fun u u0 => ?_) fun u ⟨u0, u1⟩ => ?_).trans (by simp)
  · obtain ⟨Z, h⟩ := p.exists_isHallMin (u⁻¹ * (β * B.rank / α))
    have z : Lies D.sitesᶜ Z := h.lies (by sites) (by sites)
    have k := h.le.trans i
    refine ⟨w.lenShare (van N M θ) Z / (θ * N.rank), ⟨div_nonneg (w.lenShare_nonneg _ _) (by positivity),
      div_le_one_of_le₀ (lenShare_le w n k v t.le) (by positivity)⟩, fun x ⟨x0, l⟩ => ?_, fun x ⟨x0, l⟩ => ?_⟩
    · have deficit := lengthDeficit_le w n d o (Λ := β * δ / α) b bd bn h i v (lo.trans ib) (by sites) (by sites) j t (by positivity) (by positivity)
      grw [share, flat, show β * δ / α * B.rank / (u⁻¹ * (β * B.rank / α)) = u * δ by field_simp] at deficit
      have slope := w.lenHull_add_le_of_le (mul_le_mul_of_nonneg_right l d0.le) (mul_le_mul_of_apart (le_refl D.lat) h.le) (van (D * N) (D.lat * M) θ)
      grw [(le_div_iff₀' (by positivity)).2 deficit, lenShare_mul w n d o θ k.within, hg] at slope
      dsimp only; grw [le_sub_iff_add_le.2 slope]; apply le_of_eq; field_simp; ring
    · have long := sub_le_iff_le_add.2 (low.trans (w.lenHull_le α _ h.le h.within))
      have slope : hallLen B.sites B.lat (x * (β * B.rank / α)) Y J ≤ hallLen B.sites B.lat (u⁻¹ * (β * B.rank / α)) Y J -
          (u⁻¹ - x) * (β * B.rank / α) * len Y Z := by linear_combination p.hallLen_le (x * (β * B.rank / α)) h.le h.within h.off + h.eq
      have := sub_nonneg.2 l
      dsimp only; grw [slope, ← long, ← show η * (u⁻¹ - x) ≤ γ * u⁻¹ by gcongr <;> linarith]
      generalize u⁻¹ = y; apply le_of_eq; field_simp; ring
  have le : η ≤ γ := by linarith
  refine ⟨⟨div_nonneg (w.lenHull_nonneg _ _) (by positivity), ?_⟩, div_nonneg (p.hallLen_nonneg _) (by positivity), ?_⟩ <;> rw [div_le_iff₀ (by positivity)]
  · grw [w.lenHull_mono (show u * δ ≤ δ / η by grw [u1, ← le, inv_mul_eq_div]) (le_refl (D.lat * Y)) fun z => le_refl (van (D * N) (D.lat * M) θ z), high, ← le]
    apply le_of_eq; ring
  · grw [p.hallLen_le_len _, ← mul_eq_smul, cost, le]; apply le_of_eq; ring

theorem ruzsa_at (e : 0 < ε) : ∃ η > 0, ∀ {A B D : Samp K P} {θ α β δ a b d : ℝ}, 0 < θ → 0 < α → 0 < β → 0 < δ → 0 < a → 0 < b → 0 < d →
    (∀ z, A.rank z = a) → (∀ z, B.rank z = b) → (∀ z, D.rank z = d) → A.BalancedAt w θ η α → (B * D).BalancedAt w θ η (β * δ / α) →
    (A * B).hullAt w θ (β / η) ≤ (1 + η) * (β * w (A * B).rank) → (A * D).hullAt w θ (δ / η) ≤ (1 + η) * (δ * w (A * D).rank) → (A * D).BalancedAt w θ ε δ := by
  refine (ruzsa_lattice K w e).imp fun η ⟨h0, H⟩ => ⟨h0, fun {A B D θ α β δ a b d} t a0 b0 d0 pa pb pd ra rb rd low flat few high => ?_⟩
  obtain ⟨N, n, -, rfl, rfl⟩ := Space.exists_off ra pa countable_empty
  obtain ⟨D, d, o, rfl, rfl⟩ := Space.exists_off rd pd n.countable
  obtain ⟨B, b, fresh, rfl, rfl⟩ := Space.exists_off rb pb (d.countable.union n.countable)
  obtain ⟨bd, bn⟩ := disjoint_union_right.1 fresh.symm
  specialize @H N D B N.lat N.lat θ α β δ t a0 b0 d0 n d b o.symm bd bn le_rfl .rfl
  rw [mul_comm, ← Space.toSample_mul d n o.symm, balancedAt_iff w (d.mul n o.symm) t, Space.lat_mul d n o.symm]
  have l := Lies.compl n.lies (disjoint_union_left.2 ⟨bn, o.symm⟩)
  exact H (Class.prod _ l l) ((balancedAt_iff w n t).1 low) flat (lenHull_le_at w n b bn t few) (lenHull_le_at w n d o.symm t high)

theorem ruzsa (e : 0 < ε) : ∃ η > 0, ∀ {A B D : Samp K P} {θ α β δ a b d : ℝ}, 0 < θ → 0 < α → 0 < β → 0 < δ → 0 < a → 0 < b → 0 < d →
    (∀ z, A.rank z = a) → (∀ z, B.rank z = b) → (∀ z, D.rank z = d) → A.BalancedAt w θ η α → (B * D).BalancedAt w θ η (β * δ / α) →
    (A * B).AtMost w η β → (A * D).AtMost w η δ → (A * D).BalancedAt w θ ε δ :=
  (ruzsa_at K w e).imp fun η ⟨h0, H⟩ => ⟨h0, fun {_ _ _ θ _ β δ _ _ _} t a0 b0 d0 pa pb pd ra rb rd low flat few high =>
    H t a0 b0 d0 pa pb pd ra rb rd low flat ((Samp.hullAt_le_hull _ w θ (β / η)).trans few) ((Samp.hullAt_le_hull _ w θ (δ / η)).trans high)⟩

theorem ruzsa_sub (e : 0 < ε) : ∃ η > 0, ∀ {N D : Space K P} {B : Samp K P} {C} {θ α β δ r k : ℝ}, 0 < θ → 0 < α → 0 < β → 0 < δ → 0 < r →
    N.Valid → D.Valid → Disjoint D.sites N.sites → (∀ z, B.rank z = r) → C ≤ N.lat → Lies D.sitesᶜ C → N.share w (fun _ => k) C ≤ η * θ →
    (1 - η) * (α * (θ * N.rank)) ≤ w.lenHull α C (N.vanish fun _ => k + θ) → (B * D.toSample₂).BalancedAt w θ η (β * δ / α) → (N.toSample₂ * B).AtMost w η β →
    (N.toSample₂ * D.toSample₂).AtMost w η δ → (1 - ε) * (δ * (θ * (D * N).rank)) ≤ w.lenHull δ (D.lat * C) ((D * N).vanish fun _ => k + θ) := by
  obtain ⟨η, h0, H⟩ := ruzsa_lattice K w e
  refine ⟨η / 2, by positivity, fun {N D B C θ α β δ r k} t a0 b0 d0 r0 n d o rank i off share low flat few high => ?_⟩
  obtain ⟨T, c, on⟩ := exists_lies C
  obtain ⟨B, b, fresh, rfl, rfl⟩ := Space.exists_off rank r0 (c.union (d.countable.union n.countable))
  obtain ⟨bd, bn⟩ := disjoint_union_right.1 (disjoint_union_right.1 fresh.symm).2
  specialize @H N D B (C ⊔ twist k N.lat) C θ α β δ t a0 b0 d0 n d b o bd bn le_sup_left
  have ln := n.lies; have ld := d.lies; have le := half_le_self h0.le; have rn := n.rank_pos
  have up := (mul_le_mul_of_apart (le_refl D.lat) i).trans (Space.lat_mul d n o).ge
  have v : C ⊔ twist k N.lat ≲ N.lat := by within
  refine (H v (by sites) ?_ (flat.mono le_rfl le) (lenHull_le w n b bn (few.mono le) le_sup_left v t (by positivity))
    (lenHull_le w n d o (high.mono le) le_sup_left v t (by positivity))).trans
    (w.lenHull_mono (C := (D * N).vanish fun _ => k + θ) (le_refl δ) (le_refl (D.lat * C)) fun z => sup_le_sup_right ?_ _)
  · have quot := w.lenHull_le_quot_add α C (twist θ C) (N.vanish fun _ => k + θ)
    have e := w.lenShare_twist θ (N.vanish fun _ => k) C
    simp only [twist_vanish] at e
    rw [e, n.lenShare_eq, show (fun z => N.vanish (fun _ => k + θ) z ⊔ twist θ C) = van N (C ⊔ twist k N.lat) θ by
      ext z : 1; simp only [vanish, Hom.map_sup, twist_twist, add_comm k]; ac_rfl] at quot
    linear_combination low + quot + α * N.rank * share
  · rw [add_comm, ← twist_twist, Space.lat_mul d n o, ← mul_twist]; exact (twist θ).mono (mul_le_mul_of_apart (le_refl D.lat) (le_sup_right : _ ≤ C ⊔ twist k N.lat))

end Heights.Complete.Near
end RankTwoForms
