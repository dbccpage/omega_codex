import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.LatticeIntersectionEstimates

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Diagonal Compare Submodule
open Set (Icc)
open scoped ENNReal NNReal
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {H : (convex P).Convex}

structure Grid (n : ℕ) where
  𝓢 : Finset ℝ
  (θ ξ : ℝ)
  (δ η : ℝ≥0)
  pos : 0 < θ
  small : θ ≤ 1 / 100 ∧ 10 * θ ≤ ξ
  le : δ ≤ η
  mem : ∀ t ∈ 𝓢, t ∈ Icc (1 / 8 : ℝ) (n + 1)
  mesh : ∀ t ≥ (1 / 8 : ℝ), t + θ ≤ n + 1 → ∃ a ∈ 𝓢, a ∈ Icc t (t + θ)

variable (g : Grid n) {A : Native X} (G : Lattice H A.y) (N : Bool → Lattice H A.y) (Φ : ℝ → ℝ → A.Sub) (p υ : Deg H) (u : ℝ → X.self.Fnˣ) (B : ℝ≥0)

structure IsWide : Prop where
  pos : 0 ≤ p.1
  finite (a : Deg H) : 𝔤 (G.row a) ⊥ ≠ ∞
  le (k : Bool) : N k ≤ G
  jump : ∀ t ∈ Icc (1 / 8 : ℝ) (2 * n + 2), 𝔤 (G.row ((t + 5 * g.θ) • p)) (G.row ((t - 5 * g.θ) • p)) ≤ g.δ
  dense ⦃a b : ℝ⦄ : 1 / 8 ≤ a → b ∈ Icc a (a + g.ξ) → b ≤ n + 1 →
    𝔤 (G.row (b • p)) (G.row (a • p) ⊔ (N false).row (b • p)) ≤ g.η ∧ 𝔤 (G.row (a • p) ⊓ (N false).row (b • p)) ((N false).row (a • p)) ≤ g.η
  bounded : 𝔤 (G.row ((2 * n + 3 : ℝ) • p)) ⊥ ≤ B
  ties : ∀ t ∈ g.𝓢, Compare.IsNearIsoToQuotients (G.row (t • p + t • υ)) (Φ t t) (N · |>.row (t • p + t • υ)) g.η
  full : ∀ t ∈ g.𝓢, ∀ b ∈ g.𝓢, A.Full (Φ t b) ∧ 𝔤 (Φ t b) ⊥ ≤ B

def HaveOrders : Prop := ∀ t ∈ g.𝓢, HasOrder (g.θ • p) (t • υ) (u t) ∧ HasOrder (g.θ • p) (-(t • υ)) (u t)⁻¹

def flat (t b : ℝ) : A.Sub := (Φ t b).map (A.y ↑(u t)⁻¹) ⊓ G.row ((t + b) • p)

namespace IsWide
variable {g G N Φ p υ u B} (h : IsWide g G N Φ p υ B) {t r a b : ℝ} {S : Lattice H A.y} {J : ℝ≥0∞}
include h

theorem mono (S : Lattice H A.y) (le : a ≤ b) : S.row (a • p) ≤ S.row (b • p) := row_mono S (smul_le_smul_of_nonneg_right le h.pos)

theorem ne_top (le : S ≤ G) (a) : 𝔤 (S.row a) ⊥ ≠ ∞ := ne_top_of_le_ne_top (h.finite a) ((𝔤).mono_left (le a))

theorem jump_iff (le : S ≤ G) (l : a ≤ b) : 𝔤 (S.row (b • p)) (S.row (a • p)) ≤ J ↔ 𝔤 (S.row (b • p)) ⊥ ≤ 𝔤 (S.row (a • p)) ⊥ + J := by
  rw [← (𝔤).add_of_le (h.mono S l) bot_le, add_comm, ENNReal.add_le_add_iff_left (h.ne_top le _)]

theorem jump_top (m : t ∈ Icc (1 / 8 : ℝ) (2 * n + 2)) : 𝔤 (G.row ((t + 2 * g.θ) • p)) (G.row ((t - 2 * g.θ) • p)) ≤ g.δ :=
  ((𝔤).mono (h.mono G (by linarith [g.pos])) (h.mono G (by linarith [g.pos]))).trans (h.jump t m)

variable (o : HaveOrders g p υ u)
include o

theorem near (le : S ≤ G) (m : t ∈ g.𝓢) (jump : 𝔤 (S.row ((a + 2 * g.θ) • p)) (S.row ((a - 2 * g.θ) • p)) ≤ J) :
    letI U := (S.row (a • p + t • υ)).map (A.y ↑(u t)⁻¹); 𝔤 U (S.row (a • p)) ≤ J ∧ 𝔤 (S.row (a • p)) U ≤ J := (o t m).1.near S (o t m).2 (h.ne_top le) <| by
  have := g.pos
  rw [← add_smul, ← add_smul, show a • p - g.θ • p = (a - g.θ) • p by module, ← h.jump_iff le (by linarith)]
  exact ((𝔤).mono (h.mono S (by linarith)) (h.mono S (by linarith))).trans jump

theorem steady (m : t ∈ Icc (1 / 4 : ℝ) n) (k) : 𝔤 ((N k).row ((t + 2 * g.θ) • p)) ((N k).row ((t - 2 * g.θ) • p)) ≤ 6 * g.η := by
  have := g.pos; obtain ⟨⟨low, high⟩, small, step⟩ := And.intro m g.small
  obtain ⟨a, ma, a₁, a₂⟩ := g.mesh (t - 4 * g.θ) (by linarith) (by linarith)
  obtain ⟨b, mb, b₁, b₂⟩ := g.mesh (t + 3 * g.θ) (by linarith) (by linarith)
  have true := (h.jump_iff (h.le false) (by linarith)).1 <| gauge_step (((𝔤).mono_left (h.le _ _)).trans ((h.jump t ⟨by linarith, by linarith⟩).trans (ENNReal.coe_le_coe.2 g.le)))
    (le_sup_of_le_left (inf_comm ..).le) (h.dense (by linarith) ⟨by linarith, by linarith⟩ (by linarith)).2
  have trade {c x y} (m : c ∈ g.𝓢) (k j) (l : x + g.θ ≤ c) (r : c + g.θ ≤ y) : 𝔤 ((N k).row (x • p)) ⊥ ≤ 𝔤 ((N j).row (y • p)) ⊥ + 2 * g.η :=
    (((𝔤).mono_left (h.mono _ (le_sub_iff_add_le.2 l))).trans ((o c m).1.len_le _)).trans ((length_le_add_of_ties (h.ties c m) (h.le · _) (h.finite _) k j).trans
      (add_le_add (((o c m).2.len_le _ (b := (c + g.θ) • p)).trans ((𝔤).mono_left (h.mono _ r))) le_rfl))
  rw [h.jump_iff (h.le k) (by linarith)]
  grw [trade (y := t + 5 * g.θ) mb k false (by linarith) (by linarith), true, trade (x := t - 5 * g.θ) (y := t - 2 * g.θ) ma false k (by linarith) (by linarith)]
  exact le_of_eq (by ring)

theorem tied (m : t ∈ Icc (1 / 4 : ℝ) n) (i : t ∈ g.𝓢) : Compare.IsNearIsoToQuotients (G.row (t • p)) (flat G Φ p u t t) (N · |>.row (t • p)) (25 * g.η) := by
  have top := h.near o le_rfl i (J := 6 * g.η) ((h.jump_top (t := t) ⟨by linarith [m.1], by linarith [m.1, m.2]⟩).trans
    ((ENNReal.coe_le_coe.2 g.le).trans (le_mul_of_one_le_left' (by norm_num))))
  refine (((h.ties t i).map (injective_unit A.y (u t)⁻¹)).near top ⟨?_, ((𝔤).eq_zero inf_le_left).trans_le bot_le⟩ fun k => h.near o (h.le k) i (h.steady o m k)).mono (le_of_eq (by ring))
  refine ((𝔤).inf_inf ..).trans ?_
  rw [Gauge.self, zero_add]; exact ((𝔤).anti_right (h.mono G (by linarith [m.1]))).trans top.1

theorem takes {s w ε} (mt : t ∈ g.𝓢) (mb : b ∈ g.𝓢) (old : Compare.Within A ε g.δ ((Φ r b).map (A.y (u t * s * ↑(u r)⁻¹))) (Φ t b))
    (keeps : 𝔤 ((G.row ((r + b) • p)).map (A.y s)) (G.row ((t + b + g.θ) • p) ⊔ (A.y w).range) ≤ g.δ) (cheap : .ofReal (ε + ‖w‖) * (B + B : ℝ≥0∞) ≤ g.δ) :
    𝔤 ((flat G Φ p u r b).map (A.y s)) (flat G Φ p u t b ⊔ (A.y w).range) ≤ 5 * g.δ := by
  have := g.pos
  have mem : t + b ∈ Icc (1 / 8 : ℝ) (2 * n + 2) := ⟨by linarith [(g.mem t mt).1, (g.mem b mb).1], by linarith [(g.mem t mt).2, (g.mem b mb).2]⟩
  obtain ⟨v, small, old⟩ := old
  obtain ⟨c, first, second, norm⟩ := exists_dvd_both v (u t * w)
  have inj := injective_unit A.y (u t)
  have back (U : A.Sub) := map_unit (y := A.y) U (u t)⁻¹
  simp only [inv_inv] at back
  let Λ := Φ t b ⊔ G.row ((t + b) • p + t • υ)
  have short : 𝔤 Λ ⊥ ≤ B + B := ((𝔤).sup_le_add ..).trans (add_le_add (h.full t mt b mb).2
    ((((o t mt).2.len_le G (b := (t + b + g.θ) • p)).trans ((𝔤).mono_left (h.mono G (by linarith [mem.2, g.small.1])))).trans h.bounded))
  have full : A.Full Λ := fun c => sup_le (((h.full t mt b mb).1 c).trans (comap_mono le_sup_left)) ((row_full G _ c).trans (comap_mono le_sup_right))
  rw [← (𝔤).map_eq inj, Submodule.map_sup, flat, flat, Submodule.map_inf _ inj, back]
  refine ((gauge_trade _ _ _ _ Λ (A.y v).range _).trans (add_le_add (b := (g.δ + g.δ : ℝ≥0∞)) ?_ (add_le_add (le_trans ((𝔤).mono_left ?_) old)
    (add_le_add (add_le_add (d := (g.δ : ℝ≥0∞)) ((𝔤).eq_zero le_sup_left).le ?_) (le_trans ?_ cheap))))).trans_eq (by ring)
  · rw [← Submodule.map_sup, (𝔤).map_eq inj]
    refine ((𝔤).triangle ..).trans (add_le_add (((𝔤).mono_left (map_mono inf_le_right)).trans keeps) ?_)
    grw [Gauge.sup_sup, Gauge.self, add_zero]; exact ((𝔤).mono (h.mono G (by linarith)) (h.mono G (by linarith))).trans (h.jump_top mem)
  · rw [map_map]; exact (map_mono inf_le_left).trans (map_map (y := A.y) ..).le
  · exact ((𝔤).anti_right ((back _).trans_le le_sup_right)).trans (((𝔤).map_le ..).trans (h.near o le_rfl mt (h.jump_top mem)).2)
  rw [← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← map_mul]
  grw [sup_le (range_le_of_dvd A.y first) (range_le_of_dvd A.y second), gauge_share X.self.C _ A.y full (ne_top_of_le_ne_top (by simp) short), short, ← ofReal_norm, norm, small,
    OpField.rank_mul_le_right]

theorem isDense (one : ∀ a ∈ g.𝓢, ∀ b ∈ g.𝓢, a ≤ b → 𝔤 (flat G Φ p u a a) (flat G Φ p u b b) ≤ 6 * g.η) (ma : a ∈ g.𝓢) (mb : b ∈ g.𝓢) (low : 1 / 4 ≤ a) (high : b ≤ n)
    (m : t ∈ Icc a b) (step : b ≤ a + g.ξ) (k) :
    𝔤 (G.row (t • p)) (G.row (a • p) ⊔ (N k).row (t • p)) ≤ 83 * g.η ∧ 𝔤 (G.row (t • p) ⊓ (N k).row (b • p)) ((N k).row (t • p)) ≤ 83 * g.η := by
  have := g.pos; have := g.small.1; obtain ⟨m₁, m₂⟩ := m
  obtain ⟨c, mc, c₀, c₁, c₂⟩ : ∃ c ∈ g.𝓢, a ≤ c ∧ t - g.θ ≤ c ∧ c ≤ t := by
    obtain ⟨c, mc, c₁, c₂⟩ := g.mesh (t - g.θ) (by linarith) (by linarith)
    obtain l | l := le_total a c; exacts [⟨c, mc, l, c₁, by linarith⟩, ⟨a, ma, le_rfl, c₁.trans l, m₁⟩]
  have key {x y} (mx : x ∈ g.𝓢) (my : y ∈ g.𝓢) (p₁ : a ≤ x) (p₂ : x ≤ y) (p₃ : y ≤ b) :
      𝔤 (G.row (y • p)) (G.row (x • p) ⊔ (N k).row (y • p)) ≤ 82 * g.η ∧ 𝔤 (G.row (x • p) ⊓ (N k).row (y • p)) ((N k).row (x • p)) ≤ 82 * g.η := by
    obtain ⟨u, v⟩ := h.dense (a := x) (b := y) (by linarith) ⟨p₂, by linarith⟩ (by linarith)
    refine (coker_ker_le_of_ties (h.tied o ⟨by linarith, by linarith⟩ mx) (h.tied o ⟨by linarith, by linarith⟩ my) (one x mx y my p₂) k false (h.mono _ p₂)).imp (·.trans ?_) (·.trans ?_)
    · grw [u, (𝔤).eq_zero (h.mono _ p₂)]; exact le_of_eq (by ring)
    grw [v]; exact le_of_eq (by ring)
  have jump : 𝔤 (G.row (t • p)) (G.row (c • p)) ≤ g.η := (((𝔤).mono (h.mono G (by linarith)) (h.mono G (by linarith))).trans
    (h.jump_top (t := t) ⟨by linarith, by linarith⟩)).trans (ENNReal.coe_le_coe.2 g.le)
  exact ⟨(gauge_step jump (le_sup_of_le_left inf_le_right) (((𝔤).anti_right (sup_le_sup_left (h.mono _ c₂) _)).trans (key ma mc le_rfl c₀ (c₂.trans m₂)).1)).trans_eq (by ring),
    (gauge_step (((𝔤).mono_left inf_le_left).trans jump) (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (((𝔤).anti_right (h.mono _ c₂)).trans (key mc mb c₀ (c₂.trans m₂) le_rfl).2)).trans_eq (by ring)⟩

end IsWide
end FormsAsCovers.Summit.Robustness.Join
