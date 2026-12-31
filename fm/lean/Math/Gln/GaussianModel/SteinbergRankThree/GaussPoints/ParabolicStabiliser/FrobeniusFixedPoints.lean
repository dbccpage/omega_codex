import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Levi
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Jordan
import Gln.GaussianModel.SteinbergRankThree.Shimura.Points

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open Filter Topology GaussianFoundations.Motives

variable [Datum] {p : ℕ} [Fact p.Prime] {s : Split ℚ_[p]} {ι : Qbar →+* PadicAlgCl p} {W W' : Set G} {c c' : ℝ} {n : ℕ}

def Many (W : Set G) (c : ℝ) (Y : Set CMPoint) : Prop :=
  ∃ t : Finset CMPoint, ↑t ⊆ Y ∧ (t : Set CMPoint).Pairwise (fun y y' => ∀ g ∈ W, G.toGt g • y ≠ y') ∧ c ≤ t.card

namespace Many
variable {Y Y' Y'' : Set CMPoint}

theorem mono (h : Many W c Y) (l : Y ⊆ Y') (w : W' ⊆ W := by rfl) (d : c' ≤ c := by rfl) : Many W' c' Y' :=
  h.imp fun _ h => ⟨h.1.trans l, h.2.1.imp fun _ _ k g m => k g (w m), d.trans h.2.2⟩

theorem split (h : Many W c Y) (l : Y ⊆ Y' ∪ Y'') : Many W (c / 2) Y' ∨ Many W (c / 2) Y'' := by
  classical
  obtain ⟨t, a, b, d⟩ := h
  rw [← t.card_filter_add_card_filter_not (· ∈ Y'), Nat.cast_add, ← add_halves c] at d
  refine (le_or_le_of_add_le_add d).imp (⟨_, fun y m => (Finset.mem_filter.1 m).2, b.mono (Finset.filter_subset ..), ·⟩)
    (⟨_, fun y m => ?_, b.mono (Finset.filter_subset ..), ·⟩)
  exact (l (a (Finset.mem_filter.1 m).1)).resolve_left (Finset.mem_filter.1 m).2

theorem nonempty (h : Many W c Y) (pos : 0 < c) : Y.Nonempty :=
  let ⟨_, a, _, d⟩ := h; Set.Nonempty.mono a (Finset.card_pos.1 (Nat.cast_pos.1 (pos.trans_le d)))

theorem smul (h : Many W c Y) (g : G) : Many ((g⁻¹ * · * g) ⁻¹' W) c ((G.toGt g • ·) '' Y) := by
  obtain ⟨t, a, b, d⟩ := h
  refine ⟨t.map ⟨_, MulAction.injective (G.toGt g)⟩, ?_, ?_, by simpa⟩ <;> rw [Finset.coe_map]
  · exact Set.image_mono a
  · rintro _ ⟨y, m, rfl⟩ _ ⟨y', m', rfl⟩ n u w e
    refine b m m' (fun e => n (e ▸ rfl)) _ w ?_
    simpa [mul_smul, inv_smul_eq_iff] using e

end Many

theorem exists_card_le {D : Set G} (d : IsCompact D) (w : W ∈ 𝓝 1) :
    ∃ R > (0 : ℝ), ∀ (t : Finset CMPoint) (c), Many W c {y | ∃ b ∈ t, ∃ h ∈ D, G.toGt h • b = y} → c ≤ t.card * R := by
  obtain ⟨U, u, div⟩ := exists_nhds_split_inv w
  obtain ⟨r, -, sub⟩ := d.elim_nhds_subcover (fun g => (· / g) ⁻¹' U) fun g _ => (continuous_id.div' continuous_const).tendsto' g 1 (div_self' g) u
  refine ⟨r.card + 1, by positivity, fun t c ⟨Y, mem, apart, card⟩ => ?_⟩
  suffices Y.card ≤ (t ×ˢ r).card by grw [card, this]; simp [mul_add]
  refine Finset.card_le_card_of_forall_subsingleton (fun y (b : CMPoint × G) => ∃ h, h / b.2 ∈ U ∧ G.toGt h • b.1 = y) (fun y m => ?_) ?_
  · obtain ⟨b, m, h, k, e⟩ := mem m
    obtain ⟨g, m', l⟩ := Set.mem_iUnion₂.1 (sub k)
    exact ⟨(b, g), Finset.mk_mem_product m m', h, l, e⟩
  · rintro b - _ ⟨m, h, k, rfl⟩ _ ⟨m', h', k', rfl⟩
    exact apart.eq m m' fun n => n _ (div _ k' _ k) (by rw [← mul_smul, ← map_mul, div_div_div_cancel_right, div_mul_cancel])

theorem exists_sparse {D : Set G} (d : IsCompact D) (w : W ∈ 𝓝 1) : ∃ c > 0, ∀ r Y, Many W r Y → Many D (c * r) Y := by
  classical
  obtain ⟨R, pos, few⟩ := exists_card_le ((d.union d.inv).insert 1) w
  refine ⟨R⁻¹, inv_pos.2 pos, fun r Y ⟨t, sub, apart, card⟩ => ?_⟩
  obtain ⟨u, mem, max⟩ := (t.powerset.filter fun u : Finset CMPoint => (u : Set CMPoint).Pairwise fun y y' => ∀ g ∈ D, G.toGt g • y ≠ y').exists_maximal
    ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at mem max
  refine ⟨u, fun _ m => sub (mem.1 m), mem.2, (inv_mul_le_iff₀' pos).2 (few u r ⟨t, fun y m => by_contra fun n => ?_, apart, card⟩)⟩
  refine n ⟨y, max ⟨Finset.insert_subset m mem.1, ?_⟩ (u.subset_insert y) (u.mem_insert_self y), 1, .inl rfl, by simp⟩
  rw [Finset.coe_insert]
  exact mem.2.insert fun b k _ => ⟨fun g l e => n ⟨b, k, g⁻¹, by simp [l], by simp [← e]⟩, fun g l e => n ⟨b, k, g, by simp [l], e⟩⟩

variable (s ι) in
structure Periodic where
  n : ℕ
  γ : G
  y : CMPoint
  levi : γ ∈ levi s
  ordinary : y.Ordinary ι s
  fixed : G.toGt (slopeAt s ^ n * γ) • y = y

@[simps] def Periodic.move {g : G} (m : g ∈ Parabolic.levi s) (x : Periodic s ι) : Periodic s ι where
  n := x.n
  γ := g * x.γ * g⁻¹
  y := G.toGt g • x.y
  levi := mul_mem (mul_mem m x.levi) (inv_mem m)
  ordinary := x.ordinary.smul (mem_levi_iff_single.1 m)
  fixed := by
    rw [← mul_smul, ← map_mul, mul_assoc, inv_mul_cancel_right, ← ((mem_levi_iff_commute.1 m).pow_right x.n).left_comm, map_mul, mul_smul, x.fixed]

theorem Periodic.slope_smul (x : Periodic s ι) : G.toGt (slopeAt s ^ x.n) • x.y = G.toGt x.γ⁻¹ • x.y := by
  rw [map_inv, eq_inv_smul_iff, ← mul_smul, ← map_mul, ((mem_levi_iff_commute.1 x.levi).pow_right x.n).eq, x.fixed]

def slice (Y : Set (Periodic s ι)) (n : ℕ) : Set CMPoint := {y | ∃ x ∈ Y, x.n = n ∧ x.y = y}

def Large (Y : Set (Periodic s ι)) : Prop := ∃ W ∈ 𝓝 (1 : G), ∃ c > 0, ∃ᶠ n in atTop, Many W (c * (p : ℝ) ^ (6 * n)) (slice Y n)

variable {Y Y' : Set (Periodic s ι)}

theorem slice_mono (l : Y ⊆ Y') : slice Y n ⊆ slice Y' n := fun _ ⟨x, m, e⟩ => ⟨x, l m, e⟩

theorem Many.split_slice {q} (h : Many W (c * q) (slice Y n)) (Y') :
    Many W (c / 2 * q) (slice (Y ∩ Y') n) ∨ Many W (c / 2 * q) (slice (Y \ Y') n) := by
  rw [div_mul_eq_mul_div]; exact h.split fun _ ⟨x, m, e⟩ => (em (x ∈ Y')).imp (⟨x, ⟨m, ·⟩, e⟩) (⟨x, ⟨m, ·⟩, e⟩)

variable (s ι) in
def typical : Filter (Periodic s ι) := by
  refine .comk (¬Large ·) (fun ⟨_, _, c, pos, f⟩ => ?_) (fun _ h _ l ⟨W, w, c, pos, f⟩ => h ⟨W, w, c, pos, f.mono fun _ m => m.mono (slice_mono l)⟩)
    fun Y h Y' k ⟨W, w, c, pos, f⟩ => ?_
  · obtain ⟨n, m⟩ := f.exists
    have := (Fact.out : p.Prime).pos
    obtain ⟨_, _, e, _⟩ := m.nonempty (by positivity); exact e
  · obtain f | f := frequently_or_distrib.1 (f.mono fun _ m => m.split_slice Y)
    · exact h ⟨W, w, _, half_pos pos, f.mono fun _ m => m.mono (slice_mono fun _ h => h.2)⟩
    · exact k ⟨W, w, _, half_pos pos, f.mono fun _ m => m.mono (slice_mono fun _ h => h.1.resolve_left h.2)⟩

theorem mem_typical : Y ∈ typical s ι ↔ ¬Large Yᶜ := .rfl

theorem eventually_not_many_slice_compl (h : Y ∈ typical s ι) (w : W ∈ 𝓝 1) (pos : 0 < c) : ∀ᶠ n in atTop, ¬Many W (c * (p : ℝ) ^ (6 * n)) (slice Yᶜ n) :=
  not_frequently.1 fun f => h ⟨W, w, c, pos, f⟩

theorem eventually_many (h : Y' ∈ typical s ι) (w : W ∈ 𝓝 1) (pos : 0 < c) :
    ∀ᶠ n in atTop, Many W (c * (p : ℝ) ^ (6 * n)) (slice Y n) → Many W (c / 2 * (p : ℝ) ^ (6 * n)) (slice (Y ∩ Y') n) :=
  (eventually_not_many_slice_compl h w (half_pos pos)).mono fun _ f m => (m.split_slice Y').resolve_right fun k => f (k.mono (slice_mono fun _ h => h.2))

theorem frequently_many (h : Y' ∈ typical s ι ⊓ divisible.comap (·.n)) (w : W ∈ 𝓝 1) (pos : 0 < c)
    (m : ∀ᶠ n in atTop, Many W (c * (p : ℝ) ^ (6 * n)) (slice Y n)) : ∃ᶠ n in atTop, Many W (c / 2 * (p : ℝ) ^ (6 * n)) (slice (Y ∩ Y') n) := by
  obtain ⟨A, a, B, b, rfl⟩ := h
  obtain ⟨k, -, l⟩ := (hasBasis_divisible.comap _).mem_iff.1 b
  have f : ∃ᶠ n in atTop, (k : ℕ) ∣ n := frequently_atTop.2 fun n => ⟨k * n, Nat.le_mul_of_pos_left _ k.pos, dvd_mul_right ..⟩
  exact (f.and_eventually (m.mp (eventually_many a w pos))).mono fun n h =>
    h.2.mono fun _ ⟨x, m, e⟩ => ⟨x, ⟨m.1, m.2, l (show _ ∣ x.n from e.1 ▸ h.1)⟩, e⟩

theorem tendsto_move {g : G} (m : g ∈ levi s) : Tendsto (Periodic.move m) (typical s ι) (typical s ι) := fun Y h ⟨W, w, c, pos, f⟩ =>
  h ⟨_, (by fun_prop : Continuous (g⁻¹ * · * g)).tendsto' 1 1 (by simp) w, c, pos, f.mono fun _ k => (k.smul g).mono <| by
    rintro _ ⟨_, ⟨x, a, b, rfl⟩, rfl⟩; exact ⟨x.move m, a, b, rfl⟩⟩

end SteinbergRankThree.Gauss.Parabolic
