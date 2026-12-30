import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.GrowthBounds
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.PetridisApplications
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Saturation.NoGaps

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

theorem hull_mul_le_of_sub {k : SubField Ω} {T X P B : Sys Ω} {u t ε Λ c : ℝ} (r : k.Rich) (o : T.Over k ⊤) (x : X.Over k ⊤) (p : P.Over k ⊤)
    (s : B.IsSub k P) (u0 : 0 < u) (t0 : 0 < t) (full : (1 - ε) * u ≤ T.hull k u) (few : (T * X).hull k (t * u) ≤ ε * (t * u)) (l : 0 ≤ Λ) (le : Λ ≤ c) :
    (1 - 2 * ε) * (P * X).hull k Λ ≤
      B.rank / P.rank * (B * T * X).hull k Λ + ε * Λ + (t + 1) * ((P * T).hull k (2 * c) - B.rank / P.rank * (B * T).hull k c) := by
  obtain ⟨E, z, e, big, small, tame⟩ := Pads.exists_tame_of_hull r o x u0 t0 full few
  have := o.pos; have := x.pos; have := p.pos; have c0 := l.trans le; have := Sys.hull_nonneg (X := P * X) (k := k) l
  have b := Sys.source_mem_mul s.source o.source
  have h := Pads.rawHull_mul_le₂ tame r e.source x.source (p.mul o).source p (mul_comm T P ▸ e.mul_right p.source) (s.mul_right o.source) (by positivity) l le
  rw [(p.mul x).raw_eq_rank_mul_hull, (p.mul o).raw_eq_rank_mul_hull, ← Sys.rank_mul_hull b c0, ← Sys.rank_mul_hull (Sys.source_mem_mul b x.source) l] at h
  simp only [Sys.rank_mul] at h
  grw [← big, small] at h
  refine le_of_mul_le_mul_right (a := P.rank * T.rank * X.rank) ?_ (by positivity)
  convert h using 1 <;> field_simp

namespace Family

variable {V : Variety Ω} {𝓕 : Family V} {X Z B q : ℕ → Sys Ω} {σ Λ η ε : ℝ}

theorem HasShare.exists_tame (s : 𝓕.HasShare B Z σ) (z : 𝓕.Over Z) (x : 𝓕.Modest X) (h : 𝓕.IsProductOfWidth η q) (l : 0 ≤ Λ) (e : 0 < ε) : ∃ t > 0, ∀ c ≥ Λ,
    (1 - 2 * ε) * 𝓕.hull (Z * X) Λ ≤ σ * 𝓕.hull (B * X * q) Λ + ε * Λ + t * (𝓕.hull (Z * q) (2 * c) - σ * 𝓕.hull (B * q) c) := by
  have o := Over.of_width h.width
  obtain ⟨u, u0, full⟩ := h.full
  obtain ⟨C, few⟩ := ((Mild.of_width h.width).out x).finiteDim
  obtain ⟨t, t0, lt⟩ := ((eventually_gt_atTop 0).and (((tendsto_id.atTop_mul_const u0).const_mul_atTop e).eventually_gt_atTop C)).exists
  obtain ⟨p, b, late⟩ := exists_base (𝓕 := 𝓕) (X := ![q, X * q]) (by simp [o, x.over.mul o])
  refine ⟨t + 1, by positivity, fun c le => ?_⟩
  have c0 := l.trans le
  have T := b.over.mul o
  have B' := s.sourced.mul T.sourced
  have drop {Y Λ} (y : 𝓕.Over Y) (l : 0 ≤ Λ) : σ * 𝓕.hull (B * Y * fun n => (p n).1) Λ = σ * 𝓕.hull (B * Y) Λ := by
    obtain rfl | pos := s.nonneg.eq_or_lt
    exacts [by simp, by rw [b.null.hull_mul ((s.over z pos).mul y) l]]
  rw [mul_assoc B, ← drop (x.over.mul o) l, ← drop o c0, ← b.null.hull_mul (z.mul o) (by positivity)]
  refine le_of_le_of_eq (le_of_tendsto_of_tendsto ((tendsto_term (z.mul x.over).sourced l).const_mul _)
    ((((s.share.comp 𝓕.tendsto_fst_ultrafilter).mul (tendsto_term (B'.mul x.over.sourced) l)).add_const (ε * Λ)).add
      (((tendsto_term (Λ := 2 * c) (z.mul T).sourced (by positivity)).sub ((s.share.comp 𝓕.tendsto_fst_ultrafilter).mul (tendsto_term B' c0))).const_mul (t + 1))) ?_)
    (by simp only [mul_comm, mul_left_comm, mul_assoc])
  filter_upwards [𝓕.eventually_over_and_pos, 𝓕.tendsto_fst_ultrafilter.eventually (s.sub.and (T.and (z.and x.over))),
    ((Saturation.tendsto_hull (late 0) b o u0.le).comp 𝓕.tendsto_fst_ultrafilter).eventually_const_le (u := (1 - ε) * u) (lt_of_lt_of_le (by nlinarith) full),
    ((Saturation.tendsto_hull (Λ := t * u) (late 1) b (x.over.mul o) (by positivity)).comp 𝓕.tendsto_fst_ultrafilter).eventually_le_const
      ((few _ (by positivity)).trans_lt lt), 𝓕.tendsto_fst_ultrafilter.eventually b.pos] with ⟨n, w⟩ ⟨W, w0⟩ ⟨s, T, z, x⟩ full few p0
  have := 𝓕.unit_pos n
  dsimp at *
  rw [le_div_iff₀ (by positivity)] at full
  rw [div_le_iff₀ (by positivity), mul_left_comm _ t, mul_comm (X n), ← mul_assoc (p n).1] at few
  have k := hull_mul_le_of_sub (u := (p n).2 * 𝓕.unit n ^ 2 * u) (ε := ε) (Λ := w.2 * 𝓕.unit n ^ 2 * Λ) (c := w.2 * 𝓕.unit n ^ 2 * c) V.polarised_const_rich T.top x.top
    (W.mul z).top (s.mul_left W.source) (by positivity) t0 (by linarith) (by linarith) (by positivity) (by gcongr)
  simp only [Sys.rank_mul, mul_div_mul_left _ _ W.pos.ne', mul_assoc w.1, mul_left_comm 2] at k
  refine le_of_mul_le_mul_right (a := w.2 * 𝓕.unit n ^ 2) ?_ (by positivity)
  simp only [term, Pi.mul_apply]
  convert k using 1 <;> field_simp

theorem HasShare.fill_of_hull (s : 𝓕.HasShare B Z σ) (z : 𝓕.Over Z)
    (h : ∀ η > 0, ∃ q, 𝓕.IsProductOfWidth η q ∧ ∀ δ > 0, ∃ᶠ c in atTop, 𝓕.hull (Z * q) (2 * c) - σ * 𝓕.hull (B * q) c ≤ δ) (x : 𝓕.Modest X) (l : 0 ≤ Λ) :
    𝓕.hull (Z * X) Λ ≤ σ * 𝓕.hull (B * X) Λ := by
  refine ge_of_tendsto ((Continuous.tendsto' (f := fun ε => σ * (𝓕.hull (B * X) Λ + ε) + ε * (Λ + 1 + 2 * 𝓕.hull (Z * X) Λ)) (by fun_prop) 0 _
    (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := .Ioi 0) fun ε (e : 0 < ε) => ?_)
  obtain ⟨η, n, near⟩ : ∃ η > 0, ∀ q, 𝓕.IsProductOfWidth η q → σ * 𝓕.hull (B * X * q) Λ ≤ σ * (𝓕.hull (B * X) Λ + ε) := by
    obtain rfl | p := s.nonneg.eq_or_lt
    · exact ⟨1, by simp⟩
    exact (hull_mul_le ((s.over z p).mul x.over) l e).imp fun η ⟨n, k⟩ =>
      ⟨n, fun q w => by grw [k q (w.width.mono fun _ w => .of_width w n.le)]⟩
  obtain ⟨q, w, h⟩ := h η n
  obtain ⟨t, t0, k⟩ := s.exists_tame z x w l e
  obtain ⟨c, h, le⟩ := ((h (ε / t) (by positivity)).and_eventually (eventually_ge_atTop Λ)).exists
  linarith [k c le, near q w, (le_div_iff₀' t0).1 h]

theorem HasShare.fill (s : 𝓕.HasShare B Z σ) (z : 𝓕.Modest Z) (h : ∀ η > 0, ∃ q, 𝓕.IsProductOfWidth η q ∧ 𝓕.dim (Z * q) ≤ σ * 𝓕.dim (B * q))
    (x : 𝓕.Modest X) (l : 0 ≤ Λ) : 𝓕.hull (Z * X) Λ ≤ σ * 𝓕.hull (B * X) Λ := by
  refine s.fill_of_hull z.over (fun η n => (h η n).imp fun q ⟨w, h⟩ => ⟨w, fun δ d => ?_⟩) x l
  have m := (Mild.of_width w.width).out z
  exact ((((m.finiteDim.tendsto m.over.sourced).comp (tendsto_id.const_mul_atTop two_pos)).sub
    ((s.mul_right (.of_width w.width)).tendsto_hull m.over m.finiteDim)).eventually_le_const (by linarith)).frequently

theorem HasShare.equivalent_of_le (s : 𝓕.HasShare B Z 1) (z : 𝓕.Over Z) (h : ∀ X Λ, 𝓕.Modest X → 0 ≤ Λ → 𝓕.hull (Z * X) Λ ≤ 1 * 𝓕.hull (B * X) Λ) :
    𝓕.Equivalent B Z := ⟨s.over z one_pos, z, fun y l => le_antisymm
  (by simpa using (s.mul_left y.over).hull_le (y.over.mul z) l) (by simpa [mul_comm] using h _ _ y l)⟩

theorem HasShare.equivalent (s : 𝓕.HasShare B Z 1) (z : 𝓕.Modest Z) (h : ∀ η > 0, ∃ q, 𝓕.IsProductOfWidth η q ∧ 𝓕.dim (Z * q) ≤ 𝓕.dim (B * q)) :
    𝓕.Equivalent B Z := s.equivalent_of_le z.over fun _ _ => s.fill z (by simpa using h)

theorem Covers.equivalent (c : 𝓕.Covers B Z) (c' : 𝓕.Covers Z B) (b : 𝓕.Over B) (z : 𝓕.Over Z) : 𝓕.Equivalent B Z := ⟨b, z, fun ⟨y, _⟩ l =>
  ((c'.mul_left y).hull_le (y.mul z) (y.mul b) l).antisymm ((c.mul_left y).hull_le (y.mul b) (y.mul z) l)⟩

theorem Incl.equivalent (i : 𝓕.Incl B Z) (b : 𝓕.Over B) (z : 𝓕.Over Z)
    (h : ∀ η > 0, ∃ q v, 𝓕.IsProductOfWidth η q ∧ v ≤ 𝓕.hull (B * q) v ∧ ∀ Λ ≥ 0, 𝓕.hull (Z * q) Λ ≤ v) : 𝓕.Equivalent B Z := by
  obtain ⟨K, s, c, c'⟩ := i.exists_sub b z
  have k := s.over z one_pos
  refine (c'.equivalent c b k).trans (s.equivalent_of_le z fun _ _ => s.fill_of_hull z fun η n => ?_)
  obtain ⟨q, v, w, lo, hi⟩ := h η n
  have o := Over.of_width w.width
  have v0 := (hull_nonneg (z.mul o) le_rfl).trans (hi 0 le_rfl)
  exact ⟨q, w, fun δ d => (eventually_ge_atTop v).frequently.mono fun t l => by
    linarith [hi (2 * t) (by linarith), hull_mono (k.mul o) v0 l, (c.mul_right o).hull_le (k.mul o) (b.mul o) v0]⟩

end SteinbergRankThree.Hodge.Family
