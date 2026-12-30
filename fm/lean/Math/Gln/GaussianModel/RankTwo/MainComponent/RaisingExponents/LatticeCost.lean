import Gln.GaussianModel.RankTwo.MainComponent.RaisingExponents.CutDegree
import Gln.GaussianModel.RankTwo.MainComponent.Local.RowBoundLattices

noncomputable section
namespace RankTwoForms.Component.Surface
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Finset Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {κ : I → ℝ} {N V : Fam K P I} {S T : I → Set Site}
  {Y : I → K.Mod Unit} {m : Level} {a B c c' d φ δ δ' : ℝ}

variable (𝓢 𝒰 κ N S Y m c δ) in
def ShareReducibleByLength : Prop := ∃ J ≤ Y, (∀ i, Lies (S i) (J i)) ∧ 𝓢.share 𝒰 N J m ≤ δ ∧ 𝓢.LengthLe 𝒰 κ N Y J c

theorem ShareReducibleByLength.mono (h : 𝓢.ShareReducibleByLength 𝒰 κ N S Y m c δ) (e : 𝓢.Scaled N.familySample κ) (l : c ≤ c') (k : δ ≤ δ') : 𝓢.ShareReducibleByLength 𝒰 κ N S Y m c' δ' :=
  h.imp fun _ ⟨a, b, s, n⟩ => ⟨a, b, s.trans k, n.weaken e l⟩

theorem dim_le_of_latticeBound [Unbounded (𝒰 : Filter I)] (e : 𝓢.Scaled N.familySample κ) (l : Y ≤ N.lat) (f : ℝ → ℝ) (h : ∀ δ > 0, 𝓢.ShareReducibleByLength 𝒰 κ N S Y m (f δ) δ)
    (k : Continuous f := by fun_prop) : 𝓢.dim 𝒰 κ N Y m 0 ≤ f 0 := e.dim_le_of_small l fun ε p => by
  obtain ⟨δ, q, a, b⟩ := (((k.tendsto 0).eventually_le_const (lt_add_of_pos_right _ p)).and (eventually_le_nhds p)).exists_gt
  obtain ⟨J, j, -, s, n⟩ := (h δ q).mono e a b
  exact ⟨J, j.trans l, s, (has_zero (j.trans l)).gauss.trans_le p.le, n⟩

variable {G : Grids K 𝓢.w} {base : G.Ω → Lattices.Lat} (hb : ∀ᶠ C in G.filter, ∀ ω r c, 𝓢.plane (C.pt ω r c) = base ω)

theorem eventually_columns (G : Grids K 𝓢.w) (p : 0 ≤ d) (q : 0 < δ) : ∀ᶠ C in G.filter, ∃ t, C.γ.mass t ≤ d ∧ d - δ ≤ C.γ.mass t := by
  filter_upwards [G.fine q, G.long d] with C f l
  obtain ⟨t, -, a, rfl | b⟩ := Axis.exists_subset (univ : Finset C.γ) p <;> exact ⟨_, a, by linarith [f.2, l.2]⟩

include hb

theorem eventually_samples (m : Level) : ∀ᶠ C in G.filter, C.Samples G.mean 𝓢.w (fun z => m (𝓢.plane z)) fun ω => m (base ω) := by
  filter_upwards [G.law, hb] with C l h using ⟨l, by simp [h], m.bdd _, m.bdd _⟩

theorem rowLen_le_share (e : 𝓢.Even N.familySample) (l : Y ≤ N.lat) (p : 0 ≤ d) (h : ∀ Λ, 0 < m Λ → ∃ x ≤ d, G.Determined 𝒰 N Y (m Λ) x) (k : d * 𝓢.share 𝒰 N Y m < φ) :
    ∀ᶠ i in 𝒰, ∃ᶠ C in G.filter, ∃ r, (G.mean fun ω => C.rowLen (N.ker i) (Y i) (m (base ω)) r ω) ≤ φ * 𝓢.w (N.familySample i).rank := by
  set F := m.range.filter (0 < ·)
  obtain ⟨ε, q, k⟩ := ((show Continuous fun ε => (d + ε) * (𝓢.share 𝒰 N Y m + ε) + #F * ε by fun_prop).tendsto 0).eventually_le_const (u := φ) (by simpa) |>.exists_gt
  have D : ∀ Θ ∈ F, ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, ∀ r t, d ≤ C.γ.mass t →
      (G.mean fun ω => C.len (Y i ⊓ C.van (N.ker i) ω {r} t Θ) (C.van (N.ker i) ω {r} univ Θ)) ≤ ε * 𝓢.w (N.familySample i).rank := by
    simp only [F, Finset.mem_filter, m.mem_range]; rintro _ ⟨⟨Λ, rfl⟩, o⟩
    obtain ⟨x, u, h⟩ := h Λ o
    exact (h ε q).mono fun _ h => h.mono fun _ h r t o => h r t (u.trans o)
  filter_upwards [F.eventually_all.2 D, (e.share_le_iff (𝒰 := 𝒰) (m := m) l).1 le_rfl ε q] with i D s
  apply Eventually.frequently
  filter_upwards [F.eventually_all.2 D, eventually_samples hb m, eventually_columns G (add_nonneg p q.le) q, G.eventually_lies (Y i), G.eventually_on (N.ker i),
    G.long 1] with C D H ⟨t, a, b⟩ y o L
  have r : C.ρ := ⟨0, Nat.pos_of_ne_zero fun z => by norm_num [Axis.mass, z] at L⟩
  have j := (l i).trans (N.lat_le_ball i)
  have B (Θ) : Bdd fun ω => len (Y i ⊓ C.van (N.ker i) ω {r} t Θ) (C.van (N.ker i) ω {r} univ Θ) :=
    (WithinEach.of_ball (fun _ => inf_le_of_left_le j) fun _ => C.ball_le_van).bdd
  have := C.pos; have := C.γ.pos; have := e.rank_pos i; have := e.share_nonneg (𝒰 := 𝒰) l m
  have key (ω) : len (Y i) (C.van (N.ker i) ω {r} univ (m (base ω))) ≤ len (Y i) (C.van (N.ker i) ω {r} t (m (base ω))) +
      ∑ Θ ∈ F, len (Y i ⊓ C.van (N.ker i) ω {r} t Θ) (C.van (N.ker i) ω {r} univ Θ) := by
    rw [len_eq_of_le_right _ (C.van_mono subset_rfl t.subset_univ le_rfl) C.within_van]; gcongr
    obtain n | n := le_or_gt (m (base ω)) 0
    · exact (len_of_le (inf_le_of_left_le (j.trans ((ball_le_ball n).trans C.ball_le_van)))).trans_le (sum_nonneg fun _ _ => len_nonneg ..)
    · exact single_le_sum (f := fun Θ => len (Y i ⊓ C.van _ ω _ t Θ) (C.van _ ω _ univ Θ)) (fun _ _ => len_nonneg ..) (by simp [F, n])
  replace key := G.mean.mono key (bdd_len _ _ (H.withinAll j ..)) ((bdd_len _ _ (H.withinAll j ..)).add (.sum F B))
  rw [G.mean.map_add, G.mean.map_sum] at key
  replace D := sum_le_card_nsmul _ _ _ fun Θ h => D Θ h r t (by linarith)
  refine ⟨r, ?_⟩
  simp only [Grid.rowLen, Grid.len, G.mean.const_mul, ← mul_sum, nsmul_eq_mul] at D ⊢
  grw [key, mul_add, D, H.mean_le o y (l i), s, ← k, ← a]
  apply le_of_eq; rw [Axis.mass]; field_simp

theorem latticeBound_of_interpolating_cuts (n : 𝓢.Scaled N.familySample κ) (e : 𝓢.Even V.familySample) (v : G.Plain 𝒰 V a B) (o : N.IsSupportedOn S) (o' : V.IsSupportedOn T) (cS : ∀ i, (S i).Countable)
    (cT : ∀ i, (T i).Countable) (d : T ≤ Sᶜ) (y : ∀ i, Lies (S i) (Y i)) (l : Y ≤ N.lat) (pB : 0 < B) (pc : 0 < c) (p : 0 < δ)
    (row : ∀ᶠ i in 𝒰, ∃ᶠ C in G.filter, ∃ r, (G.mean fun ω => C.rowLen (N.ker i) (Y i) (m (base ω)) r ω) ≤ φ * 𝓢.w (N.familySample i).rank)
    (h : ∀ Z ≤ Y, (∀ i, Lies (S i) (Z i)) → 𝓢.ShareReducibleByLength 𝒰 κ (N * V) (S ⊔ T) (Z ⊓ V.lat) m (B * c * (𝓢.share 𝒰 N Z m + δ ^ 2 / (3 + 2 * δ))) (δ ^ 2 / (3 + 2 * δ))) :
    𝓢.ShareReducibleByLength 𝒰 κ N S Y m ((1 + δ) * c * φ) δ := by
  set ε := δ ^ 2 / (3 + 2 * δ)
  obtain ⟨Θ, _, u, one⟩ := exists_bound m 1
  obtain ⟨η, q, hη, hB⟩ := (((show Continuous fun η => η * Θ * (B + 2) by fun_prop).tendsto 0).eventually_le_const (u := B * ε)
    (by simp only [zero_mul]; positivity) |>.and (eventually_le_nhds pB)).exists_gt
  let σ (N : Fam K P I) (i) := 𝓢.w.lenShare (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z))
  have key : ∀ᶠ i in 𝒰, ∃ Z : {Z // Z ≤ Y i ∧ Lies (S i) Z}, Y i ≲ Z ∧ len (Y i) Z ≤ (1 + δ) * c * φ * (κ i * 𝓢.w (N.familySample i).rank) ∧
      ∀ J ≤ Z.1 ⊓ V.lat i, Z.1 ⊓ V.lat i ≲ J → Lies (S i ∪ T i) J →
        (1 + δ) * c * κ i * (B * (𝓢.w (V.familySample i).rank * (σ N i Z - ε * 𝓢.w (N.familySample i).rank) - σ (N * V) i J)) ≤ len (Z.1 ⊓ V.lat i) J := by
    filter_upwards [row, v.fills η q] with i row f
    obtain ⟨C, ⟨r, row⟩, f, H, ⟨t, a, b⟩, off⟩ := (row.and_eventually <| f.and <| (eventually_samples hb m).and <|
      (eventually_columns G (sub_nonneg.2 hB) q).and (G.off ((cS i).union (cT i)))).exists
    have := n.unit_pos i; have := n.rank_pos i; have := e.rank_pos i
    obtain ⟨Z, j, w, z, s, H⟩ := H.exists_cut n.toEven e o o' (cS i) d off (y i) (l i) (Λ := (1 + δ) * c * κ i) one (fun _ => u _) (by positivity)
      (by simpa using f {r} t (by simp) (.inl a))
    refine ⟨⟨Z, j, z⟩, w, by grw [s, row]; linarith, fun J k w s => .trans ?_ (H J k w s)⟩
    replace j := j.trans (l i)
    have x₁ : 0 ≤ σ N i Z := 𝓢.w.lenShare_nonneg _ _ (N.withinAll i j _)
    have x₂ : 0 ≤ σ (N * V) i J := 𝓢.w.lenShare_nonneg _ _ ((N * V).withinAll i (k.trans (by rw [Fam.lat_mul]; exact inf_le_inf_right _ j)) _)
    have x₃ : σ N i Z ≤ Θ * 𝓢.w (N.familySample i).rank :=
      (𝓢.w.lenShare_vanish_mono (m' := fun _ => Θ) j fun _ => u _).trans (by simp [n.lenShare_lat, zero_le_one.trans one])
    rw [mul_assoc _ (C.γ.mass t)]; gcongr _ * ?_
    change _ ≤ _ * (_ * (σ N i Z - _) - σ (N * V) i J)
    linear_combination (σ (N * V) i J + η * Θ * 𝓢.w (V.familySample i).rank * 𝓢.w (N.familySample i).rank) * a.trans (sub_le_self B q.le) +
      𝓢.w (V.familySample i).rank * (σ N i Z * b + 2 * η * x₃ + 𝓢.w (N.familySample i).rank * hη)
  have : ∀ i, Nonempty {Z // Z ≤ Y i ∧ Lies (S i) Z} := fun i => ⟨_, le_rfl, y i⟩
  obtain ⟨Z, key⟩ := Filter.skolem.1 key
  have j : (fun i => (Z i).1) ≤ Y := fun i => (Z i).2.1
  refine ⟨_, j, fun i => (Z i).2.2, ?_, fun x p => key.mono fun i h => ⟨h.1, by linarith [h.2.1, mul_pos p (n.pos i)]⟩⟩
  obtain ⟨J, k, s, x, w⟩ := h _ j fun i => (Z i).2.2
  have n' := n.mul e o (o'.mono d)
  obtain ⟨L, ⟨-, hL⟩, t⟩ := w.exists_tendsto n'
  have := le_of_tendsto_of_tendsto ((((n.tendsto_share (j.trans l) m).sub_const ε).sub (n'.tendsto_share (k.trans (Fam.inf_le_lat (j.trans l) V)) m)).const_mul
    (B * c * (1 + δ))) t (by
      filter_upwards [key, w 1 one_pos] with i h w
      have := n.rank_pos i; have := e.rank_pos i
      rw [le_div_iff₀ (n'.pos i), e.rank_mul o (o'.mono d)]
      exact (h.2.2 _ (k i) w.1 (s i)).trans_eq' (by simp only [σ]; field_simp))
  grw [x, hL, mul_assoc] at this
  replace := le_of_mul_le_mul_left this (mul_pos pB pc)
  exact le_of_mul_le_mul_left (by linarith [show ε * (3 + 2 * δ) = δ ^ 2 from div_mul_cancel₀ _ (by positivity)]) p

end RankTwoForms.Component.Surface
