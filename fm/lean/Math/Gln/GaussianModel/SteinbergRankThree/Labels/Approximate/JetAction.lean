import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.ThickJetFilter
import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.GenericFilter
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section

namespace SteinbergRankThree.Near
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology

variable [Datum] {σ : Scale} {ι κ μ P : Type} [Finite ι] [Finite κ] [Finite μ] [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  {S T : Set Site} {ε : ℝ}

variable (P) in
theorem exists_point : ∃ 𝒰 : Ultrafilter P, ↑𝒰 ≤ generic P ∧ ∃ ρ, region P ρ ∈ 𝒰 :=
  let ⟨ρ, h⟩ := exists_frequently_mem_region P; let ⟨𝒰, l⟩ := exists_ultrafilter_iff.2 (frequently_mem_iff_neBot.1 h)
  ⟨𝒰, l.trans inf_le_left, ρ, le_principal_iff.1 (l.trans inf_le_right)⟩

variable (P) in
def point : Ultrafilter P := (exists_point P).choose

theorem point_le : ↑(point P) ≤ generic P := (exists_point P).choose_spec.1

variable (P) in
theorem exists_region_point : ∃ ρ, ∀ᶠ z in point P, z ∈ region P ρ := (exists_point P).choose_spec.2

instance (F : Formula κ P K) : HasLim F.value := let ⟨_, c, w⟩ := F.exists_within; .of_on c w.on_value

abbrev germ (F : Formula κ P K) : (FieldUltrapower (point P) K).Sub κ := ulim (point P) F.value

variable {F F' : Formula κ P K} {Y Y' : (FieldUltrapower (point P) K).Sub κ} {X X' : Thick σ P → K.Sub κ}

theorem tendsto_value (F : Formula κ P K) : Tendsto (fun z => rk (F.value z)) (generic P) (𝓝 (rk (germ F))) := by
  obtain ⟨r, h⟩ := F.exists_tendsto
  rwa [rk_ultralimit_eq (h.mono_left point_le)]

theorem tendsto_dist_jets (h : F.Apart F') :
    Tendsto (fun p => dist (F.jets p.R p.z) (F'.jets p.R p.z)) (thick P K) (𝓝 (dist (germ F) (germ F'))) := by
  obtain ⟨G, -, v, j⟩ := exists_inf h
  have t (F : Formula κ P K) := tendsto_jets F (tendsto_value F)
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, ← ultralimit_inf, ← v]
  exact (((((t F).sub (t G)).const_mul 2).add (t F')).sub (t F)).congr' (j.mono fun _ j => by simp only [j])

theorem exists_copy (c : T.Countable) (c' : S.Countable) (o : On T Y) (d : Disjoint T F.chart.sites) :
    ∃ G : Formula κ P K, G.Within (T ∪ Sᶜ) ∧ Disjoint S G.chart.sites ∧ dist (germ G) Y = dist (germ F) Y := by
  obtain ⟨U, u, w⟩ := F.exists_within
  obtain ⟨g, f, e⟩ := GaussianFoundations.exists_copy (T := U \ T) c (u.mono Set.sdiff_subset) c' Set.disjoint_sdiff_right
  refine ⟨F.move g, (w.move g).mono (by grind), by simpa using e.mono_right (Set.image_mono (Set.subset_sdiff.2 ⟨w.1, d.symm⟩)), ?_⟩
  rw [← (perm g).dist_eq (germ F) Y, On.fixed o f, germ, funext fun z => F.value_move (z := z) g, ultralimit_perm]

theorem eventually_near (c : T.Countable) (o : On T Y) (d : Disjoint T F.chart.sites) (d' : Disjoint T F'.chart.sites)
    (h : dist (germ F) Y < ε) (h' : dist (germ F') Y < ε) : ∀ᶠ p in thick P K, dist (F.jets p.R p.z) (F'.jets p.R p.z) < 4 * ε := by
  obtain ⟨U, u, w⟩ := F.exists_within; obtain ⟨U', u', w'⟩ := F'.exists_within
  obtain ⟨G, k, s, e⟩ := exists_copy c (u.union u') o d
  have key {F : Formula κ P K} (w : F.Within (U ∪ U')) (d : Disjoint T F.chart.sites) (l : dist (germ F) Y < ε) :=
    (tendsto_dist_jets ⟨w.mono s.subset_compl_right, k.mono (by have := w.1; grind)⟩).eventually_lt_const
      (u := 2 * ε) (by linarith [dist_triangle_right (germ F) (germ G) Y])
  filter_upwards [key (w.mono (by simp)) d h, key (w'.mono (by simp)) d' h'] with p a b
  exact (dist_triangle_right _ _ (G.jets p.R p.z)).trans_lt (by linarith)

def Rep (Y : (FieldUltrapower (point P) K).Sub κ) (X : Thick σ P → K.Sub κ) : Prop := ∀ S : Set Site, S.Countable → ∀ ε > 0, ∃ F : Formula κ P K,
  Disjoint S F.chart.sites ∧ dist (germ F) Y < ε ∧ ∀ᶠ p in thick P K, dist (F.jets p.R p.z) (X p) < ε

theorem exists_rep (h : ∀ S : Set Site, S.Countable → ∀ ε > 0, ∃ F : Formula κ P K, Disjoint S F.chart.sites ∧ dist (germ F) Y < ε) :
    ∃ X, Rep Y X ∧ ∃ S : Set Site, S.Countable ∧ ∀ p, On (S ∪ p.R.sites) (X p) := by
  obtain ⟨T, c, o⟩ := exists_on Y
  choose F d l using fun n : ℕ => h T c (1 / (n + 1)) (by positivity)
  choose U u w using fun n => (F n).exists_within
  obtain ⟨k, t, e⟩ := exists_slow fun n => (Set.finite_le_nat n).eventually_all.2 fun m (le : m ≤ n) =>
    eventually_near c o (d m) (d n) (l m) ((l n).trans_le (by gcongr))
  refine ⟨fun p => (F (k p)).jets p.R p.z, fun S s ε pos => ?_, _, Set.countable_iUnion u, fun p => ((w _).mono (Set.subset_iUnion U _)).on_onSpace⟩
  obtain ⟨n, r⟩ := exists_nat_one_div_lt (ε := ε / 8) (by positivity)
  obtain ⟨G, g, q⟩ := h _ (s.union c) (1 / (n + 1)) (by positivity)
  rw [Set.disjoint_union_left] at g
  refine ⟨G, g.1, by linarith, ?_⟩
  filter_upwards [eventually_near c o g.2 (d n) q (l n), e, t.eventually_ge_atTop n] with p a b m
  exact (dist_triangle _ ((F n).jets p.R p.z) _).trans_lt (by linarith [b _ le_rfl n m])

namespace Rep

theorem const (X : K.Sub κ) : Rep (udiag (point P) K X) fun _ => X := fun S _ ε pos =>
  ⟨.const P X, by simp, by simpa [germ, funext fun z : P => Formula.value_const (z := z) X], by simp [pos]⟩

theorem map (h : Rep Y X) (f : Mat κ ι) : Rep (Y.map f) fun p => (X p).map f := fun S c ε pos =>
  let ⟨F, d, l, e⟩ := h S c ε pos
  ⟨F.map f, by simpa, by rw [germ, funext fun z => F.value_map (z := z) f, ultralimit_map₂]; exact (dist_map_le ..).trans_lt l,
    ((eventually_disjoint F).and e).mono fun _ h => Formula.jets_map f h.1 ▸ (dist_map_le ..).trans_lt h.2⟩

theorem comap (h : Rep Y X) (f : Mat ι κ) : Rep (Y.comap f) fun p => (X p).comap f := fun S c ε pos =>
  let ⟨F, d, l, e⟩ := h S c ε pos
  ⟨F.comap f, by simpa, by rw [germ, funext fun z => F.value_comap (z := z) f, ultralimit_comap]; exact (dist_comap_le ..).trans_lt l,
    ((eventually_disjoint F).and e).mono fun _ h => Formula.jets_comap f h.1 ▸ (dist_comap_le ..).trans_lt h.2⟩

theorem inf (h : Rep Y X) (h' : Rep Y' X') : Rep (Y ⊓ Y') fun p => X p ⊓ X' p := fun S c ε pos => by
  obtain ⟨T, t, o⟩ := exists_on Y'
  obtain ⟨F, d, l, e⟩ := h _ (c.union t) (ε / 6) (by positivity)
  obtain ⟨F', d', l', e'⟩ := h' _ t (ε / 6) (by positivity)
  obtain ⟨U, u, w⟩ := F.exists_within
  obtain ⟨G, k, g, q⟩ := exists_copy t ((c.union t).union u) o d'
  simp only [Set.disjoint_union_left] at d g
  obtain ⟨E, s, v, j⟩ := exists_inf ⟨w.mono g.2.subset_compl_right, k.mono (by have := w.1; grind)⟩
  refine ⟨E, by simp [s, d, g], ?_, ?_⟩
  · rw [germ, v, ultralimit_inf]; exact (dist_inf_inf ..).trans_lt (by linarith)
  · filter_upwards [j, e, e', eventually_near t o g.1.2 d' (q ▸ l') l'] with p j a b c
    exact j ▸ (dist_inf_inf ..).trans_lt (by linarith [dist_triangle (G.jets p.R p.z) (F'.jets p.R p.z) (X' p)])

theorem relComp {Y : (FieldUltrapower (point P) K).Sub (κ ⊕ μ)} {Y' : (FieldUltrapower (point P) K).Sub (ι ⊕ κ)} {X X'} (h : Rep Y X) (h' : Rep Y' X') :
    Rep (Y.relComp Y') fun p => (X p).relComp (X' p) := ((h'.comap _).inf ((h.comap _).comap _)).map _

theorem congr (h : Rep Y X) (t : Tendsto (fun p => dist (X' p) (X p)) (thick P K) (𝓝 0)) : Rep Y X' := fun S c _ pos =>
  let ⟨F, d, l, e⟩ := h S c _ (half_pos pos)
  ⟨F, d, by linarith, (e.and (t.eventually_lt_const (half_pos pos))).mono fun p h => (dist_triangle_right _ _ (X p)).trans_lt (by linarith [h.1, h.2])⟩

theorem tendsto_rk (h : Rep Y X) : Tendsto (fun p => rk (X p)) (thick P K) (𝓝 (rk Y)) := Metric.tendsto_nhds.2 fun ε pos => by
  obtain ⟨F, -, l, e⟩ := h ∅ (by simp) (ε / 3) (by positivity)
  have r {L : Lin} [Tensor L] (A B : L.Sub κ) : dist (rk A) (rk B) ≤ dist A B := by simpa using dist_dist_dist_le_left A B ⊥
  filter_upwards [e, Metric.tendsto_nhds.1 (tendsto_jets F (tendsto_value F)) (ε / 3) (by positivity)] with p a b
  linarith [dist_triangle4 (rk (X p)) (rk (F.jets p.R p.z)) (rk (germ F)) (rk Y), r (germ F) Y, r (X p) (F.jets p.R p.z),
    dist_comm (X p) (F.jets p.R p.z)]

theorem tendsto_dist (h : Rep Y X) (h' : Rep Y' X') : Tendsto (fun p => dist (X p) (X' p)) (thick P K) (𝓝 (dist Y Y')) := by
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]
  exact (((h.tendsto_rk.sub (h.inf h').tendsto_rk).const_mul 2).add h'.tendsto_rk).sub h.tendsto_rk

end Rep
end SteinbergRankThree.Near
