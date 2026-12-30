import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.IntegralOperatorRing
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.ShortCellSections
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.SeriesOfFunction

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology ValuedField Square Planes Cells Taylor
open Maass.Reduction.ValuationRanks.Valuations (pol HasValue)

variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S : Set Site} {θ ε D E : ℝ} {u t : Posn} {r : ℝ}

theorem Cells.pow_le_preimage {L : Lin} [Tensor L] {m : L.Map ι κ} {K : L.Sub Unit} (o : On S m.graph) (k : On Sᶜ K) : K.pow ι ≤ m.preimage (K.pow κ) := by
  have e := map_inf_pow (On.indep_compl o k) .fst
  rw [m.graph_total, top_inf_eq] at e
  refine e.ge.trans (map_le_iff.2 (rel_le_iff.2 fun x y h => ?_))
  rw [rel_comap_fst, Lin.Map.mem_preimage, Lin.Map.rel_graph.1 h.1]
  exact mem_pow.2 fun i => mem_pow.1 h.2 (.inr i)

theorem Cells.corank_eq_map_fst_add_comap_inr {L : Lin} [Ranked L] (R : L.Sub (ι ⊕ κ)) : exc ⊤ R = exc ⊤ (R.map .fst) + exc ⊤ (R.comap .inr) := by
  simp only [excess_of_ge₂ le_top, rk_top, Nat.card_sum, Nat.cast_add]; linarith [rk_map_fst_add R]

theorem Cells.corank_eq_map_snd_add_comap_inl {L : Lin} [Ranked L] (R : L.Sub (ι ⊕ κ)) : exc ⊤ R = exc ⊤ (R.map .snd) + exc ⊤ (R.comap .inl) := by
  simp only [excess_of_ge₂ le_top, rk_top, Nat.card_sum, Nat.cast_add]; linarith [rk_map_snd_add R]

theorem Cells.corank_comap_preimage {L : Lin} [Ranked L] (m : L.Map ι κ) (g : Mat μ ι) (N) : exc ⊤ ((m.preimage N).comap g) = exc (m.comp (.ofMat g)).range N := by
  rw [← Lin.Map.preimage_ofMat, ← Lin.Map.preimage_comp, excess_of_ge₂ le_top, Lin.Map.rk_preimage, rk_top, sub_sub_cancel]

namespace HugePrime
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  (Φ : HugePrime Q W) {p : RayPrime}

def across (t u : Posn) (D : ℝ) (s : ℝ × Q.Factor) : L.Sub Unit := s.2.K (shift t (cell u s.1 (D / Φ.unit)))

theorem exists_sections [Q.Saturated] {J : L.Sub ι} (j : Θ.field J) (c : S.Countable) (o : On S J) (d : 0 < D) (n : 0 ≤ E) (e : 0 < ε) (p u t) :
    ∃ N, Φ.Near S u E (lat (Φ.far (fun t => Θ.tr t J) u)) N ∧ ∀ᶠ s in cells Q S, ∀ (x : Local Φ p) θ (M : (x.K.Red θ).Sub ι), 0 < θ → On S M →
      x.red θ (Φ.deep u E s) ≤ x.red θ (Φ.across t u D s) →
        D * (exc M (x.red θ (Θ.tr (u + t) J)) - ε) ≤ Φ.weight u s * exc M (x.red θ (N s) ⊔ (x.red θ (Φ.across t u D s)).pow ι) := by
  have ⟨ψ, q, co, l⟩ := Φ.exists_plateau u E
  have f : Q.IsFn ⊤ fun t => Θ.tr t J := .tr j le_top
  have pos := Φ.unit_pos
  suffices h : ∀ᶠ s in cells Q S, ∃ N, Φ.IsTaylor s.2 ψ (1 * (s.1 * mass (cell u s.1 1))) (fun u => lat (Φ.far (fun t => Θ.tr t J) u)) N ∧
      ∀ (x : Local Φ p) θ (M : (x.K.Red θ).Sub ι), 0 < θ → On S M → x.red θ (Φ.deep u E s) ≤ x.red θ (Φ.across t u D s) →
        D * (exc M (x.red θ (Θ.tr (u + t) J)) - ε) ≤ Φ.weight u s * exc M (x.red θ (N ⊔ (Φ.deep u E s).pow ι) ⊔ (x.red θ (Φ.across t u D s)).pow ι) from
    have ⟨N, h⟩ := skolem.1 h
    ⟨_, ⟨_, ψ, 1, .far f fun t => Θ.on_tr t j o, rfl, q, co, l, h.mono fun _ h => ⟨_, h.1, rfl⟩⟩, h.mono fun _ h => h.2⟩
  refine eventually_cells.2 ?_
  filter_upwards [le_excess_cell Φ p j c o e (div_pos d pos) u t, self_mem_nhdsWithin] with ℓ h (z : 0 < ℓ)
  have m := mass_cell_pos (u := u) z
  obtain ⟨B, top⟩ := co.bddAbove_range_of_hasCompactSupport q.compact
  obtain ⟨η, η₀, small⟩ := exists_small (· * B) (c := 1 * (ℓ * mass (cell u ℓ 1))) (by simpa using mul_pos z m)
  have near : ∀ᶠ x in Q.sectionsOf J, x.1.Nearly η J x.2 := mem_inf_of_right (mem_iInf_of_mem η (mem_iInf_of_mem η₀ fun _ => id))
  filter_upwards [exists_wide j c ((h _ (Φ.profile_deep (u := u) (ℓ := ℓ) n)).and (near.and
    ((Saturated.jets j q).eventually_const_le (sub_lt_self _ (mul_pos z m))))), eventually_off S] with F ⟨g, N, fix, h, near, full⟩ off
  refine ⟨N, ⟨(into_of_follows f (fun t => On.mono (Θ.on_tr t j o) off) ?_ η₀.le q fun u => top ⟨u, rfl⟩).mono small.le, ?_⟩, fun x θ M t oM le => ?_⟩
  · simpa only [Factor.Follows, ← F.jets_copy g N, fun t => On.fixed (Θ.on_tr t j o) fix] using near.follows
  · rw [Φ.total_lat (r := rk J) (fun u => (Φ.rk_far f u).trans (by simp [grk, j, tendsto_const_nhds.limUnder_eq])) q.1]
    rw [F.copy_width, F.copy_K, ← Lax.map_pow, Emb.excess_hom_eq] at full; linarith
  specialize h x θ M t oM (by simp only [F.copy_K, (x.red θ).map_perm]; exact (perm g).mono le)
  conv_rhs at h => rw [F.copy_width, F.copy_K, F.copy_K, ← Lax.map_pow, ← Hom.map_sup, (x.red θ).map_perm, (x.red θ).map_perm, ← Lax.map_pow, ← Hom.map_sup,
    ← On.fixed oM fix, Emb.excess_hom_eq]
  simp only [weight, deep, across]
  grw [mul_assoc, ← h]; field_simp; rfl

theorem far_preimage_baseSubspaceEmb {A : Posn → L.Sub κ} (f : Q.IsFn ⊤ A) {m : L.Map ι κ} :
    Φ.far (fun t => m.preimage (A t)) u = (Φ.baseSubspaceEmb.onMap m).preimage (Φ.far A u) := by
  have c := IsFn.const (Q := Q) (P := ⊤) (X := m.graph) trivial le_top
  simp only [Lin.Map.preimage, relPreimage, ← Hom.map_graph]
  rw [Φ.far_map ((f.comap _ le_top).inf c le_top), Φ.far_inf (f.comap _ le_top) c, Φ.far_comap f]; rfl

variable {Φ}

theorem Near.tendsto_preimage {m : L.Map ι κ} {X Z N} (z : Φ.Near S u E (lat ((Φ.baseSubspaceEmb.onMap m).preimage X)) Z) (y : Φ.Near S u E (lat X) N) (n : 0 ≤ E)
    (o : On S m.graph) : Tendsto (fun s => Φ.weight u s * exc (Z s) (m.preimage (N s))) (cells Q S) (𝓝 0) := by
  let g : Gauge (ℝ × Q.Factor) := ⟨cells Q S, Φ.weight u, Φ.weight_nonneg u⟩
  have le {ι κ : Type} [Finite ι] [Finite κ] {R T Z V} (z : Φ.Near S u E R Z) (v : Φ.Near S u E T V) (f : Mat ι κ) (l : R.map f ≤ T ⊔ ball E) :
      g.LeUpToNegligibleRank (fun s => (Z s).map f) V := by simpa only [len_of_le l] using! z.tendsto_excess₂ v n f
  obtain ⟨V, v⟩ := (near_baseSubspace o u E).exists_inf_comap y n .snd
  have a := le z (v.map .fst) 1 (le_sup_of_le_left ?_)
  have b := ((le v (near_baseSubspace o u E) 1 (le_sup_of_le_left (by simp))).le_comap.le_inf (le v y .snd (map_le_iff.2 inf_le_right)).le_comap).map .fst
  obtain ⟨_, _, _, -, -, -, -, -, k⟩ := y
  refine squeeze_zero' (.of_forall fun s => mul_nonneg (g.nonneg s) (exc_nonneg ..)) ?_ (a.trans (b.sup .rfl))
  · filter_upwards [k, eventually_short one_pos] with s ⟨_, _, e⟩ ⟨_, _, off⟩
    have k : (Φ.deep u E s).pow κ ≤ N s := le_sup_right.trans e.le
    have l := (pow_le_preimage (K := Φ.deep u E s) o (On.mono (s.2.on_K _) (Set.subset_compl_comm.1 off))).trans (m.preimage_mono k)
    refine mul_le_mul_of_nonneg_left (excess_mono₃ (by simp) (sup_le (map_le_iff.2 fun x h => ?_) l)) (g.nonneg s)
    obtain ⟨x, a, y, b, rfl⟩ := mem_sup.1 (show x ∈ m.graph ⊔ (Φ.deep u E s).pow _ by simpa only [Mat.one_app] using mem_comap.1 h.1)
    have c := sub_mem (mem_comap.1 h.2) (k (mem_pow.2 fun i => mem_pow.1 b (.inr i)))
    refine add_mem (by simpa [Lin.Map.mem_graph.1 a, Pi.sub_def] using c) (mem_comap.2 (l (mem_pow.2 fun i => by simpa using mem_pow.1 b (.inl i))))
  rw [Lin.Sub.map_one]
  intro x h
  obtain ⟨w, r⟩ := mem_map_fst.1 ((Φ.lat_embed_map m.graph .fst).le (by simpa using h.2))
  refine mem_map_fst.2 ⟨w, r, rel_comap_snd.2 (le_sup_left (a := lat X) (b := ball E) ⟨?_, map_le_ball .snd (lat_le_ball _) (mem_map_snd.2 ⟨_, r⟩)⟩)⟩
  have e : (sub (Φ.baseSubspaceEmb m.graph)).Rel x w := r.1
  simp only [Hom.map_graph, Lin.Map.rel_graph] at e
  simpa [e] using h.1

variable (Φ S p) in
structure Terms (X : Φ.Star.Sub ι) where
  k : ℕ → Type
  [finite (n) : Finite (k n)]
  m (n) : L.Map ι (k n)
  J (n) : L.Sub (k n)
  u : Posn
  countable : S.Countable
  mem (n) : Θ.field (J n)
  on_m (n) : On S (m n).graph
  on_J (n) : On S (J n)
  eq : X = Φ.pow.lim fun n => (Φ.baseSubspaceEmb.onMap (m n)).preimage (Φ.far (fun t => Θ.tr t (J n)) u)
  integral (n) (x : Local Φ p) : ∀ θ > 0, pol (x.red θ).toSpec (m n) ≤ 0

attribute [instance] Terms.finite

namespace Terms
variable {X : Φ.Star.Sub ι} (T : Φ.Terms S p X)

def AtLeast (t : Posn) (θ : ℝ) (g : Mat μ ι) (r : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∀ (x : Local Φ p) m, HasValue (x.red θ).toSpec (T.m n) m →
  r - ε ≤ exc ⊤ ((m.preimage (x.red θ (Θ.tr (T.u + t) (T.J n)))).comap g)

variable [Q.Saturated] [Q.Interpolation] [HasCopies L]

theorem exists_germ (E) : ∃ Z, Φ.Germ S (redMod E X) Z ∧
    ∀ n u, Φ.Near S u E (lat ((Φ.baseSubspaceEmb.onMap (T.m n)).preimage (Φ.far (fun t => Θ.tr t (T.J n)) T.u))) fun s => Z (n, u, s) := by
  suffices h : ∀ n u, ∃ Z, Φ.Near S u E (lat ((Φ.baseSubspaceEmb.onMap (T.m n)).preimage (Φ.far (fun t => Θ.tr t (T.J n)) T.u))) Z by
    choose Z z using h
    exact ⟨fun s => Z s.1 s.2.1 s.2.2, ⟨_, by rw [limRed_lat, ← T.eq], z⟩, z⟩
  intro n u
  have f := (IsFn.tr (Q := Q) (T.mem n) le_top).add_const (T.u - u); have c := IsFn.const (Q := Q) (P := ⊤) (X := (T.m n).graph) trivial le_top
  have h := (Analytic.far (Φ := Φ) (A := fun t => (T.m n).preimage _) (c.relPreimage f le_top) fun t =>
    (On S).relPreimage (T.on_m n) (Θ.on_tr _ (T.mem n) (T.on_J n))).exists_near u E
  rwa [Φ.far_preimage_baseSubspaceEmb f, Φ.far_add_const fun t => Θ.tr t (T.J n), add_sub_cancel] at h

theorem above {Z} {g : Mat μ ι} (h : T.AtLeast t θ g r) (z : Φ.Germ S (redMod E X) Z) (e : 0 < E) (d : 0 < D) (pos : 0 < θ)
    (le : ∀ (x : Local Φ p) u s, x.red θ (Φ.deep u E s) ≤ x.red θ (Φ.across t u D s)) :
    (Φ.gauge S p).Above (fun s => (reduced θ Z s ⊔ (s.2.red θ (Φ.across t s.1.2.1 D s.1.2.2)).pow ι).comap g) (D * r) := by
  obtain ⟨Y, y, near⟩ := T.exists_germ E
  refine Gauge.Above.anti (fun ε q => eventually_gauge.2 ?_) (((z.le e y le_rfl).sup .rfl).comap g)
  obtain ⟨δ, q, small⟩ := exists_small (fun δ => (2 * D + 1) * δ) (c := ε) (by simpa)
  filter_upwards [h δ q] with n h u
  obtain ⟨N, j, k⟩ := Φ.exists_sections (Θ.tr_mem (T.u - u) (T.mem n)) T.countable (Θ.on_tr _ (T.mem n) (T.on_J n)) d e.le q p u t
  simp only [Θ.tr_tr _ _ (T.mem n), ← add_assoc, sub_add_cancel] at j k
  simp only [add_comm (T.u - u), Φ.far_add_const fun t => Θ.tr t (T.J n), add_sub_cancel] at j
  filter_upwards [k, ((near n u).tendsto_preimage j e.le (T.on_m n)).eventually_le_const q, eventually_short one_pos] with s k near ⟨_, _, off⟩ x
  obtain ⟨m, v⟩ := Reduction.ValuationRanks.Valuations.exists_value (T.integral n x θ pos)
  have o : (On S).HasMap m := by rw [Class.HasMap, ← v]; exact (x.red θ).on (T.on_m n)
  specialize k x θ (m.comp (.ofMat g)).range pos ((o.comp (.ofMat g)).image (On S).top) (le x u s)
  have l := (x.red θ).le_preimage v (pow_le_preimage (K := Φ.across t u D s) (T.on_m n) (On.mono (s.2.on_K _) (Set.subset_compl_comm.1 off)))
  rw [Lax.map_pow, Lax.map_pow] at l
  have w := Φ.weight_nonneg u s
  have b : exc (x.red θ (Y (n, u, s)) ⊔ (x.red θ (Φ.across t u D s)).pow ι) (m.preimage (x.red θ (N s) ⊔ (x.red θ (Φ.across t u D s)).pow _)) ≤
      exc (Y (n, u, s)) ((T.m n).preimage (N s)) := by
    grw [GaussianFoundations.excess_sup_le₂, excess_eq_zero₂.2 (l.trans (m.preimage_mono le_sup_right)), add_zero, ← (x.red θ).excess_spec_le (Y _)]
    exact excess_mono₃ le_rfl (((x.red θ).preimage_le v _).trans (m.preimage_mono le_sup_left))
  grw [← corank_comap_preimage, ← corank_comap_preimage, ← h x m v, excess_triangle₄ ⊤ ((x.red θ (Y (n, u, s)) ⊔ (x.red θ (Φ.across t u D s)).pow ι).comap g), excess_comap_le₄, b] at k
  simp only [gauge, reduced]; linarith

theorem integralOn {a : Φ.Star.Map ι κ} (T : Φ.Terms S p a.graph) (i : a.act (ball 0) ≤ ball 0) (h : ∀ θ > 0, T.AtLeast 0 θ .inr (Nat.card κ)) :
    Φ.IntegralOn S p a := by
  refine ⟨i, fun {D} d => ?_⟩
  obtain ⟨Z, z, -⟩ := T.exists_germ D
  refine z.keeps fun θ t => .of_forall fun ε e => ?_
  have k := (T.above (h θ t) z d d t (by simp [deep, across])).anti (X := fun s => (reduced θ Z s).comap .inr) (.comap (.of_le fun _ => le_sup_left) _)
  have c : exc ⊤ (redMod D a.graph) = Nat.card κ := by simp [exc, Nat.card_sum]
  filter_upwards [k _ (half_pos e), (z.corankTendsto_of_germ (θ := θ) d).below (half_pos e)] with s k l
  rw [c, corank_eq_map_fst_add_comap_inr] at l; linarith

end Terms
end HugePrime
end RankTwoForms.Integers
