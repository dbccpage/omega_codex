import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Lifts.BasedLinesWide
import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.EqualMassCells

noncomputable section
namespace SteinbergForms.Canonical.Folding
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open Cover.Lengths (Reads value)
open Filling.Divisor (std)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {σ : Scales} {ι : Type} [Finite ι] {S U : Set Site}
  {A B : Y.Pt → K.Sub Unit} {g : Equiv.Perm Site} {u v w z : Width} {b c e θ ε : ℝ} {ψ : Cell X.G} {r r' : Reader X} {l : Filter ℝ}
set_option linter.unusedSectionVars false

variable (X σ l) in
def Far : Prop := ∀ u : Width, ∀ e > 0, ∃ z : Width, z.Pos ∧ ∃ b > 0, ∃ T ∈ l, ∀ S : Set Site, S.Countable → ∃ (U B w : _) (_ : Line X U (B : _ → K.Sub Unit) w b e), Disjoint S U ∧
  X.G.vol (w + u) ≤ (1 + e) * X.G.vol z ∧ ∀ θ ∈ T, 0 < θ ∧ ∀ v : Width, (∀ i, e < v i) →
    rk (Y.frame (σ.div z)) * ((1 - e) * (b * θ)) ≤ probe Y (σ.div z) θ B (ball 0) (lat (Y.frame (σ.div v)))

theorem Far.of_based (h : ∀ k ≥ 1, ∀ ε > 0, ∃ η ∈ Set.Ioc 0 ε, ∃ θ > 0, Set.Ici θ ∈ l ∧ Based X σ k (η * k) θ η) : Far X σ l := fun u e e₀ => by
  obtain ⟨C, -, ratio⟩ := X.G.exists_vol_add_le ((fun _ => e) + u)
  obtain ⟨k, one, big⟩ := ((eventually_ge_atTop 1).and (eventually_ge_atTop (C / e))).exists
  have k₀ : 0 < k := by positivity
  have z₀ : Width.Pos fun _ => k := fun _ => k₀
  obtain ⟨η, ⟨η₀, small⟩, t, t₀, m, h⟩ := h k one (e / k) (by positivity)
  obtain ⟨U, B, b, κ, d, ⟨b₀, ⟨ℓ⟩, o, base⟩, full⟩ := h _ Y.countable
  rw [le_div_iff₀ k₀] at small
  refine ⟨_, z₀, b, b₀, _, m, fun S s => ?_⟩
  obtain ⟨g, fix, off⟩ := exists_copy Y.countable ℓ.countable s d
  refine ⟨_, _, (fun _ => k) + fun _ => e, { ℓ.copy fix small with width_le := ℓ.width_le.trans fun _ => by simp; linarith }, off, ?_,
    fun θ le => ⟨t₀.trans_le le, fun v lt => ?_⟩⟩
  · have := (abs_le.1 (ratio (fun _ => k) (by simpa))).2.trans ((div_le_iff₀ (by simpa)).2 (show C ≤ e * _ by rwa [Width.least_const, ← div_le_iff₀' e₀]))
    rwa [sub_le_iff_le_add', div_le_iff₀ (X.G.vol_pos z₀), ← add_assoc] at this
  have θ₀ := t₀.trans_le le
  simp only [Scales.div, Divisor.deg_std] at base
  rw [ℓ.fam.probe_perm_eq_of_fixes_sites fix]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)) (base.le_testValue (u := fun i => σ.scale i * v (σ.swap i)) ℓ.fam (fun y => On.compl (o y) d) θ₀
    (fun i => mul_le_mul_of_nonneg_left (small.trans (lt _).le) (σ.pos i).le) (le_add_of_nonneg_left fun i => (mul_pos (σ.pos i) (e₀.trans (lt _))).le))
  have := Y.gauss.mean.mono fun y => mul_dep_le t₀ le (κ y).lattice (B y)
  simp only [Weight.const_mul] at this
  exact le_of_mul_le_mul_left (by linear_combination this + θ * full + b * t * θ * (le_mul_of_one_le_right η₀.le one).trans small) t₀

theorem Broad.far (h : Broad X σ) (p : 0 < θ) : Far X σ (pure θ) := .of_based fun k one ε z =>
  have k₀ : 0 < k := by positivity
  have q := lt_min z (div_pos p k₀)
  ⟨_, ⟨q, min_le_left ..⟩, _, mul_pos q k₀, (le_div_iff₀ k₀).1 (min_le_right ..), h k k₀ _ q⟩

theorem le_dep {t} (p : 0 < t) (l : t ≤ θ) (M : K.Mod Unit) (i : M ≤ ball 0) (A) : θ * (exc ⊤ A - gens (ball t) (M ⊔ sub A)) ≤ dep θ M (sub A) + t * exc ⊤ A := by
  have a := dep_split (θ := θ) i i (sub A)
  have b := dep_triangle (p.le.trans l) (ball 0) (ball t ⊔ sub A) (M ⊔ sub A)
  have c : dep θ (ball 0) (ball t ⊔ sub A) ≤ t * exc ⊤ A := by
    rw [← dep_ball p.le, dep, dep, ← sup_assoc, sup_eq_right.2 (ball_le_ball l : (ball θ : K.Mod Unit) ≤ _)]
  have d : dep θ (ball t ⊔ sub A) (M ⊔ sub A) ≤ θ * gens (ball t) (M ⊔ sub A) := by
    refine (dep_le_of_le (M' := ball t) (sup_le_sup_left (le_sup_of_le_right le_sup_right) _) (ball_le_ball p.le)).trans ?_
    rw [dep_eq (ball_le_ball p.le)]
    exact (len_mono_right _ (by rw [sup_comm, twist_ball]; exact sup_le_sup_right (ball_le_ball (by linarith)) _)).trans (len_sup_twist_le _ _ (p.le.trans l))
  rw [dep_ball (p.le.trans l)] at a; linarith

theorem Deep.far (h : Deep X σ) : Far X σ atTop := .of_based fun k one ε z => by
  obtain ⟨t, t₀, h⟩ := h k (by positivity) ε z
  obtain ⟨θ, le, big⟩ := ((eventually_ge_atTop t).and (eventually_ge_atTop (t / (ε / 2)))).exists
  have θ₀ := t₀.trans_le le
  rw [div_le_iff₀ (half_pos z)] at big
  refine ⟨ε, ⟨z, le_rfl⟩, θ, θ₀, Ici_mem_atTop _, fun S s => ?_⟩
  obtain ⟨U, B, b, κ, d, is, -, small⟩ := h _ (half_pos z) S s
  obtain ⟨⟨ℓ⟩, r, int, -⟩ := And.intro is.line is.base
  have b₀ := is.pos
  have bdd : Bdd fun y => gens (ball t : K.Mod Unit) ((κ y).lattice ⊔ sub (B y)) :=
    ⟨1, fun _ => (abs_of_nonneg (gens_nonneg ..)).trans_le ((gens_le_rk ..).trans (rk_le_one _))⟩
  have := Y.gauss.mean.mono_ae (f := fun y => (θ - t) * b - θ * (gens (ball t) ((κ y).lattice ⊔ sub (B y)) + (b - exc ⊤ (B y))))
    (g := fun y => dep θ (κ y).lattice (sub (B y))) (int.vanishes.ae.mono fun y i => by
      linear_combination le_dep t₀ le (κ y).lattice (by simpa using i) (B y) + t * ℓ.corank y)
  rw [Weight.map_sub, PairedFactors.mean_const, Weight.const_mul] at this
  exact ⟨U, B, b, κ, d, is, by linear_combination this + θ * small + b * big⟩

theorem fills (p : X.Pack v (σ.div v)) (ℓ : Line X U B w b e) (d : Disjoint p.R.sites U) (z₀ : z.Pos)
    (h : rk (Y.frame (σ.div z)) * ((1 - e) * (b * θ)) ≤ probe Y (σ.div z) θ B (ball 0) (lat (Y.frame (σ.div v)))) : (Scales.reader p z).Fills B θ b (X.G.vol z) e := by
  refine ⟨Scales.size_eq p z₀, ?_⟩
  have := rk_nonneg p.Q
  rw [(Scales.reader p z).length_eq_probe_of_disjoint_sites ℓ.fam ℓ.countable le_rfl d (lies_ball ..)]
  dsimp only [Reader.R]
  grw [← h, σ.rk_frame X z₀, Scales.unit_eq p]
  exact le_of_eq (by ring)

theorem mean_excess_le {A' B'} (a : Reads Y A A') (b : Reads Y B B') (h : ∀ᶠ θ in atTop, (Y.gauss.mean fun y => dep θ (sub (A y)) (sub (B y))) ≤ θ * ε) :
    (Y.gauss.mean fun y => exc (A y) (B y)) ≤ ε := by
  obtain ⟨E, z⟩ : ∃ E, 0 < rk (Y.frame E) := ⟨_, Y.rk_frame_pos Divisor.ample_std⟩
  have key (θ p) := a.weighs.dep_jets (θ := θ) b.weighs p E
  refine le_of_mul_le_mul_left ?_ z
  rw [← a.excess_eq_gauss_mean b, ← a.excess_tensor_jets E b]
  generalize Y.gauss.jets E = J at key ⊢
  have l : A'.tens J ≤ J.right Unit := inf_le_right
  rw [excess_eq_rank_sub_rank_inf₂, Lin.Sub.tens.eq_1 B', inf_comm (B'.left _), ← inf_assoc, inf_eq_left.2 l, ← excess_eq_rank_sub_rank_inf₂]
  refine le_of_tendsto (tendsto_excMod_atTop _ _) ((h.and (eventually_gt_atTop 0)).mono fun θ ⟨h, p⟩ => ?_)
  have le : dep θ (sub (A'.tens J)) (sub (B'.left _)) ≤ dep θ ((sub J).right Unit ⊓ (ball θ ⊔ sub A').left _) ((sub B').left _) := by
    rw [Lax.map_left, Lin.Sub.tens, Hom.map_inf, Lax.map_left, Lax.map_right, inf_comm]; gcongr; exact le_sup_right
  rw [excMod, div_le_iff₀ p, sup_comm, lat, ← dep]
  linear_combination le + key θ p + rk (Y.frame E) * h

theorem transfer {A : Y.Pt → K.Sub ι} (h : Pair (S ∪ U) r r' g) (ℓ : Line X U B w b e) (s : S.Countable) (off : Disjoint S U) (p : 0 < θ) (fill : r.Fills B θ b c e)
    (fill' : r'.Fills B θ b c e) (c₀ : 0 < c) (b₀ : 0 < b) (a : Fam Y S A) (t : r.Thin ψ) (t' : r'.Thin ψ)
    (few : exc ⊤ (joint r r' g ψ fun y => A y ⊔ (B y).pow ι) ≤ r.R.unit * c * b * (r'.R.unit * ψ.area) * ((Y.gauss.mean fun y => exc ⊤ (A y)) + ε))
    {H N M} (k : Weighs Y H N) (oH : ∀ y, Lies S (H y)) (i : M ≤ ball 0) (m : Lies (r'.R.sites ∪ S) M) (l : (wide ι r'.ρ).act M ≤ N.left _) :
    (Y.gauss.mean fun y => dep θ M (sub (A y ⊔ (r'.Z ψ y).pow ι))) ≤
      r'.R.unit * ψ.area * ((Y.gauss.mean fun y => dep θ (H y) (sub (A y))) + θ * (ε + 2 * Nat.card ι * e)) := by
  have x := h.le_length ℓ s off p fill t'.1 a i m
  have y := h.symm.le_length_ball ℓ s off p fill' t.2 a
  have := h.symm.fresh; have := h.off'; have := a.on; have := ℓ.fam.on; have := r.R.unit_pos; have := r'.R.unit_pos; have := ψ.area_nonneg
  have z := r'.length_le p k ((a.inl.sup ℓ.fam.pow.inr).inl.sup (h.symm.fam t.2).pow.inr) i l
  have q y : dep θ (H y) (sub (A y ⊔ (B y).pow ι ⊔ (perm g⁻¹ (r.Z ψ.star y)).pow ι)) ≤ r.R.unit * ψ.area * b * dep θ (H y) (sub (A y)) := by
    have := dep_nonneg θ (H y) (sub (A y))
    grw [dep_pad p.le ((h.symm.fam t.2).on y), dep_pad p.le (ℓ.fam.on y), r.excess_top_perm_eq t.2, Cell.area_star, ℓ.corank, ← mul_assoc]
  grw [fill'.size, Y.gauss.mean.mono q, Weight.const_mul] at z
  rw [Cell.area_star] at y
  refine le_of_mul_le_mul_left ?_ (show 0 < r.R.unit * c * b by positivity)
  linear_combination x + y + z + θ * few + (core r r' g ψ (fun y => A y ⊔ (B y).pow ι) p i).2

theorem IsExpr.exists_off (f : IsExpr X A) (s : S.Countable) (u : U.Countable) (d : Disjoint S U) (o : ∀ y, On U (A y)) (z : 0 < ε) :
    ∃ (κ : Type) (_ : Fintype κ) (T : κ → Stalk K X.G X.P) (χ : κ → Cell X.G) (R V : _), Set.Countable V ∧ Disjoint S V ∧ U ⊆ V ∧
      (∀ k, X.V.Fits (T k) (χ k)) ∧ (∀ k, (T k).sites ⊆ V) ∧ On V (R : K.Sub (κ × Unit ⊕ Unit)) ∧ ∀ᶠ d in 𝓝 0,
        (Y.gauss.mean fun y => dist (R.relImage (Stalk.block T (fun k => Cell.lower (χ k) d) (X.pt y))) (A y)) ≤ ε := by
  obtain ⟨κ, _, T, χ, R, m, l⟩ := f _ (half_pos z)
  obtain ⟨V, v, r⟩ := exists_on R
  have c := v.union (Set.countable_iUnion fun k => (T k).countable)
  obtain ⟨g, fix, k⟩ := exists_perm_disjoint u c s d
  refine ⟨κ, .ofFinite _, fun k => (T k).move g, χ, perm g R, _, u.union (c.image g), d.union_right k, by simp, fun k => X.move (m k) g,
    fun k => (Set.image_mono fun _ m => .inr (Set.mem_iUnion_of_mem k m)).trans Set.subset_union_right, On.inr (On.image (On.inl r) g), ?_⟩
  filter_upwards [X.near_block m (half_pos z)] with δ near
  refine (Y.gauss.mean.mono (g := fun y => ε / 2 + dist (R.relImage (Stalk.block T χ (X.pt y))) (A y)) fun y => ?_).trans (by rw [Weight.map_add, PairedFactors.mean_const]; linarith)
  have q : (perm g R).relImage (Stalk.block (fun k => (T k).move g) (fun k => (χ k).lower δ) (X.pt y)) =
      perm g (R.relImage (Stalk.block T (fun k => (χ k).lower δ) (X.pt y))) := by simp [Stalk.block]
  rw [q]; nth_rw 1 [← On.fixed (o y) fix]; rw [Emb.dist_eq]
  exact (dist_triangle ..).trans (add_le_add ((dist_relImage R R _ _).trans (by simpa using near (X.pt y))) le_rfl)

theorem Far.values (W : Far X σ atTop) (packs : X.Packs σ.div) : Values X σ := fun {v} p U A M u d fam f oM jets ε pos => by
  obtain ⟨η, η₀, tiny⟩ := exists_pos_mul_lt pos (p.R.unit * 3)
  obtain ⟨κ, _, T, χ, R, S, s, dS, le, mem, on, oR, near⟩ := f.exists_off p.R.countable u d fam.on η₀
  have v₀ : v.Pos := p.width_eq ▸ p.R.width_pos
  obtain ⟨e, e₀, -, small, lt⟩ := exists_small v₀ (5 * Nat.card κ + 4) η₀
  obtain ⟨δ, δ₀, near, near'⟩ := (near.and (eventually_all.2 fun k => X.near (mem k) e₀)).exists_gt
  obtain ⟨t, t₀, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_all.2 fun k =>
    eventually_ge_atTop ((T k).width i + X.V.bound * (χ k).peak i))).exists
  obtain ⟨q, dq⟩ := packs (fun _ => e + 2 * t) (fun _ => by positivity) S s
  obtain ⟨z, z₀, b, b₀, Θ, large, W⟩ := W (v + fun _ => e + 4 * t) e e₀
  obtain ⟨V, B, w, ℓ, dV, vol, W⟩ := W _ (s.union (p.R.countable.union q.R.countable))
  have fill (θ m) := fills q ℓ (by sites) z₀ ((W θ m).2 _ fun _ => by linarith)
  have fill' (θ m) := fills p ℓ (by sites) z₀ ((W θ m).2 _ lt)
  obtain ⟨g, h, -⟩ := exists_pair (r := Scales.reader q z) (r' := Scales.reader p z) (s.union ℓ.countable) s
    (by have := p.sites_eq.ge; have := q.sites_eq.le; dsimp only [Reader.R]; sites) (by dsimp only [Reader.R]; sites)
  obtain ⟨θ, m⟩ := nonempty_of_mem large
  have dY : Disjoint Y.sites S := dS.mono_left (Scales.reader p z).subset
  have a : Fam Y S fun y => R.relImage (Stalk.block T (fun k => (χ k).lower δ) (X.pt y)) :=
    (((Fam.pi fun k => (X.fam (X.lower (mem k) δ) (dY.mono_right (on k))).mono (on k)).comap _).inf (.const oR dY)).map _
  filter_upwards [(Scales.reader q z).thin, (Scales.reader p z).thin, h.excess_sup_pow_le_mean_excess_add (v := fun _ => t) ℓ s (by sites) (W θ m).1 (fill θ m) mem on oR δ₀ near' (X.G.vol_pos z₀) b₀ e₀
    (fun i => ⟨t₀.le, by simp [Reader.R, q.width_eq]; linarith, by simp [Reader.R, p.width_eq, q.width_eq]; linarith, big i⟩) vol rfl] with ψ t t' few
  obtain ⟨G, hG⟩ : ∃ G : _ → _, ∀ y, R.relImage (Stalk.block T (fun k => (χ k).lower δ) (X.pt y)) = G y := ⟨_, fun _ => rfl⟩
  simp only [hG] at few a near
  have := p.R.unit_pos; have := ψ.area_nonneg
  have fix s m := h.fix s (.inl m)
  have moved (y) : G y ⊔ perm g ((Scales.reader p z).Z ψ y) = perm g (G y ⊔ p.Z ψ y) := by rw [Hom.map_sup _ (G y), On.fixed (a.on y) fix]; rfl
  have off := h.apart.mono_left (Scales.reader q z).subset
  have main := mean_excess_le (ε := p.R.unit * ψ.area * (2 * η)) (.const (X := perm g M) (On.compl (On.image (On.mono oM (Set.union_subset_union_right _ le)) g)
    (by rw [Set.image_union, Set.EqOn.image_eq_self (s := S) fix]; exact off.union_right dY))) (a.reads.sup ((Scales.reader p z).fam_Z t'.1 off).reads) <|
    mem_of_superset large fun θ m => by
      have θ₀ := (W θ m).1
      have x := transfer h ℓ s (by sites) θ₀ (fill θ m) (fill' θ m) (X.G.vol_pos z₀) b₀ a t t' few fam.reads.weighs (fun y => lies_sub.2 (On.mono (fam.on y) le)) (lat_le_ball M)
        (lies_lat.2 (On.mono oM (Set.union_subset_union_right _ le))) (by
          grw [lat_le_sub, act_sub, ← Lax.map_left]
          exact sub.mono (Lin.Map.image_le_iff.2 ((Scales.reader p z).of_jets jets fam fam fun _ => le_rfl)))
      have y := Y.gauss.mean.mono (f := fun y => dep θ (sub (A y)) (sub (G y))) (g := fun y => θ * dist (G y) (A y)) fun y => by
        grw [dep_sub_le θ₀.le _ (G y) (A y), dep_of_le (inf_le_left.trans le_sup_right), zero_add, excess_le_dist₂, dist_comm]
      rw [Weight.const_mul] at y
      simp only [Set.mem_ofPred, moved, ← move_sub, dep_move]
      simp only [pow_unit, lat, dep_inf_ball, Nat.card_unique, Nat.cast_one] at x
      exact x.trans (by linear_combination p.R.unit * ψ.area * (y + θ * near + θ * small))
  simp only [moved, Emb.excess_hom_eq] at main
  have := Y.gauss.mean.mono (f := fun y => exc M (A y ⊔ p.Z ψ y)) (g := fun y => exc M (G y ⊔ p.Z ψ y) + p.R.unit * ψ.area * dist (G y) (A y)) fun y => by
    have e : 1 - rk (p.Z ψ y) = p.R.unit * ψ.area := by simpa [excess_of_ge₂] using! (Scales.reader p z).excess_top_Z_eq_unit_mul_area t'.1 y
    have o : On Sᶜ (p.Z ψ y) := On.compl ((Scales.reader p z).on_Z ψ y) dS.symm
    grw [excess_triangle₄ _ (G y ⊔ p.Z ψ y), Sheets.Valuations.excess_sup_sup_eq_mul_one_sub_rank (a.on y) (On.mono (fam.on y) le) o, e, excess_le_dist₂ (G y), mul_comm]
  rw [Weight.map_add, Weight.const_mul] at this
  linear_combination this + main + p.R.unit * ψ.area * near + ψ.area * tiny.le

theorem Deep.values (h : Deep X σ) : X.Packs σ.div → Values X σ := h.far.values

end SteinbergForms.Canonical.Folding
