import Gln.GaussianModel.RankTwo.SecondReduction.Frames.ThinCollisions
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.RotationInvariance
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.FramesAtLargePrime
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Statement
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.Limit.AbstractLeaf

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Orbits ValuedField Filter Topology Finset MeasureTheory
open Lattices hiding move
open Points.Far (rank Chart)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] {P : F.Chart} {A : F.Pt → F.K.Sub Unit}
  {B : Bounds} {b r η : ℝ}

variable (P A b) in
def LongDegree : Prop := ∀ (v : ℕ) (M m : ℝ), ∀ η > 0, ∃ ε > 0, ∀ᶠ g in Leaf.long, ∀ D, Thin ε D → mass D ≤ m →
  (P.cover P.agrees P.origins).Bezout (fun θ => P.values A (g * slide θ)) (v := v) (fun _ => ⊤) M
    (rank A g * (v + b) + η - ∫ θ in Adele.cell 1, (row P).torsion (fun k => A (F.fixed (g * slide θ) k)) D (rank A g))

theorem longDegree {σ d} (h : P.Sharp A σ d) (s : P.System A B) (t : Tendsto (rank A) Leaf.long (𝓝 σ)) (l : d ≤ σ * b) : LongDegree P A b := fun v M m η p => by
  obtain ⟨ε, e, k⟩ := h.bezout (v := v) s t P.points_pt P.agrees P.origins M m (half_pos p)
  refine ⟨ε, e, ?_⟩
  filter_upwards [k, (t.mul_const b).eventually_const_le (sub_lt_self _ (half_pos p))] with g k r D thin n j γ q
  exact (k D thin n j γ q).mono fun _ k => k.mono fun _ k u a b => (k u a b).trans (add_le_add_left (sub_le_sub_right (by linarith) _) _)

theorem mostly_rank (l : Long (row P) (fun g k => A (F.fixed g k)) (rank A)) (h : HasShare (row P) (fun g k => A (F.fixed g k)) ⊤ r) (p : 0 < η) :
    Mostly η (|rank A · - r|) := by
  obtain ⟨n, h, z⟩ := ((l.shares h p).and (eventually_ne_atTop 0)).exists
  simpa [exc, fun g => (l.hasJets g).rk_jets (κ := Fin n) n.cast_nonneg (by simp), z] using h

variable {J : Type} {A' : J → F.Pt → F.K.Sub Unit} {E : SubField F.K.Res} {N : P.Leaves A' E} (x : N.Has A) (s : P.System A B) {S : Set Site} (c : S.Countable)
  (d : Disjoint P.low.sites S) (a : ∀ z, On S (A z))

theorem hasDegrees {n : G → ℝ} {D : G → ℕ →₀ ℝ} {k : ℝ} (h : LongDegree P A b) (r0 : 0 < r) (low : ∀ᶠ g in Leaf.long, r ≤ rank A g) (t : Tendsto D Leaf.long (fine ℕ k))
    (le : ∀ g, rank A g * b ≤ rank A g * n g + ∫ θ in Adele.cell 1, (row P).torsion (fun k => A (F.fixed (horo (mark g) θ) k)) (D g) (rank A (horo (mark g) θ))) :
    (x.marked s c d a).HasDegrees n := fun η p v M => by
  have q : 0 < r * η / 3 := by positivity
  obtain ⟨ξ, ξ0, small⟩ := exists_pos_mul_lt q M
  obtain ⟨ε, e, u⟩ := h v (v / ξ) k _ q
  have base : Tendsto (fun g => horo (mark g) 0) Leaf.long Leaf.long := tendsto_comap_iff.2 (tendsto_comap.congr fun g => by simp [mark_horo (mark_ne_zero g)])
  filter_upwards [low, base.eventually u, t.eventually (fine_thin e)] with g low u ⟨thin, m⟩
  have le := le g
  have eq (θ) : horo (mark g) θ = horo (mark g) 0 * slide θ := by rw [← horo_add, zero_add]
  generalize horo (mark g) 0 = y at eq u
  have turn := (horo_mark g).symm.trans (eq _)
  generalize n g = n, D g = D, angle g = φ at *
  subst turn m
  simp only [eq, Chart.rank_lower s] at le low
  rw [funext ((x.marked s c d a).fn_lower y φ)]
  refine nearly_rotate (x.nearly s c d a ?_) (N.leaf.jets_size ((x.marked s c d a).isJets y)) _
  have u := u D thin le_rfl
  obtain rfl | v0 := v.eq_zero_or_pos
  swap; exact (Chart.isSurface s c d a).nearly _ N.moves v0 ξ0 u (by nlinarith)
  obtain ⟨_, u⟩ := (u 0 _ q).exists
  obtain ⟨_, u⟩ := u.exists
  have := (exc_nonneg ..).trans (u ∅ (by simp) (by simp))
  push_cast at this
  intro _ _ (z : (P.cover P.agrees P.origins).Size _ _) _
  refine Cover.bounded_zero (add_nonneg ?_ z.2.choose_spec.nonneg)
  rw [mul_assoc, show Leaf.corank (Cover.along (P.values A) y) = rank A y from ((Chart.isSurface s c d a).marked (P.standard P.agrees P.origins) N.moves).corank_fn y]
  exact mul_nonneg z.corank_nonneg (by push_cast; nlinarith)

theorem hasDegree (h : LongDegree P A b) (t : Tendsto (rank A) Leaf.long (𝓝 r)) (p : 0 < r) : (x.marked s c d a).HasDegree b :=
  hasDegrees x s c d a (D := 0) (k := 0) h (half_pos p) (t.eventually_const_le (half_lt_self p)) (tendsto_iff_eventually.2 fun _ h =>
    have ⟨_, h, e⟩ := ((eventually_fine.1 h).and self_mem_nhdsWithin).exists
    .of_forall fun _ => h 0 (fun _ => ⟨le_rfl, le_of_lt e⟩) rfl) fun _ => le_add_of_nonneg_right
      (integral_nonneg fun _ => Row.torsion_nonneg _ (Chart.rank_nonneg s _))

theorem shortOf_le (Z) (m : ℕ) (g) : (x.marked s c d a).shortOf Z m g ≤ exc ((N.field.incl Z).pow _) (P.jets A m g) := by
  refine le_trans (le_of_le_of_eq (by unfold Leaf.Marked.shortOf; gcongr; exact le_sup_left)
    (congrArg (fun m => exc (Z.pow (Fin m)) ((x.marked s c d a).jet g m)) (Nat.ceil_natCast (R := ℝ) m))) ?_
  rw [← N.field.incl.excess_hom_eq]
  have := ((Chart.isSurface s c d a).system g).jetOf_coe m 0
  simp only [Angle.coe_zero] at this
  refine le_of_eq (congrArg₂ _ (by simp) ?_)
  ext; simp [Leaf.Marked.jet, x.incl_jets, this]

theorem exists_degrees {α β : Type} [Fintype α] [Finite β] {m : ℕ} {Y : α → F.K.Mod Unit} {o : α → G → ℝ} {δ : α → ℝ} {Z : β → α → N.field.lin.Sub Unit}
    {σ : β → α → ℝ} (l : Long (row P) (fun g k => A (F.fixed g k)) (rank A)) (deg : LongDegree P A b) (r0 : 0 < r)
    (rank_lim : Tendsto (rank A) Leaf.long (𝓝 r))
    (top : HasShare (row P) (fun g k => A (F.fixed g k)) ⊤ r) (int : ∀ i, Y i ≤ ball 0) (off : ∀ i, Lies P.low.sitesᶜ (Y i)) (mem : ∀ i g, o i g ∈ Set.Icc (0 : ℝ) m)
    (exp : ∀ i, HasExponent (fun g k => A (F.fixed g k)) (Y i) (o i) (δ i)) (off' : ∀ k i, On P.low.sitesᶜ (Z k i)) (le : ∀ k i, N.field.incl (Z k i) ≤ fib (Y i))
    (share : ∀ k i, HasShare (row P) (fun g k => A (F.fixed g k)) (N.field.incl (Z k i)) (σ k i)) (p : 0 < η) :
    ∃ n t, Leaf.Column.Tame n ∧ Leaf.Column.Tame t ∧ (x.marked s c d a).HasDegrees n ∧ (∀ᶠ R in atTop, ∫ g, r * n g + t g ∂Congruence.Rows.marked R ≤ r * b + η) ∧
      ∀ k, Mostly (2 * ∑ i, δ i + η) fun g => (x.marked s c d a).shortOf (univ.sup (Z k)) m g - t g - ∑ i, σ k i * (m - o i g) := by
  have q := div_pos p three_pos
  have lift (k i) : ∃ U ≤ Y i, Lies P.low.sitesᶜ U ∧ fib U = N.field.incl (Z k i) := by
    obtain ⟨T, u, t, y⟩ := Lies.exists_countable (off i)
    obtain ⟨T', u', t', z⟩ := On.exists_countable (N.field.incl.on (off' k i))
    obtain ⟨X, V, -, -, v, o, l, e⟩ := exists_lift_fresh (t.union t') P.low.countable (Lies.inl y) (On.inr z) (le k i)
    exact ⟨_, l, lies_lat.2 (On.mono o (Set.union_subset (Set.union_subset u u') v.subset_compl_left)), by simpa⟩
  choose U sub lies fibre using lift
  obtain ⟨n, main⟩ := (eventually_all.2 fun k => l.orders (scaled P) (Y := U k) (s := σ k) (o := o) (δ := δ) (fun i => (sub k i).trans (int i)) (lies k)
    (fun i => fibre k i ▸ share k i) (fun i ε e => (exp i ε e).mono fun _ => .imp fun _ => And.imp_right fun h g => le_trans
      (by have := int i; have := sub k i; dsimp only; gcongr) (h g)) m q).exists
  let t (j g) := (row P).torsion (fun k => A (F.fixed g k)) (evenly n (j + 1)) (rank A g)
  have near (u : ℝ) (h : |u| = 1) (ε) (e : 0 < ε) : Mostly ε fun g => u * (rank A g - r) :=
    (mostly_rank l top e).imp fun _ => And.imp_right fun k g => (le_abs_self _).trans (by simpa [h] using k g)
  obtain ⟨j, n', t', lim, tn, tt, big, mean, small⟩ := exists_tame (t := t) (C := n) (δ := ∑ i, δ i + η / 3)
    (f := fun k g => (x.marked s c d a).shortOf (univ.sup (Z k)) m g - ∑ i, σ k i * (m - o i g)) b (fun _ => l.continuous_torsion (evenly_nonneg _ _))
    (fun j g => ⟨Row.torsion_nonneg _ (l.rank_mem g).1, (l.torsion_le (evenly_nonneg _ _) g).trans (mass_evenly _ j.succ_pos).le⟩) l.continuous_rank
    l.rank_lower r0 (by simpa using near 1) (by
      have bdd (i) := Bdd.of_mem (mem i)
      choose C h using fun k => show Bdd fun g => (x.marked s c d a).shortOf (univ.sup (Z k)) m g - ∑ i, σ k i * (m - o i g) by unfold Leaf.Marked.shortOf; fun_prop
      exact (Finite.exists_le C).imp fun _ l k g => (le_of_abs_le (h k g)).trans (l k))
    (eventually_all.2 fun k => ((tendsto_add_atTop_nat 1).eventually (main k)).mono fun _ => .imp fun _ => And.imp_right fun h g => by
      have h := h g m (by simp) (mem · g) (Fin m) (by simp)
      have := shortOf_le x s c d a (univ.sup (Z k)) m g
      simp only [fibre, ← Hom.map_finsetSup] at h
      dsimp only [t]; linarith) q
  exact ⟨n', t', tn, tt, hasDegrees x s c d a deg (half_pos r0) (rank_lim.eventually_const_le (half_lt_self r0))
    ((tendsto_evenly n.cast_nonneg).comp ((tendsto_add_atTop_nat 1).comp lim)) big,
    mean.mono fun _ h => by linarith, fun k => (small k).imp fun _ h => ⟨h.1.mono (by linarith), fun g => (sub_right_comm ..).trans_le (h.2 g)⟩⟩

end RankTwoForms.Integers.Frames
