import Gln.Reciprocity.FontaineMazur.Local.Lattice.Main
import Gln.Reciprocity.FontaineMazur.Local.Lattice.GenericGroups
import Gln.Reciprocity.FontaineMazur.Local.Lattice.CellScheme.SmallDefects

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {G : Ground Λ} [Registers G]
  {I J ι : Type} [Fintype ι] [DecidableEq ι] {Q : Classes K ι} {S : Scale I} {S' : Scale J} {R V V' : I → Type}
  [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, Fintype (V i)] [∀ i, Fintype (V' i)] {M : I → ℕ} [∀ i, NeZero (M i)]
  {X : ∀ i, Setting T G Q (R i) (M i)} {D D' : ∀ i, Set (Digit (R i) (M i))} {N N' : Bool → ∀ i, Ideal (R i)} {kind : Bool}
  {C : ∀ i, Probe T (V i)} {C' : ∀ i, Probe T (V' i)} {x y x' y' g g' : I → Pt K}
  {Z Z' : ∀ i, G.points.Point (Reg ι (R i) (M i))}

section

open Registers

variable {V A : Type} [Fintype V] [Finite A] [Nonempty A] {C : Probe T V} {e a b : ℝ} {h h' : RealFiltration G.Sub} {w w' : V → RealFiltration G.Sub}

variable (G) in
theorem exists_perm_dist (σ : Equiv.Perm (A × A)) : ∃ g, ∀ x y : G.points.Point A,
    dist (G.points.relabel σ (G.points.sum x 0)) (G.points.sum y 0) = dist ((G.perm g).filt x.filt) y.filt := by
  obtain ⟨g, eq⟩ : ∃ g : Discrete.LocalPerm, ∀ x : Point G A, (Point.sum x (0 : Point G A)).filt = g • x.filt :=
    ⟨(Placement.std A 0).mover (Placement.std (A × A) 0).fst, fun x => by
      change x.read _ ∔ (G.perm _).filt 0 = _
      simp [Point.read]⟩
  refine ⟨g⁻¹ * (Placement.std (A × A) 0).perm σ * g, fun x y => ?_⟩
  rw [← (G.perm g).dist_filt]
  change dist (Point.relabel σ (Point.sum x 0)).filt (Point.sum y (0 : Point G A)).filt = dist (g • (g⁻¹ * (Placement.std (A × A) 0).perm σ * g) • x.filt) (g • y.filt)
  simp only [Point.filt_relabel_perm, eq, mul_smul, smul_inv_smul]

theorem Probe.Agree.of_dist_le (k : C.Agree e h' w') (f : Embedding G.toBundle G.toBundle) (le : dist (f.filt h) h' ≤ a)
    (le' : ∀ k, dist (f.filt (w k)) (w' k) ≤ b) : C.Agree (e + (a + b)) h w := fun u hu => by
  grw [add_mul, ← k (fun k => f.filt (u k)) (by simpa using hu), totalSize, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k m => ?_
  have hδ : 0 ≤ C.depth k := C.apart.nonneg k m
  have := size_nonneg hδ
  have p := Scheme.abs_pairing_sub_le_dist hδ (f.filt (u k)) (f.filt h) h'
  have q := Scheme.abs_pairing_sub_le_dist hδ (f.filt (u k)) (f.filt (w k)) (w' k)
  grw [f.norm_filt, hu k, one_mul, le, f.pairing_filt hδ] at p
  grw [f.norm_filt, hu k, one_mul, le' k, f.pairing_filt hδ, abs_sub_comm] at q
  grw [abs_sub_le _ (pairing (C.depth k) (f.filt (u k)) (w' k)), q, abs_sub_le _ (pairing (C.depth k) (f.filt (u k)) h'), p]
  linarith

theorem Probe.Agree.sum_le {h : G.points.Point A} {u w : V → G.points.Point A} (k : C.Agree e h.filt fun k => (w k).filt)
    (pos : 0 < totalSize C.depth) (ha : 0 < a) (le : ∀ k, ‖u k‖ ≤ a) :
    ∑ k, share C.depth k * |(G.pairingAt (C.depth k)).pair (u k) h - (G.pairingAt (C.depth k)).pair (u k) (w k)| ≤ e * a := by
  have coe := Real.coe_toNNReal _ (inv_nonneg.2 ha.le)
  have := k (fun k => a⁻¹.toNNReal • (u k).filt) fun k => by rw [EuclideanCone.norm_smul, coe, inv_mul_le_one₀ ha]; exact le k
  grw [← (div_le_iff₀ pos).2 this, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun k m => le_of_eq ?_
  obtain z | p := (C.apart.nonneg k m).eq_or_lt
  · simp [share, Probe.depth, ← z]
  have := size_pos p
  rw [G.pairingAt_pair p, G.pairingAt_pair p, pairing_smul_left p.le, pairing_smul_left p.le, ← sub_div, ← mul_sub, abs_div, abs_mul, coe,
    abs_of_pos this, abs_of_pos (inv_pos.2 ha), share]
  field_simp

end

variable [Nonempty ι]

theorem Admits.congruent (h : Admits S X D N) (b : IsBox S X D kind x y Z) {j : I → ℕ} {top : I → ℝ} (hj : ∀ i, 0 < j i)
    (fits : ∀ i, (C i).Fits (X i).bad (X i).gauge (j i) (top i)) (rep : ∀ i k, -1 ≤ ((C i).rep k).u) (low : S.Small fun i => top i - (x i).u)
    (total : ∀ i, exp (top i) ≤ (1 + log (Nat.card (Reg ι (R i) (M i)))) * totalSize (C i).depth)
    {u W : ∀ i, V i → G.points.Point (Reg ι (R i) (M i))}
    (b' : IsBox (S.comap Sigma.fst) (fun l : Σ i, V i => X l.1) (fun l => D l.1) kind (fun l => (C l.1).rep l.2 * x l.1) (fun l => y l.1) fun l => W l.1 l.2)
    (hu : (S.comap Sigma.fst).Bounded fun l : Σ i, V i => ‖u l.1 l.2‖ ^ 2) : S.Small fun i => ∑ k, share (C i).depth k *
      |(G.pairingAt ((C i).depth k)).pair (u i k) (Z i) - (G.pairingAt ((C i).depth k)).pair (u i k) (W i k)| := by
  obtain ⟨κ, m⟩ := h.exists_isMarking kind
  obtain ⟨c, hc, pos, ge⟩ := ((low.add h.far).max (b.small.add (h.far.const_mul 4))).exists_nonneg
  simp only [max_le_iff] at ge
  have two i := (X i).two_le
  have each i := (X i).node kind (κ i) (x i * .central (c i)) (y i) (fun w => (X i).eta kind (κ i) w (y i)) (fun _ => rfl) (C i) _ _ (hj i) (fits i)
    (by rw [Pt.mul_u, Pt.central_u]; linarith [ge i, two i]) (by rw [Pt.mul_u, Pt.central_u]; linarith [ge i]) (total i)
  choose w mem hw agree using each
  simp only [Pt.mul_u, Pt.central_u, Set.mem_Icc] at hw
  have t : Tame Q S fun i => (x i)⁻¹ * w i := ⟨by simpa using mem, (hc.add (S.small_const 1)).mono fun i => abs_le.2 (by
    rw [Pt.mul_u, Pt.inv_u]; constructor <;> linarith [hw i, pos i])⟩
  have far i k : (y i).u + 3 * (X i).far + 1 ≤ ((C i).rep k * w i).u := by rw [Pt.mul_u]; linarith [hw i, ge i, two i, rep i k]
  obtain ⟨e, he, -, near⟩ := m.exists_dist_le h (x := fun i k => (C i).rep k * w i) far
  have one := (h.carries (Z' := fun i => (X i).eta kind (κ i) (w i) (y i)) b t tame_one (by
    simpa using m.isBox (x := w) (y := y) h.far fun i => by linarith [hw i, ge i, two i])).short
  have h' := h.pull (·.comap (Sigma.fst (β := V)))
  have box := (m.pull (·.comap (Sigma.fst (β := V)))).isBox (x := fun l : Σ i, V i => (C l.1).rep l.2 * w l.1) (y := fun l : Σ i, V i => y l.1) h'.far
    fun l => by linarith [far l.1 l.2]
  have moved := h'.carries (Z' := fun l : Σ i, V i => (X l.1).eta kind (κ l.1) ((C l.1).rep l.2 * w l.1) (y l.1)) b' (t.comap _) tame_one
    (by simpa [mul_assoc] using box)
  obtain ⟨a, ha, -, le⟩ := exists_short_bound moved.short
  obtain ⟨B, n, hn, bound⟩ := hu
  have hB : S.Bounded fun i => max (n i + B * S.size i) 1 := ⟨|B|, (hn.max (S.small_const 1)).mono fun i => by
    have := mul_le_mul_of_nonneg_right (le_abs_self B) (S.size_nonneg i)
    have := mul_nonneg (abs_nonneg B) (S.size_nonneg i)
    rw [sub_le_iff_le_add, max_add]; exact max_le_max (by linarith) (by linarith)⟩
  refine (((he.add (S.short_const 1)).add (one.add ha)).mul_sqrt hB).mono fun i => ?_
  obtain ⟨σ, eq⟩ := exists_perm_dist G (whitehead ((X i).move kind ((x i)⁻¹ * w i) 1) ((X i).move kind ((x i)⁻¹ * w i)⁻¹ 1⁻¹))
  have k := agree i (fun k => (X i).eta kind (κ i) ((C i).rep k * w i) (y i)) (e i) fun k v ne => near i k _ (by
    simpa only [one_mul] using (gauge_dist_conj _ 1 (w i) _ _).trans_lt (fits i k v ne).2.2.2)
  exact (k.of_dist_le (w := fun k => (W i k).filt) (G.perm σ) (eq (Z i) _).ge fun k => (eq (W i k) _).ge.trans (le i k)).sum_le
    (pos_of_mul_pos_right ((exp_pos _).trans_le (total i)) (by positivity)) (by positivity)
    fun k => le_sqrt_of_sq_le (le_max_of_le_left (sub_le_iff_le_add.1 (bound ⟨i, k⟩)))

abbrev Probe.PositiveDepthCell {V : Type} [Fintype V] (C : Probe T V) := {k // C.depth k ≠ 0}

variable {q : I → ℝ} {u : ∀ i, G.points.Point (Reg ι (R i) (M i))}

theorem IsSystem.maps_traces (s : IsSystem S X C x y) (far : S.Small fun i => (X i).far) (traces : TracesMap S X q D D') (t : Tame Q S g)
    (ex : ∀ i, x i = y i * .central (q i) * g i) :
    (S.comap Sigma.fst).Maps (fun j : Σ i, (C i).PositiveDepthCell => scale ((X j.1).ρ (g j.1) * (X j.1).ρ ((x j.1)⁻¹ * (C j.1).rep j.2 * y j.1)).trace)
      (fun j => D j.1) fun j => D' j.1 := by
  let J := Σ i, (C i).PositiveDepthCell
  choose v ne using fun j : J => Probe.exists_fn_ne j.2.2
  obtain ⟨_, fits, -⟩ := s.fits
  have hp {f} (h : S.Small f) : (S.comap fun j : J => j.1).Small fun j => f j.1 := h.comap _
  have one := s.tame.pull (p := fun j : J => (⟨j.1, j.2.1⟩ : Σ i, V i)) (small_cell hp fun j => j.2.1)
  have two := (t.pull hp).mul one
  have lt (j : J) : (X j.1).gauge.dist (g j.1 * ((x j.1)⁻¹ * (C j.1).rep j.2 * y j.1)) ((y j.1 * .central (q j.1))⁻¹ * T.frob (v j) * y j.1) < 1 := by
    have := (gauge_dist_conj _ (y j.1 * .central (q j.1))⁻¹ (y j.1) _ _).trans_lt (s.dist_lt (ne j))
    convert this using 2; rw [ex]; group
  have three := two.near (X := fun j : J => X j.1) lt
  refine Within.of_eq (two.maps_trace (X := fun j : J => X j.1) (hp far) lt (traces J _ _ hp v (fun j => y j.1) _
    (fun j => ⟨(fits _ _ _ (ne j)).1, (fits _ _ _ (ne j)).2.1⟩) (fun _ => rfl) three.mem three.small)) fun j _ => ?_
  dsimp only; rw [(X j.1).map_mul (t.mem j.1) (one.mem j)]

theorem Admits.inner_info (h : Admits S X D N) (b : IsBox S X D true x y Z) (approx : S.IsApprox D') (traces : TracesMap S X q D D')
    (t : Tame Q S g) (ex : ∀ i, x i = y i * .central (q i) * g i) {κ' : ∀ i, Reg ι (R i) (M i) → ℕ} {A} (gauge : S.IsGauge κ' A)
    (le : S.Maps (fun _ m => m) (fun i => figure false ((X i).ρ (g i)) (D' i)) A) (hu : S.Bounded fun i => ‖G.points.info (κ' i)‖ ^ 2) :
    S.Small fun i => -⟪G.points.info (κ' i), Z i⟫ := by
  obtain ⟨V, _, C, s, b⟩ := b
  obtain ⟨cls, κ, k, -, b'⟩ := h.exists_gradedSystem s true
  let J := Σ i, (C i).PositiveDepthCell
  have hp {f} (h : S.Small f) : (S.comap fun j : J => j.1).Small fun j => f j.1 := h.comap _
  have one := s.tame.pull (p := fun j : J => (⟨j.1, j.2.1⟩ : Σ i, V i)) (small_cell hp fun j => j.2.1)
  have maps := maps_line_hyperplane (D := fun j : J => D j.1) (approx.pull hp) (one.mild (X := fun j : J => X j.1) (hp h.far)) ((t.mild h.far).pull hp)
    (Within.of_eq (s.maps_traces h.far traces t ex) fun _ _ => by dsimp only; rw [Matrix.trace_mul_comm])
  have sharp := Maps.trans (θ := fun _ x => x) (K := fun j : J => almostKer (κ j.1 j.2.1))
    (Within.pull (p := fun j : J => (⟨j.1, j.2.1⟩ : Σ i, V i)) (k.sharp rfl) (small_cell hp fun j => j.2.1)) isAlmostHom_id
    (maps.trans isAlmostHom_id (Within.pull le hp))
  have inner := IsSharp.small_inner G.points sharp (fun j => k.isGauge.uniform ⟨j.1, j.2.1⟩) (gauge.pull hp)
  obtain ⟨e, small, bound⟩ := inner.const_mul (Fintype.card (ι × ι))
  refine (small.add ((b.short b').mul hu)).mono fun i => ?_
  have a := le_inner_bary (C i).apart (z := fun k => datum G.points (Fintype.card (ι × ι)) true (G.points.noise (κ i k))) (e := -e i)
    (s.pos i) (htLE_info (κ' i)) fun k ne => by
      have := bound ⟨i, k, ne⟩
      rw [datum, EuclideanCone.inner_smul_right, EuclideanCone.inner_comm, NNReal.coe_natCast]
      dsimp only at this; linarith
  have c := G.points.innerPairing.abs_pair_sub_le_right (G.points.info (κ' i)) (Z i)
    (bary (C i).apart fun k => datum G.points (Fintype.card (ι × ι)) true (G.points.noise (κ i k)))
  simp only [Points.innerPairing_pair, abs_le] at c
  linarith

variable [mod : S.Moderate fun i => Reg ι (R i) (M i)]

theorem Admits.diagonal (h : Admits S X D N) (b : IsBox S X D kind x y Z) (t : Tame Q S g) (ex : ∀ i, x i = y i * g i)
    (r : S.Represents (P := fun _ => G.points) u fun i => figure (!kind) ((X i).ρ (g i)) (D i)) (ht : ∀ i, HtLE (u i).filt 0) :
    S.Small fun i => -G.points.mass (bif kind then Z i else u i) - ⟪u i, Z i⟫ := by
  obtain ⟨V, _, C, s, b₀⟩ := id b
  obtain ⟨cls, κ, k, -, b'⟩ := h.exists_gradedSystem s kind
  let J := Σ i, (C i).PositiveDepthCell
  have hp {f} (h : S.Small f) : (S.comap fun j : J => j.1).Small fun j => f j.1 := h.comap _
  have := mod.comap fun j : J => j.1
  have mild := (s.tame.pull (p := fun j : J => (⟨j.1, j.2.1⟩ : Σ i, V i)) (small_cell hp fun j => j.2.1)).mild (X := fun j : J => X j.1) (hp h.far)
  have traces := s.maps_traces h.far h.traces t fun i => (ex i).trans (congrArg (· * g i) (mul_one _).symm)
  have z := (k.isGauge.pull (p := fun j : J => (⟨j.1, j.2.1⟩ : Σ i, V i)) (small_cell hp fun j => j.2.1)).represents (P := fun _ => G.points)
  have r' := r.pull hp
  obtain ⟨e, small, bound⟩ : (S.comap fun j : J => j.1).Small fun j => -G.points.mass (bif kind then Z j.1 else u j.1) -
      ⟪u j.1, datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ j.1 j.2.1))⟫ := by
    cases kind
    · have := r'.isSharp.le_inner z.isCrudeSubgroup (r'.arrow z isAlmostHom_id (maps_line_hyperplane (h.digits.approx.pull hp) ((t.mild h.far).pull hp) mild traces))
      refine (this.const_mul (Fintype.card (ι × ι))).mono fun j => ?_
      rw [datum, G.points.inner_coneAdd_neg, EuclideanCone.inner_smul_right, G.points.inner_coneAdd_whole, NNReal.coe_natCast, cond_false]
      dsimp only; linarith
    · have := z.isSharp.le_inner r'.isCrudeSubgroup (z.arrow r' isAlmostHom_id (maps_line_hyperplane (h.digits.approx.pull hp) mild ((t.mild h.far).pull hp)
        (Within.of_eq traces fun _ _ => by dsimp only; rw [Matrix.trace_mul_comm])))
      refine (((this.const_mul (Fintype.card (ι × ι))).add (hp (h.mass b))).add (small_cell hp (fun j => j.2.1) k.mass)).mono fun j => ?_
      grw [← neg_le_abs, ← le_abs_self]
      dsimp only [datum, cond_true]
      rw [EuclideanCone.inner_smul_right, G.points.mass_smul, NNReal.coe_natCast, EuclideanCone.inner_comm]
      linarith
  refine (small.add ((b₀.short b').mul r.bounded)).mono fun i => ?_
  have a := le_inner_bary (C i).apart (z := fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ i k)))
    (e := -G.points.mass (bif kind then Z i else u i) - e i) (s.pos i) (ht i) fun k ne => sub_le_comm.1 (bound ⟨i, k, ne⟩)
  have c := G.points.innerPairing.abs_pair_sub_le_right (u i) (Z i)
    (bary (C i).apart fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ i k)))
  simp only [Points.innerPairing_pair, abs_le] at c
  linarith

end FontaineMazurTheory.Local.Lattice
