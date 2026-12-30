import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.Defs
import Gln.Reciprocity.FontaineMazur.Local.Lattice.DiagonalCongruence
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Generation

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles.Large

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {G : Ground Λ} [Registers G]

section

variable {V A α γ : Type} [Fintype V] [Finite A] [Nonempty A] {d : V → Λ} {t : ℝ}

theorem norm_sq_sub_pair_le {P : Points} (β : P.Pairing) (e : Equiv.Perm (A × A)) (κ₀ : A → α) {κ : A → α} {ζ : A → γ}
    (hζ : IsUniform ζ) (le : κ.FactorsThrough ζ) (Z W : P.Point A) :
    ‖P.info κ‖ ^ 2 - β.pair (P.info κ) (Z ∔ P.info ζ) ≤ -β.pair (P.info κ₀) W +
      (dist (P.relabel e (P.sum Z 0)) (P.sum W 0) + √(2 * (β.pair (P.info ζ) Z - ⟪P.info ζ, Z⟫))) * ‖P.info κ₀‖ +
      dist (P.info fun a => κ₀ (e a).1) (P.info fun a : A × A => κ a.1) * ‖P.info κ‖ +
      dist (P.info fun a => κ₀ (e a).1) (P.info fun a : A × A => κ a.1) * ‖Z ∔ P.info ζ‖ := by
  have eq : P.relabel e (P.info fun a => κ₀ (e a).1) = P.sum (P.info κ₀) 0 := by
    simp only [Points.relabel_info, Equiv.apply_symm_apply, Points.info_comp_fst]
  have h3 := P.inner_info_mono (fun a => κ₀ (e a).1) hζ.comp_fst (U := fun a : A × A => κ a.1) fun _ _ h => le h
  generalize (P.info fun a => κ₀ (e a).1) = u at *
  have norm : ‖u‖ = ‖P.info κ₀‖ := by simpa using congrArg (‖·‖) eq
  have h1 := (abs_le.1 (β.abs_pair_sub_le_right (P.relabel e u) (P.relabel e (P.sum Z 0)) (P.sum W 0))).1
  have h2 := β.le_pair_coneAdd_add (P.sum (P.info ζ) 0) (P.sum Z 0) u
  have h4 := inner_sub_inner_le (P.sum (P.info κ) 0) (P.sum (P.info κ) 0) u
  have h5 := le_of_abs_le (β.abs_pair_sub_le_left u (P.sum (P.info κ) 0) (P.sum (Z ∔ P.info ζ) 0))
  rw [β.pair_relabel, eq] at h1
  rw [EuclideanCone.inner_self, dist_comm, EuclideanCone.inner_comm] at h4
  simp only [Points.info_comp_fst, β.pair_sum, β.pair_zero, add_zero, Points.norm_sum_zero, Points.inner_sum,
    EuclideanCone.inner_zero_left, Points.sum_coneAdd_sum, coneAdd_zero, norm] at h1 h2 h3 h4 h5 ⊢
  linarith

theorem sum_excess_le (h : Depth.Apart Finset.univ d) (pos : 0 < totalSize d) {u w : G.points.Point A} (hu : HtLE u.filt 0)
    (ht : 0 < t) (le : 2 * ‖u‖ ^ 2 ≤ t) (hw : HtLE w.filt (totalSize d / t)) :
    ∑ k, share d k * ((G.pairingAt (d k)).pair u w - ⟪u, w⟫) ≤ 1 := by
  have a : ∑ k, (pairing (d k) u.filt w.filt - size (d k) * ⟪u, w⟫) ≤ 0 + ‖u‖ * √(totalSize d * (2 * (totalSize d / t))) :=
    sum_pairing_sub_le_of_htLE h hu hw
  have each k : share d k * ((G.pairingAt (d k)).pair u w - ⟪u, w⟫) = (pairing (d k) u.filt w.filt - size (d k) * ⟪u, w⟫) / totalSize d := by
    obtain zero | lt := (h.nonneg k (Finset.mem_univ k)).eq_or_lt
    · simp [share, ← zero]
    · have := size_pos lt
      rw [Ground.pairingAt_pair lt, share]; field_simp
  simp only [each, ← Finset.sum_div]
  refine (div_le_one pos).2 (a.trans (le_of_sq_le_sq ?_ pos.le))
  rw [zero_add, mul_pow, sq_sqrt (by positivity)]
  field_simp; linarith

theorem exchange {δ : Λ} (h : 0 ≤ δ) (s : ℕ) {t : ℕ} (pos : 0 < t) {u : G.points.Point A} (le : ‖u‖ ^ 2 ≤ t) (y) :
    s * (G.pairingAt ((t : ℝ) • δ)).pair u y ≤ (G.pairingAt δ).pair y ((s : ℝ≥0) • u) + s ^ 2 / 2 := by
  have e := Generation.pair_smul h pos y ((s / t : ℝ≥0) • u)
  have k := (G.pairingAt ((t : ℝ) • δ)).pair_le_pair_add (x := (s / t : ℝ≥0) • u) (y := y)
  rw [smul_smul, mul_div_cancel₀ _ (by positivity)] at e
  grw [Points.Pairing.smul_pair, EuclideanCone.norm_smul, mul_pow, le] at k
  rw [e]
  refine (Eq.trans_le ?_ (mul_le_mul_of_nonneg_left k t.cast_nonneg)).trans_eq ?_ <;> push_cast <;> field_simp

def deepen (C : Probe T V) (pos : 0 < t) : Probe T V where
  fn k := t • C.fn k
  nonneg k v := mul_nonneg pos.le (C.nonneg k v)
  measurable k := (C.measurable k).const_smul t
  integrable k := (C.integrable k).smul t
  disjoint a b := C.disjoint (right_ne_zero_of_mul a) (right_ne_zero_of_mul b)
  apart := by simpa only [T.chart.map_smul _ (C.integrable _)] using C.apart.smul (f := fun _ => t) fun _ _ => pos.le
  rep := C.rep

theorem depth_deepen (C : Probe T V) (pos : 0 < t) (k) : (deepen C pos).depth k = t • C.depth k := T.chart.map_smul _ (C.integrable k)

theorem totalSize_deepen (C : Probe T V) (pos : 0 < t) : totalSize (deepen C pos).depth = t * totalSize C.depth := by
  simp only [totalSize, depth_deepen, size_smul, Finset.mul_sum]

theorem share_deepen (C : Probe T V) (pos : 0 < t) (k) : share (deepen C pos).depth k = share C.depth k := by
  rw [share, totalSize_deepen, depth_deepen, size_smul, mul_div_mul_left _ _ pos.ne', share]

theorem fits_deepen {C : Probe T V} {bad g j top} (h : C.Fits bad g j top) (pos : 0 < t) : (deepen C pos).Fits bad g j (log t + top) :=
  fun k v ne =>
    have ⟨a, b, c, d⟩ := h k v (right_ne_zero_of_mul ne)
    ⟨a, b, by rw [exp_add, exp_log pos]; exact mul_le_mul_of_nonneg_left c pos.le, d⟩

end

variable {I J ι : Type} [Fintype ι] [DecidableEq ι] {Q : Classes K ι} {S : Scale I} {R V α γ : I → Type} [∀ i, CommRing (R i)]
  [∀ i, Finite (R i)] [∀ i, Fintype (V i)] [∀ i, AddCommGroup (α i)] {M : I → ℕ} [∀ i, NeZero (M i)]
  {X : ∀ i, Setting T G Q (R i) (M i)} {D : ∀ i, Set (Digit (R i) (M i))} {N : Bool → ∀ i, Ideal (R i)} {C : ∀ i, Probe T (V i)}
  {x y : I → Pt K} {Z : ∀ i, G.points.Point (Reg ι (R i) (M i))}

theorem isBox_comap {kind} (b : IsBox S X D kind x y Z) (p : J → I) :
    IsBox (S.comap p) (fun j => X (p j)) (fun j => D (p j)) kind (fun j => x (p j)) (fun j => y (p j)) fun j => Z (p j) := by
  obtain ⟨V, _, C, ⟨tame, total, ⟨top, fits, small, le⟩, spans⟩, z, r, short⟩ := b
  have pull {f : (Σ i, V i) → ℝ} : (S.comap Sigma.fst).Small f →
      ((S.comap p).comap Sigma.fst).Small fun j : Σ j, V (p j) => f ⟨p j.1, j.2⟩ := fun ⟨_, h, le⟩ => ⟨_, h.comap p, fun _ => le _⟩
  exact ⟨fun j => V (p j), _, fun j => C (p j), ⟨(tame.pull pull :), total.comap p, ⟨_, fun _ => fits _, small.comap p, fun _ => le _⟩,
    fun _ => spans _⟩, fun j => z (p j), (r.pull (p := fun j : Σ j, V (p j) => ⟨p j.1, j.2⟩) pull :), Small.comap short p⟩

omit [∀ i, AddCommGroup (α i)] in
theorem exists_natGauge [∀ i, Countable (α i)] {A : I → Type} [∀ i, AddCommGroup (A i)] {κ : ∀ i, A i → α i} {F}
    (h : S.IsGauge κ F) : ∃ κ' : ∀ i, A i → ℕ, S.IsGauge κ' F ∧ ∀ i x y, κ' i x = κ' i y ↔ κ i x = κ i y := by
  choose code inj using fun i => exists_injective_nat (α i)
  exact ⟨fun i x => code i (κ i x), ⟨h.approx, fun i => (h.uniform i).congr fun _ _ => (inj i).eq_iff.symm,
    h.exists_centre.imp fun _ => And.imp_left (determines_of_factors fun i _ _ e => inj i e).trans,
    h.translate.trans (determines_of_factors fun i _ _ => congrArg (code i))⟩, fun i _ _ => (inj i).eq_iff⟩

theorem small_inner_upper [Nonempty ι] [∀ i, Countable (α i)] (h : Admits S X D N) (b : IsBox S X D false x y Z) {κ : ∀ i, Pt K → Reg ι (R i) (M i) → α i}
    {ζ : ∀ i, Reg ι (R i) (M i) → γ i} {L : I → ℝ} {g : ∀ i, V i → Pt K} (s : ℕ)
    (tame : Tame Q (S.comap Sigma.fst) fun j : Σ i, V i => g j.1 j.2) (eg : ∀ i k, x i * g i k = (C i).rep k * y i)
    (fits : ∀ i, (C i).Fits (X i).bad (X i).gauge 1 (y i).u) (rep : ∀ i k, 0 ≤ ((C i).rep k).u)
    (total : ∀ i, exp (y i).u ≤ totalSize (C i).depth)
    (ht : ∀ i, HtLE (Z i).filt (totalSize (C i).depth / (1 + 2 * log (Nat.card (Reg ι (R i) (M i))))))
    (hκ : ∀ i g, g.sheet ∈ Q.sub → IsUniform (κ i g) ∧ logRange (κ i g) = L i ∧ (κ i g).FactorsThrough (ζ i))
    (hζ : ∀ i, IsUniform (ζ i)) (bL : S.Bounded L) (bZ : S.Bounded fun i => ‖Z i ∔ G.points.info (ζ i)‖ ^ 2)
    (hom : S.IsAlmostHom fun i => κ i 1)
    (maps : S.Maps (fun _ m => m) (fun i => figure false ((X i).ρ 1) (D i)) fun i => almostKer (κ i 1))
    (close : (S.comap Sigma.fst).Close (fun (j : Σ i, V i) m => κ j.1 1 ((X j.1).move false (g j.1 j.2) 1 m)) fun j => κ j.1 (g j.1 j.2)) :
    S.Small fun i => s * L i - ⟪Z i ∔ G.points.info (ζ i), upper G (C i).apart s fun k => κ i (g i k)⟫ := by
  have one i := hκ i 1 Q.sub.one_mem
  have each i k := hκ i (g i k) (tame.mem ⟨i, k⟩)
  have norm₀ i : ‖G.points.info (κ i 1)‖ ^ 2 = L i := (G.points.norm_info_sq (one i).1).trans (one i).2.1
  have norm i k : ‖G.points.info (κ i (g i k))‖ ^ 2 = L i := (G.points.norm_info_sq (each i k).1).trans (each i k).2.1
  have b₀ := bL.mono fun i => (norm₀ i).le
  have pos i : 0 < totalSize (C i).depth := (exp_pos _).trans_le (total i)
  have nonneg i k : 0 ≤ (C i).depth k := (C i).apart.nonneg k (Finset.mem_univ k)
  obtain ⟨t, t0, tL, small⟩ : ∃ t : I → ℕ, (∀ i, 0 < t i) ∧ (∀ i, L i ≤ t i) ∧ S.Small fun i => log (t i) :=
    ⟨fun i => ⌊L i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => (Nat.lt_succ_floor _).le,
      Bounded.small_log ((bL.add (S.small_const 1).bounded).mono fun i => by simpa using Nat.floor_le ((sq_nonneg _).trans (norm₀ i).le)) fun _ => Nat.cast_nonneg _⟩
  have t0' i : (0 : ℝ) < t i := mod_cast t0 i
  obtain ⟨Z₁, lines⟩ := h.exists_isBox (x := y) (y := y) true (small_of_nonpos (by simp))
  obtain ⟨_, planes⟩ := h.exists_isBox (x := y) (y := y) false (small_of_nonpos (by simp))
  obtain ⟨κ', gauge, same⟩ := exists_natGauge (hom.isGauge fun i => (one i).1)
  have generic := h.inner_info lines h.digits.approx h.traces tame_one (fun i => by ext <;> simp) gauge maps
  simp only [G.points.info_congr (same _), b₀, forall_const] at generic
  have h' := h.pull (·.comap (Sigma.fst (β := V)))
  obtain ⟨W, bW⟩ := h'.exists_isBox (x := fun j : Σ i, V i => (C j.1).rep j.2 * y j.1) (y := fun j => y j.1) false
    (small_of_nonpos fun j => by simpa using rep j.1 j.2)
  have congruent := h.congruent (C := fun i => deepen (C i) (t0' i)) (u := fun i _ => G.points.info (κ i 1)) (W := fun i k => W ⟨i, k⟩)
    (planes.near (h.short_dual lines planes)) (fun _ => Nat.one_pos) (fun i => fits_deepen (fits i) _)
    (fun i k => le_trans (by norm_num) (rep i k)) (by simpa using small)
    (fun i => by
      grw [exp_add, exp_log (t0' i), totalSize_deepen, total i]
      exact le_mul_of_one_le_left (mul_pos (t0' i) (pos i)).le (le_add_of_nonneg_right (log_natCast_nonneg _))) bW (b₀.comap _)
  simp only [share_deepen, depth_deepen] at congruent
  let S' := Generation.meanScale S (fun i => (C i).apart) pos
  let β (j : Σ i, V i) := G.pairingAt ((t j.1 : ℝ) • (C j.1).depth j.2)
  have mean {f} (h : (S.comap Sigma.fst).Small f) : S'.Small f := h.mean_of_comap
  have short {f} (h : (S.comap Sigma.fst).Short f) : S'.Short f := mean h
  have bounded {f} (h : S.Bounded f) : S'.Bounded fun j => f j.1 := h.mean
  have agree : S'.Small fun j => |(β j).pair (G.points.info (κ j.1 1)) (Z₁ j.1) - (β j).pair (G.points.info (κ j.1 1)) (W j)| :=
    .mean_of_sum congruent (small_of_nonpos (by simp))
  have obeys : S'.Small fun j => -(β j).pair (G.points.info (κ j.1 1)) (W j) := (agree.add (mean (generic.comap _))).mono fun j => by
    grw [← le_abs_self, (β j).inner_le_pair]; linarith
  have carried := (h'.carries (Z' := W) (isBox_comap b _) tame tame_one (by simpa only [eg, mul_one] using bW)).short
  have c := ((hom.comap Sigma.fst).close (isAlmostHom_fst.close (tame.inverse tame_one h'.far false).close)).trans (close.comp fun _ => Prod.fst)
  have moved := short <| c.determines.short (fun _ => G.points) c.symm.determines
    (fun j => (one j.1).1.comp_fst.comp_equiv _) fun j => (each j.1 j.2).1.comp_fst
  have excess : S'.Small fun j => (β j).pair (G.points.info (ζ j.1)) (Z j.1) - ⟪G.points.info (ζ j.1), Z j.1⟫ := by
    refine .mean_of_sum ((S.small_const 1).mono fun i => ?_) (small_of_nonpos fun j => by simpa using (β j).inner_le_pair ..)
    refine le_trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (share_nonneg (C i).apart k))
      (sum_excess_le (C i).apart (pos i) (Lattice.htLE_info (ζ i)) (by positivity)
        (by linarith [G.points.norm_info_sq_le (ζ i), logRange_le_log_card (ζ i)]) (ht i))
    simpa only [one_smul] using pairingAt_anti (nonneg i k) one_pos (Nat.one_le_cast.2 (t0 i)) (G.points.info (ζ i)) (Z i)
  have locally := (((obeys.add (((short carried).add (excess.const_mul 2).short_sqrt).mul (bounded b₀))).add
    (moved.mul ((bounded bL).mono fun j => (norm j.1 j.2).le))).add (moved.mul (bounded bZ))).mono
      fun j => norm_sq_sub_pair_le (β j) _ (κ j.1 1) (hζ j.1) (each j.1 j.2).2.2 (Z j.1) (W j)
  have terms : S'.Small fun j => s * L j.1 - (G.pairingAt ((C j.1).depth j.2)).pair (Z j.1 ∔ G.points.info (ζ j.1))
      ((s : ℝ≥0) • G.points.info (κ j.1 (g j.1 j.2))) := ((locally.const_mul s).add (S'.small_const (s ^ 2 / 2))).mono fun j => by
    rw [norm]
    linarith [exchange (nonneg j.1 j.2) s (t0 j.1) ((norm j.1 j.2).trans_le (tL _)) (Z j.1 ∔ G.points.info (ζ j.1))]
  refine (terms.sum_mul.add (S.small_const 1)).mono fun i => ?_
  have := Generation.test (C i).apart (pos i) (c := Z i ∔ G.points.info (ζ i)) (H := totalSize (C i).depth)
    (((ht i).coneAdd (Lattice.htLE_info (ζ i))).mono (by rw [add_zero]; exact div_le_self (pos i).le (le_add_of_nonneg_right (by positivity))))
    fun k => (s : ℝ≥0) • G.points.info (κ i (g i k))
  rw [div_self (pos i).ne'] at this
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_share (pos i), upper]
  linarith

end FontaineMazurTheory.Local.Infinity.NoPoles.Large
