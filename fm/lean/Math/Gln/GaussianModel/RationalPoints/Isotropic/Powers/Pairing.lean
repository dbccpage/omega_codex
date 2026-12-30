import Gln.GaussianModel.RationalPoints.Isotropic.Powers.PointsFromSubsheaves
import Gln.GaussianModel.RationalPoints.Isotropic.Defs

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology Galois Construction Construction.Flat MeasureTheory Equiv
open Function (Bijective Injective injective_of_subsingleton curry uncurry)
variable {Z : Flow} {k : Type} [Field k] [Ground k] {ι α β E : Type} [Finite ι] [Fintype α] [Fintype β] [AddCommGroup E] [Module ℝ E] {L L' : Lin} [World L]
  [World L'] [Sheaves L] [Places L] [Module k L.M] [Scalars k L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] [c.Equipped k]
  [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E] {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {W : Stages c (Fin 2 → E) I} {u : E}
  (Λ : CopyLimit 𝒰 L L') [Uncountable k] [Module k L'.M] [Scalars k L'] [Λ.KeepsScalars k]
  {K : Lin} [Ranked K] [Complete K] [Module k K.M] [Linear k K] {C : Class K}

theorem point_single [DecidableEq α] {F : FlatSheaf k (Fin 2 → E) K} (y : FlatSheafReading α F) (a) : y.point 1 0 (Pi.single a 1) line = y.div 1 fun p => line (p (0, a)) := by
  rw [FlatSheafReading.point, (y.div 1).point_line]; simp [M.row, Pi.single_apply]

theorem taut_push [DecidableEq α] {F : FlatSheaf k (Fin 2 → E) K} {y : FlatSheafReading α F} {g x} (l : y.Labelled u g) (φ : PartialRankEmbedding C L') [s : φ.KeepsScalars k] {a}
    (m : C (y.point 1 0 (Pi.single a 1) line)) (h : ∀ {Y : K.Sub (Fin 4)}, C Y → Bdl (φ Y) ∧ ht (φ Y) = F.ht x Y) :
    ((y.point 1 0 (Pi.single a 1)).push φ.toPHom).Taut := by
  have := s.hasScalars
  obtain ⟨β, _, e, -⟩ := l.exists_pairing a a (v := g.map fun _ => True) l.invariant_map (Label.Commute.refl g).map_left
  have q (n : ℕ) : y.point 1 0 (Pi.single a 1 + Pi.single a ((n : GaussianInt) - 1)) = n • y.point 1 0 (Pi.single a 1) := by
    rw [← Pi.single_add, FlatSheafReading.point, FlatSheafReading.point, (y.div 1).nsmul_point n]; simp [M.row, Pi.single_apply, Nat.cast_smul_eq_nsmul]
  replace e (n : ℕ) : F.ht x ((n • y.point 1 0 (Pi.single a 1)) line) = (1 + (n - 1) ^ 2) * F.ht x (y.point 1 0 (Pi.single a 1) line) + 4 * ((n - 1) * β x) := by
    simpa [q, Zsqrtd.norm, sq, add_mul] using e x (n - 1)
  have z := (Point.zero_mem (K := F.Neutral x) (E := line (k := k))).2.2.symm.trans (by simpa [← Point.natCast_smul] using e 0 : F.ht x _ = _)
  have b := Point.push_apply (E := line) φ.toPHom m ▸ (h m).1
  refine ⟨b, tendsto_nhds_unique (tendsto_const_nhds.congr fun r => ?_) (Point.tendsto_tate b)⟩
  rw [Point.tate_eq, ← Point.push_nsmul _ m, Point.naive, Point.naive, Point.push_apply _ m, Point.push_apply _ (Point.smul_mem _ m), (h m).2,
    (h (Point.smul_mem _ m)).2, e, eq_div_iff (by positivity), show (4 : ℝ) ^ r = 2 ^ r * 2 ^ r by norm_num [← mul_pow]]
  push_cast; linear_combination (1 - 2 ^ r) / 2 * z

def pair (v w : E) : Fin 2 → Bool → E := Pi.single 0 (Bool.rec v w)

theorem pairing_of_embeddings {F : FlatSheaf k (Fin 2 → Bool → E) K} {y : FlatSheafReading Bool F} {g} (l : y.Labelled (fun _ => u) g) (fin : finite F ≤ C)
    (φ : ∀ {z : I → Z} {ζ}, Tendsto z 𝒰 (𝓝 ζ) → PartialRankEmbedding C L') (ks : ∀ {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)), (φ t).KeepsScalars k)
    (le : ∀ {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)) {Y : K.Sub (Fin 4)}, C Y → ht (φ t Y) ≤ F.ht (pair (Probe.shift ζ u) u) Y)
    (eq : ∀ ζ {Y : K.Sub (Fin 4)}, C Y → ht (φ (tendsto_const_nhds (x := ζ)) Y) = F.ht (pair (Probe.shift ζ u) u) Y)
    (zero : F.Neutral (pair 0 u) (y.point 1 0 (Pi.single false 1) line) ∧ F.Neutral (pair u 0) (y.point 1 0 (Pi.single true 1) line))
    {v : Bool → Label K Prop} (nv : ∀ a, (v a).In (neutral F)) (iv : ∀ a H j, (v a).Inv ((y.div H).lines j)) (cv : ∀ a, (v a).Commute g)
    (cv' : (v false).Commute (v true)) {P : Bool → Point k L'} {w : Bool → Label L' Prop} {S : Bool → Set Site} (d : Disjoint (S false) (S true))
    (taut : ∀ a, (P a).Taut) (rP : Λ.K c (P false line)) (oP : ∀ a, On (S a) (P a line)) (rw' : (w false).In (Λ.K c)) (ow : ∀ a, (w a).In (On (S a)))
    (nw : ∀ a, (w a).In Neutral) (iw : ∀ a, (w a).Inv (P a line))
    (eP : ∀ {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)) a, φ t (y.point 1 0 (Pi.single a 1) line) = cond a (P a line) (Λ.tr c t (P a line)))
    (ev : ∀ {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)) a V, φ t (v a V) = cond a (w a V) (Λ.tr c t (w a V))) :
    ∃ β₁ β₂ : Form (Fin 2 → Bool → E), let b x : ℂ := 2 * (β₁.bil (pair x 0) (pair 0 u) + β₂.bil (pair x 0) (pair 0 u) * .I)
      b u = ∫ x, x ∂(entry g false true).lawOn (v false {p | p} ⊓ v true {p | p}) ∧ ∀ {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)),
        (((P false).window (w false)).push (Λ.tr c t).toPHom).pairing ((P true).window (w true)) = √(Z.exp ζ) * b (Probe.rot ζ u) := by
  obtain ⟨J, j₀, j₁⟩ := cv'.exists_pair
  let G := J.map (fun p => p.1 ∧ p.2) .of_discrete
  have nG : G.In (neutral F) := (Label.in_of_coordinates closed_neutral' (j₀ ▸ nv _) (j₁ ▸ nv _)).map
  have eG : G {p | p} = v false {p | p} ⊓ v true {p | p} := by simp only [G, ← j₀, ← j₁, Label.map_apply _ .of_discrete]; exact J.inter .of_discrete .of_discrete
  obtain ⟨β₁, β₂, sum, van, int⟩ := l.exists_pairing false true (v := G) (fun B => ⟨nG B, fun H j => by
    obtain ⟨R, b, e⟩ := LPoint.exists_restrict (P := y.div H) (G.isCompl (V := B) .of_discrete) (Label.inv_iff.1 (by simp) _ .of_discrete) fun j =>
      Label.inv_iff.1 (J.inv_le_map (Label.inv_of_coordinates (j₀ ▸ iv _ H j) (j₁ ▸ iv _ H j))) _ .of_discrete
    simpa [b, e, LPoint.lines] using rk_line_eq R (· j)⟩) (Label.Commute.joint (j₀ ▸ (cv _).symm) (j₁ ▸ (cv _).symm)).symm.map_left
  have z₀ := van _ (.inl (Class.inf _ zero.1 (Class.pow _ (nG _ _))).2.2); have z₁ := van _ (.inr (Class.inf _ zero.2 (Class.pow _ (nG _ _))).2.2)
  have bil {β : Form (Fin 2 → Bool → E)} (x : β (pair 0 u) = 0) (x' : β (pair u 0) = 0) (ζ : Z) :
      β (pair (Probe.shift ζ u) u) = √(Z.exp ζ) * (2 * β.bil (pair (Probe.rot ζ u) 0) (pair 0 u)) := by
    have : pair (Probe.rot ζ u) 0 = Probe.rot ζ (pair u 0) := by ext i (_ | _) <;> fin_cases i <;> simp [pair]
    rw [show pair (Probe.shift ζ u) u = Probe.shift ζ (pair u 0) + pair 0 u by ext i (_ | _) <;> fin_cases i <;> simp [pair], β.apply_add, β.apply_shift, x, x',
      Probe.shift_eq, this]; simp [mul_left_comm]
  refine ⟨β₁, β₂, ?_, fun {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)) => ?_⟩
  · rw [← eG, ← int, show Pi.single 0 (fun _ => u) = pair (Probe.shift (1 : Z) u) u from congrArg _ (by ext (_ | _) <;> simp), bil z₀.1 z₁.1, bil z₀.2 z₁.2]
    simp; ring
  have mP a : C (y.point 1 0 a line) := fin fun x => (y.fin 1 x).point _ _
  have mv a V : C (v a V) := fin (neutral_le (nv a V))
  have mG a := C.inf (mP a) (C.pow (fin (neutral_le (nG {p | p}))))
  have cut {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)) a : φ t (y.point 1 0 a line ⊓ (G {p | p}).pow _) =
      φ t (y.point 1 0 a line) ⊓ (Λ.tr c t (w false {p | p})).pow _ ⊓ (w true {p | p}).pow _ := by
    rw [eG, PHom.map_inf _ (mP a) (C.pow (C.inf (mv ..) (mv ..))), PHom.map_pow _ (C.inf (mv ..) (mv ..)), PHom.map_inf _ (mv ..) (mv ..), ev, ev, pow_inf, inf_assoc]; rfl
  have side a : ht (φ t (y.point 1 0 (Pi.single a 1) line ⊓ (G {p | p}).pow _)) = F.ht (pair (Probe.shift ζ u) u) (y.point 1 0 (Pi.single a 1) line ⊓ (G {p | p}).pow _) := by
    suffices ∃ r, ∀ {z : I → Z} (t : Tendsto z 𝒰 (𝓝 ζ)), ht (φ t (y.point 1 0 (Pi.single a 1) line ⊓ (G {p | p}).pow _)) = r from this.elim fun r h => by rw [← eq ζ (mG _), h, h]
    simp only [cut, eP]
    cases a <;> refine ⟨?_, fun t => ?_⟩; rotate_left
    · have m := Class.inf _ rP (Class.pow _ (rw' {p | p}))
      rw [Bool.cond_false, ← PHom.map_pow _ (rw' _), ← PHom.map_inf _ rP (Class.pow _ (rw' _)), ht_inf_pow (CopyLimit.K_tr t m).2 (nw _ _).1
        (On.indep (CopyLimit.on_tr t m ((On _).inf (oP _) ((On _).pow (ow _ _)))) (ow _ _) d), (nw _ _).2, mul_zero, CopyLimit.ht_tr t m]
    rotate_left
    · rw [Bool.cond_true, inf_right_comm, ht_inf_pow (Bdl.inf (taut _).1 (Bdl.pow (nw _ _).1)) (CopyLimit.K_tr t (rw' _)).2
        (On.indep (CopyLimit.on_tr t (rw' _) (ow _ _)) ((On _).inf (oP _) ((On _).pow (ow _ _))) d).symm, CopyLimit.ht_tr t (rw' _), PartialRankEmbedding.rk_eq _ (rw' _)]
  obtain ⟨w', s⟩ := exists_sends (Λ.tr c t) rw'
  have D := CopyLimit.dilates (Λ := Λ) (c := c) t; have := ks t
  have e := Point.push_apply (Λ.tr c t).toPHom rP (E := line)
  have i := e ▸ (s.inv_iff rP).2 (iw _)
  rw [show ((P false).window (w false)).push (Λ.tr c t).toPHom = ((P false).push (Λ.tr c t).toPHom).window w' from Point.ext <| by
    rw [Point.push_apply _ (Point.window_mem (iw _) rP rw'), Point.window_apply (iw _), Point.window_apply i, e]
    have m V := Class.pow _ (κ := Fin 4) (rw' V); have z := Point.zero_mem (K := Λ.K c) (E := line (k := k))
    rw [PHom.map_sup _ (Class.inf _ rP (m _)) (Class.inf _ z (m _)), PHom.map_inf _ rP (m _), PHom.map_inf _ z (m _), PHom.map_pow _ (rw' _), PHom.map_pow _ (rw' _),
      s.eq, s.eq, ← Point.push_apply _ z, Point.push_zero]]
  refine Point.pairing_window ⟨D.bundle_push_line rP rP.2, by rw [D.naive rP rP.2, D.canonical rP rP.2, (taut _).2]⟩ (taut _) (e ▸ CopyLimit.on_tr t rP (oP _))
    (On.compl (oP _) d) (fun V => s.eq V ▸ CopyLimit.on_tr t (rw' V) (ow _ V)) (fun V => On.compl (ow _ V) d) i (iw _)
    (fun V => s.eq V ▸ ⟨(CopyLimit.K_tr t (rw' V)).2, by simp [CopyLimit.ht_tr t (rw' V), (nw _ V).2]⟩) (nw _) fun a n => ?_
  have q : y.point 1 0 (Pi.single false 1 + Pi.single true a) = y.point 1 0 (Pi.single false 1) + a • y.point 1 0 (Pi.single true 1) := by
    simp only [FlatSheafReading.point]; to_point; simp [M.row, add_comm]
  have j : Point.Joint ![y.point 1 0 (Pi.single false 1), a • y.point 1 0 (Pi.single true 1)] := by
    simp only [FlatSheafReading.point]; to_point; exact LPoint.joint_pair _
  have := this.hasScalars
  have h := (le t (mG _)).trans_eq (sum _ a)
  dsimp only at h
  rw [← side, ← side, cut, cut, cut, eP, eP, ← Point.push_apply _ (mP _), q, j.push_add _ (mP _) (Point.smul_mem _ (mP _)), Point.push_smul _ (mP _),
    Point.ext ((Point.push_apply _ (mP _)).trans (eP t true)), Point.ext (((Point.push_apply _ (mP _)).trans (eP t false)).trans e.symm), s.eq,
    GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq, n, one_pow, one_mul, bil z₀.1 z₁.1, bil z₀.2 z₁.2] at h
  rw [e]; refine h.trans_eq ?_; congr 4; push_cast; ring

end GaussianFoundations.Points.Isotropic
