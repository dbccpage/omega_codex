import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Tower
import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.ApproximateGraph
import Gln.GaussianModel.FormsAsCovers.Sheaf.Roof.Defs

noncomputable section

namespace FormsAsCovers.Sheaf

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology FormsAsCovers.Sheaf.Ring
open Grand.Toric (seg)

theorem exists_separate {I : Type} {𝒰 : Ultrafilter I} {A : I → Type} [∀ i, OpField (A i)] {R : ℕ} {P Q : ∀ i, (Bool → A i) → Prop}
    (h : ∀ᶠ i in 𝒰, ∃ Λ, Separate R Λ ∧ P i Λ ∧ Q i Λ) (p : ∀ i (t : Bool → ℕ), P i (t ·)) :
    ∃ Λ : Bool → ∀ i, A i, Separate R Λ ∧ (∀ i, P i (Λ · i)) ∧ ∀ᶠ i in 𝒰, Q i (Λ · i) := by
  let r (T : Finset ℕ) : Polynomial ℤ := ∏ t ∈ T, (.X - t)
  obtain ⟨T, sub, h⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (Set.Finite.pi' fun _ : Bool => (Finset.Icc 1 R).powerset.finite_toSet)
    (P := fun T i => Disjoint (T true) (T false) ∧ ∃ Λ : Bool → A i, (∀ b, (r (T b)).aeval (Λ b) = 0) ∧ P i Λ ∧ Q i Λ)).1 <|
      h.mono fun i ⟨Λ, ⟨T, d, e⟩, k⟩ => ⟨T, fun b => Finset.mem_powerset.2 (e b).1, d, Λ, fun b => (e b).2, k⟩
  obtain ⟨_, d, _, z, -⟩ := h.exists
  choose t m using fun b => show (T b).Nonempty from Finset.nonempty_iff_ne_empty.2 fun e => by simpa [r, e] using z b
  have this i : ∃ Λ : Bool → A i, (∀ b, (r (T b)).aeval (Λ b) = 0) ∧ P i Λ ∧ ((∃ Λ : Bool → A i, (∀ b, (r (T b)).aeval (Λ b) = 0) ∧ P i Λ ∧ Q i Λ) → Q i Λ) := by
    by_cases c : ∃ Λ : Bool → A i, (∀ b, (r (T b)).aeval (Λ b) = 0) ∧ P i Λ ∧ Q i Λ
    · exact c.imp fun _ k => ⟨k.1, k.2.1, fun _ => k.2.2⟩
    · exact ⟨(t ·), fun b => by simp [r, ← Finset.mul_prod_erase _ _ (m b)], p i t, (absurd · c)⟩
  choose Λ e a b using this
  exact ⟨swap Λ, ⟨T, d, fun b => ⟨Finset.mem_powerset.1 (sub b), funext fun i =>
    (Polynomial.aeval_algHom_apply (Pi.evalRingHom A i).toIntAlgHom (Λ · b) _).symm.trans (e i b)⟩⟩, a, h.mono fun i k => b i k.2⟩

namespace Tower

variable {I G β : Type} [AddCommGroup G] [Module ℚ G] [Fintype β] (T : Tower I G) {J : ℕ}

theorem h_le (i) : T.deg i (T.h J) ≤ T.deg i (T.H + T.f) := fun v => by simpa using mul_le_of_le_one_left (T.f_nonneg i v) (Nat.cast_inv_le_one J)

theorem le_h (j : 0 < J) (i) : T.deg i (T.H + T.f) ≤ (J : ℝ) • T.deg i (T.h J) := fun v => by
  simpa [j.ne', mul_add] using le_mul_of_one_le_left (a := (J : ℝ)) (T.H_nonneg i v) (mod_cast j)

theorem eventually_vol_h (j : 0 < J) : ∀ᶠ i in T.𝒰, J * (T.Y i).vol (T.deg i (T.h J)) ≤ 2 * T.size i := by
  filter_upwards [T.huge.eventually_le_const (u := (J : ℝ)⁻¹) (by simpa)] with i l
  rw [div_le_iff₀ (T.size_pos i)] at l
  have := vol_add_smul_le (T.Y i) (T.nef_H i) (T.nef_f i) (q := (J : ℚ)⁻¹) (by simp) (Nat.cast_inv_le_one J)
  rw [← deg_smul, ← map_add, ← map_add] at this
  grw [this, sub_le_self _ (vol_nonneg ..), l]
  exact le_of_eq (by simp only [size]; push_cast; field_simp; ring)

structure Base where
  B (i) : Subalgebra ℚ (T.Y i).Lim
  const (i) (c : UltraPower T.K late) : emb _ _ c ∈ B i
  unit (i) (q : ℚ) : (T.Y i).unit (q • T.φ i) ∈ B i
  H : G
  nonneg (i) : 0 ≤ T.deg i H
  le (i) : T.deg i H ≤ T.deg i T.H

abbrev whole : T.Base := ⟨fun _ => ⊤, by simp, by simp, T.H, T.H_nonneg, fun _ => le_rfl⟩

variable {T} (𝔹 : T.Base) (s : β → T.Seq)

def Base.Matches : Prop := ∃ᶠ n in atTop, ∀ Z, ∀ ε > 0, ∃ R, ∀ᶠ J : ℕ in atTop, ∀ᶠ i in T.𝒰,
  Nonempty (Matched (𝔹.B i) (T.deg i (T.h J)) (T.deg i (𝔹.H + (J : ℚ)⁻¹ • T.f)) ((J : ℚ)⁻¹ • T.φ i) (s · i) n (n * J) R Z ε)

structure Base.Columns (n R J : ℕ) (η : ℚ) where
  Λ : Bool → T.Seq
  separate : Separate R Λ
  mem (i b) : Λ b i ∈ (T.Y i).𝒜 0 ∧ Λ b i ∈ 𝔹.B i ∧ ∀ k, Commute (Λ b i) (s k i)
  𝒳 : AddSubgroup (Bool → T.Seq)
  spans {ι : Type} [Fintype ι] {m : ℕ} {w b : G} (c : Bool → ι → T.Seq) : m ≤ J → (∀ i, T.deg i w ≤ (n : ℝ) • T.deg i (T.h J)) → (∀ t l, c t l ∈ T.filt (b - w)) →
    (∀ l, ∃ g ∈ 𝒳, ∃ k, ∃ j ≤ m, ∀ t, c t l = Λ t ^ (m - j) * T.ξ J ^ j * (s k * g t)) → T.rank c (fun _ => w) ≤ T.vol b + η
  onto {a w : G} {q : ℚ} : 0 < q → T.Nef a → T.Nef w → (∀ i, T.deg i a ≤ (n : ℝ) • T.deg i (T.H + T.f)) →
    (∀ i, T.deg i (q • T.h J + w) ≤ (n : ℝ) • T.deg i (T.h J)) → (∀ i, ∀ φ ∈ Toric.points (T.deg i a), (T.Y i).unit φ ∈ 𝔹.B i) → ∀ t,
    ∃ (N : ℕ) (g : Fin N → Bool → T.Seq), (∀ l, g l ∈ 𝒳 ∧ ∀ t, g l t ∈ T.filt (a + η • (𝔹.H + T.f)) ∧ ∀ i, g l t i ∈ 𝔹.B i) ∧
      T.vol (a + w) ≤ T.rank (fun (_ : Unit) l => g l t) (fun _ => q • T.h J + w) + η

variable {𝔹 s}

theorem Base.Matches.exists_columns (h : 𝔹.Matches s) (n₀ : ℕ) {η : ℚ} (pos : 0 < η) : ∃ R, ∀ᶠ J in atTop, Nonempty (𝔹.Columns s n₀ R J η) := by
  obtain ⟨n, h, lt⟩ := (h.and_eventually (eventually_gt_atTop n₀)).exists
  have n0 : 0 < n := by omega
  have n1 : (1 : ℝ) ≤ n := mod_cast n0
  obtain ⟨ε, e0, graph⟩ := exists_graph T.d n (η := η / (4 * n)) (by positivity)
  obtain ⟨R, h⟩ := h (3 * n + 9) ε e0
  refine ⟨R, (h.and (eventually_gt_atTop 0)).mono fun J ⟨h, j⟩ => ?_⟩
  have up i : (n₀ : ℝ) • T.deg i (T.h J) ≤ (n : ℝ) • T.deg i (T.h J) := smul_le_smul_of_nonneg_right (mod_cast lt.le) (T.absorbs_h i J).nonneg
  obtain ⟨Λ, sep, mem, h⟩ := exists_separate (𝒰 := T.𝒰) (R := R) (P := fun i Λ => ∀ b, Λ b ∈ (T.Y i).𝒜 0 ∧ Λ b ∈ 𝔹.B i ∧ ∀ k, Commute (Λ b) (s k i))
    (Q := fun i Λ => ∃ 𝒢, IsGraph (𝔹.B i : Set (T.Y i).Lim) (T.deg i (T.h J)) (T.deg i (𝔹.H + (J : ℚ)⁻¹ • T.f)) ((J : ℚ)⁻¹ • T.φ i) (s · i) n (n * J) (η / (4 * n)) Λ 𝒢)
    (h.mono fun i ⟨M⟩ =>
      have k := graph M (T.nef_h J i) (fun v => by simp [seg_eq, H_nonneg]) (fun v => by simpa using add_nonneg (𝔹.nonneg i v) (mul_nonneg (a := (J : ℝ)⁻¹) (by simp) (T.f_nonneg i v)))
        (by simpa using 𝔹.le i) (by positivity) (𝔹.unit ..) (by simpa using 𝔹.unit i (-(J : ℚ)⁻¹))
      ⟨M.M.Λ, ⟨M.M.T, M.M.disjoint, fun b => ⟨M.M.subset b, M.M.root b⟩⟩, fun b => ⟨(M.small b).1, (M.base b).1, k.1 b⟩, k.2⟩)
    fun i t b => ⟨by simpa using (T.Y i).const_mem (t b), natCast_mem .., fun _ => Nat.cast_commute ..⟩
  obtain ⟨𝒢, h⟩ := Filter.skolem.1 h
  have small : ∀ᶠ i in T.𝒰, ENNReal.ofReal (η / (4 * n) * ((n * J : ℕ) * (T.Y i).vol (T.deg i (T.h J)))) ≤ .ofReal (η / 2 * T.size i) :=
    (T.eventually_vol_h j).mono fun i l => ENNReal.ofReal_le_ofReal (by grw [Nat.cast_mul, mul_assoc, l]; exact le_of_eq (by field_simp; ring))
  have half : (0 : ℝ) < η / 2 := by positivity
  refine ⟨Λ, sep, mem, ⟨⟨⟨{g | ∀ i, (g · i) ∈ 𝒢 i}, fun a b i => (𝒢 i).add_mem (a i) (b i)⟩, fun i => (𝒢 i).zero_mem⟩, fun a i => (𝒢 i).neg_mem (a i)⟩,
    fun {ι _ m w b} c le lw deg col => ?_, fun {a w q} q0 pa pw la lw inB t => ?_⟩
  · refine ((T.tends_rank ..).le ((T.tends_vol b).add (T.tends_const half.le)) ?_).trans (by linarith)
    filter_upwards [h, small] with i h small
    obtain ⟨Z, axis, all⟩ := h.axis m (by nlinarith)
    rw [image_eq, ← Rk.map_add_ker (.proj true) (gens ..)]
    refine add_le_add (Rk.mono_left (Submodule.map_le_iff_le_comap.2 (gens_le.2 (Set.forall_mem_range.2 fun l ξ x => by simpa using deg true l i _ ξ x))))
      (le_trans (Rk.mono_left (inf_le_inf_right _ (gens_le.2 (Set.forall_mem_range.2 fun l ξ x => ?_)))) (axis.trans small))
    obtain ⟨g, m, k, j, l, e⟩ := col l
    simpa only [e] using! all _ (m i) k j l ξ (Pads.Γ_mono _ ((lw i).trans (up i)) x)
  obtain ⟨k, lk⟩ := T.le (a + η • (𝔹.H + T.f))
  obtain ⟨N, few⟩ := exists_bound Unit T.d (k * J + n) (half_pos q0) half
  let 𝒦 i := 𝒢 i ⊓ .pi .univ fun _ => (⟨(𝔹.B i).toAddSubmonoid, fun c _ m => (𝔹.B i).mul_mem m (𝔹.const i c.unop)⟩ : Submodule (UltraPower T.K late)ᵐᵒᵖ _) ⊓
    secs (T.Y i) (T.deg i (a + η • (𝔹.H + T.f)))
  have h0 i := (T.absorbs_h i J).nonneg
  choose u u0 lu using fun i => (T.absorbs_h i J).smul (r := (q / 2 : ℚ)) (by positivity)
  have wide i : ((q / 2 : ℚ) : ℝ) • T.deg i (T.h J) + (T.deg i w + u i • (T.Y i).H) ≤ T.deg i (q • T.h J + w) := by
    grw [lu, map_add _ _ w, deg_smul]; exact le_of_eq (by push_cast; module)
  have lW i : T.deg i w + u i • (T.Y i).H ≤ (n : ℝ) • T.deg i (T.h J) :=
    (le_add_of_nonneg_left (smul_nonneg (by positivity) (h0 i))).trans ((wide i).trans ((lw i).trans (up i)))
  choose b hb big using fun i => few ((𝒦 i).map (.funLeft _ _ fun _ : Unit => t)) (T.nef_h J i) (T.absorbs_h i J)
    ((lk i).trans (by grw [T.le_h j i, smul_smul]; exact smul_le_smul_of_nonneg_right (by simp) (h0 i)))
    ((lW i).trans (smul_le_smul_of_nonneg_right (by simp; positivity) (h0 i))) (by rintro _ ⟨g, m, rfl⟩ _; exact (m.2 t trivial).2)
  choose g hg e using hb
  refine ⟨N, fun l t i => g i l t, fun l => ⟨fun i => (hg i l).1, fun t => ⟨fun i => ((hg i l).2 t trivial).2, fun i => ((hg i l).2 t trivial).1⟩⟩,
    ((T.tends_vol _).le ((T.tends_const half.le).add ((T.tends_rank (fun (_ : Unit) l i => g i l t) fun _ => q • T.h J + w).add (T.tends_const half.le))) ?_).trans (by linarith)⟩
  filter_upwards [h, small] with i h small
  rw [map_add _ a w]
  refine (Rk.triangle _ _ _).trans (add_le_add ((h.onto (𝒦 := 𝒦 i) (pa i) (pw i) (u0 i) (fun v => (la i v).trans ?_) (lW i) (inB i)
    (fun g m k => ⟨m, fun b _ => ⟨(k b).1, Pads.𝒜_mono _ (fun v => ?_) (k b).2⟩⟩) t).trans small) ?_)
  · have := T.H_nonneg i v; have := T.f_nonneg i v
    simp [seg_eq, mul_assoc, j.ne']
    rw [mul_add, add_right_comm]; exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · have a : 0 ≤ T.deg i 𝔹.H v := 𝔹.nonneg i v
    have b := T.f_nonneg i v
    simp [seg_eq, mul_assoc, j.ne']
    grw [Nat.cast_inv_le_one J]; field_simp; nlinarith
  refine le_trans (Rk.mono_left (gen_le.2 ?_)) ((gauge_map_le _ (.proj ()) _).trans ((big i).trans (add_le_add ?_ (by grw [T.h_le i]))))
  · rintro _ ⟨g, m, rfl⟩ ξ x; exact ⟨_, mem_gens ⟨g, m, rfl⟩ x, rfl⟩
  · rw [image_eq]; exact Rk.mono_left (gens_mono (wide i) (Set.range_subset_iff.2 fun l => ⟨l, e i l⟩))

end Tower

end FormsAsCovers.Sheaf
