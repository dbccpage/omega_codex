import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Columns
import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf.Tower

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology FormsAsCovers.Sheaf.Ring Polynomial CategoryTheory
open Grand.GradedComplexes (Rees)

variable {I G β ι ι' κ : Type} [AddCommGroup G] [Module ℚ G] [Fintype β] [Fintype ι] [Fintype ι'] (T : Tower I G)

def Grows : Prop := ∃ e, ∀ᶠ J in atTop, ∀ᶠ i in T.𝒰, Sheaf.Grows (T.Y i).toPads (T.deg i (T.h J)) e

theorem unit_le (i J) : Toric.seg (((J : ℕ) : ℚ)⁻¹ • T.φ i) ≤ T.deg i (T.h J) := fun v => by simp [seg_eq, H_nonneg]

variable {T} in
theorem Grows.matches (h : T.Grows) {c} (hard : RamanujanBound.HardWith (lin T.K) c) {s : β → T.Seq} (mem : ∀ k, ∃ a, s k ∈ T.filt a) : T.whole.Matches s := by
  obtain ⟨e, h⟩ := h
  choose a mem using mem
  refine (((eventually_gt_atTop 0).and (eventually_all.2 fun k => T.eventually_le (a k))).mono fun n ⟨n0, l⟩ Z ε pos => ?_).frequently
  obtain ⟨R, pigeon⟩ := exists_matching c e (Option β) (n + 1) Z pos
  refine ⟨R, (h.and (eventually_gt_atTop R)).mono fun J ⟨h, big⟩ => h.mono fun i grows => ?_⟩
  have h0 := (T.absorbs_h i J).nonneg
  choose q deg coef val using fun k => exists_polynomial (J := n * J) (ψ := (J : ℚ)⁻¹ • T.φ i) ((T.nef_h J i).natCast_smul n) <|
    Pads.𝒜_mono _ (fun v => (l k i v).trans <| by
      have := T.f_nonneg i v
      have : (0 : ℝ) < J := mod_cast (by omega : 0 < J)
      simp [seg_eq]; field_simp; nlinarith) (mem k i)
  replace coef k j : (q k).coeff j ∈ (T.Y i).𝒜 (((n + 1 : ℕ) : ℝ) • T.deg i (T.h J)) :=
    Pads.𝒜_mono _ (by grw [T.unit_le i J, Nat.cast_succ, add_smul, one_smul]) (coef k j)
  obtain ⟨M, hM⟩ := pigeon (Y := (T.Y i).toPads) (J := n * J) (fun k => k.elim (X - C (T.ξ J i)) q) hard (T.Y i).axioms h0 grows (by nlinarith) <| Option.forall.2
    ⟨⟨(natDegree_X_sub_C_le _).trans (by nlinarith), fun j => Pads.𝒜_mono _ (le_self_nsmul h0 (by simp)) <| by
      rw [Option.elim, coeff_sub, coeff_X, coeff_C]
      refine sub_mem ?_ ?_ <;> split_ifs
      exacts [Pads.𝒜_mono _ h0 (by simpa using (T.Y i).const_mem 1), zero_mem _, (T.Y i).unit_mem ((Toric.lin_le_seg _).trans (T.unit_le i J)), zero_mem _]⟩,
      fun k => ⟨deg k, by simpa only [Nat.cast_smul_eq_nsmul] using! coef k⟩⟩
  exact ⟨q, deg, coef, val, M, hM, by simp⟩

theorem rank_le {m : κ → ι → T.Seq} {m' : κ → ι' → T.Seq} (J n w) (h : ∀ j, ∃ j', ∀ k, m' k j' = T.ξ J ^ n * m k j) :
    T.rank m (fun _ => w) ≤ T.rank m' fun _ => w := (T.tends_rank ..).le (T.tends_rank ..) <| .of_forall fun i => by
  rw [image_eq, image_eq, ← gauge_map_eq Rk (f := act _ _ (T.ξ J i ^ n)) fun _ _ => (((T.Y i).unit.val_isUnit _).pow n).smul_left_cancel.1]
  refine Rk.mono_left (Submodule.map_le_iff_le_comap.2 (gens_le.2 (Set.forall_mem_range.2 fun j ξ x => ?_)))
  obtain ⟨j', e⟩ := h j
  simpa [e, mul_smul] using! mem_gens (Set.mem_range_self (f := fun j k => m' k j i) j') x

variable [DecidableEq G]

theorem exists_filt (x : Rees T.filt) : ∃ a, Rees.val _ x ∈ T.filt a := by
  suffices ∀ᶠ n : ℕ in atTop, Rees.val _ x ∈ T.filt ((n : ℚ) • (T.H + T.f)) from this.exists.elim fun _ m => ⟨_, m⟩
  induction x using DirectSum.Decomposition.inductionOn T.ring with
  | zero => simp
  | @homogeneous a x => exact (T.eventually_le a).mono fun n l i => Pads.𝒜_mono _ (by simpa only [deg_smul, Rat.cast_natCast] using l i) (Rees.val_mem x.2 i)
  | add x y a b => exact (a.and b).mono fun _ h => map_add (Rees.val _) x y ▸ add_mem h.1 h.2

abbrev pencil (J : ℕ) : Pencil T.ring where
  deg := (J : ℚ)⁻¹ • T.f
  x := .of _ ((J : ℚ)⁻¹ • T.f) (T.ξ J) fun i => (T.Y i).unit_mem ((Toric.lin_le_seg _).trans (by simp [seg_eq]))
  y := .of _ ((J : ℚ)⁻¹ • T.f) 1 fun i => Pads.𝒜_mono _ (a := 0) (by rw [deg_smul]; exact smul_nonneg (by simp) (T.f_nonneg i)) (by simpa using (T.Y i).const_mem 1)
  x_mem := Rees.of_mem ..
  y_mem := Rees.of_mem ..
  x_comm := Rees.central (Rees.of_mem ..) fun a => by rw [Rees.val_of]; exact funext fun i => (T.Y i).commute_unit ..
  y_comm := Rees.central (Rees.of_mem ..) (by simp)

theorem flat_h (J) : Flat T.ρ T.Pos (T.h J) := fun _ _ g p _ _ => T.flat g fun j => by simpa using T.add_mem_Pos (p j) (T.nef_h J)

omit [Module ℚ G] in
theorem twisted_of {A B σ : Type} [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {ρ : Ranks (Free 𝒜)} (v : B → A)
    (F : ∀ (κ ι : Type) [Fintype ι], (κ → ι → A) → (ι → G) → ℝ) (h : ∀ (V W : Free 𝒜) (f : V ⟶ W), ρ f = F _ _ (fun k j => v (Free.mat f k j)) V.deg) (t)
    {V W : Free 𝒜} (f : V ⟶ W) : twisted ρ t f = F _ _ (fun k j => v (Free.mat f k j)) (V.deg · + t) := h _ _ ((Free.twist 𝒜 t).map f)

theorem twisted_eq (t) {V W : Free T.ring} (f : V ⟶ W) : twisted T.ρ t f = T.rank (fun k j => Rees.val _ (Free.mat f k j)) (V.deg · + t) :=
  twisted_of (Rees.val T.filt) (fun _ _ _ => T.rank) (fun _ _ _ => by rw [ρ]) t f

theorem twisted_id (t a) : twisted T.ρ t (𝟙 (Free.cells T.ring Unit a)) = T.vol (a + t) := by
  rw [twisted, CategoryTheory.Functor.map_id, ρ_id]; simp

variable {T} in
def Base.Splits (𝔹 : T.Base) (S : Set G) : Prop := ∃ n : ℕ, ∃ᶠ r : ℚ in 𝓝[>] 0, ∃ e, T.Nef e ∧ (∀ i, 0 ≤ T.deg i e) ∧ (∀ i, T.deg i e ≤ (n : ℝ) • T.deg i T.H) ∧
  ∀ a ∈ S, T.Nef (a - r • (T.H + T.f) - e) ∧ ∀ i, ∀ φ ∈ Toric.points (T.deg i (a - r • (T.H + T.f) - e)), (T.Y i).unit φ ∈ 𝔹.B i

variable {T} in
theorem Base.Matches.exists_graphs {𝔹 : T.Base} {s : β → T.Seq} (h : 𝔹.Matches s) {S : Set G} (sub : S ⊆ T.Pos) (fin : S.Finite) (split : 𝔹.Splits S)
    {𝓓 : Set (Rees T.filt)} (all : ∀ d ∈ 𝓓, ∀ a, ∃ k, s k = Rees.val _ (DirectSum.decompose T.ring d a).1) (E : ℕ) {η : ℝ} (pos : 0 < η) :
    ∃ R, ∀ m, ∀ᶠ J in atTop, ∃ Γ : Graphs T.ρ T.Pos (T.h J) (T.pencil J) S 𝓓 E m R η,
      ∀ b i, Rees.val _ (Γ.Λ b) i ∈ 𝔹.B i ∧ ∀ a l, Rees.val _ (Γ.g a l b) i ∈ 𝔹.B i := by
  classical
  obtain ⟨k, split⟩ := split
  obtain ⟨n, big, la⟩ := ((eventually_ge_atTop (k + E + 1)).and (fin.eventually_all.2 fun a _ => T.eventually_le a)).exists
  obtain ⟨r, ⟨e, nef, e0, le, base⟩, ⟨r0, r1⟩, rη, near⟩ := (split.and_eventually <| Eventually.and (Ioo_mem_nhdsGT one_pos) <|
    Eventually.and (nhdsWithin_le_nhds ((Rat.continuous_coe_real.tendsto 0).eventually_le_const (u := η) (by simpa))) <|
    fin.eventually_all.2 fun a m => T.eventually_vol (sub m) n (half_pos pos)).exists
  have q0 : 0 < r / 4 := by positivity
  have r0' : (0 : ℝ) < r := mod_cast r0
  obtain ⟨R, h⟩ := h.exists_columns n q0
  refine ⟨R, fun m => ?_⟩
  filter_upwards [h, eventually_gt_atTop m, (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul (m : ℚ)).eventually_le_const (u := r / 4) (by simpa)] with J ⟨C⟩ lt (mr : m * (J : ℚ)⁻¹ ≤ _)
  have lw {t : ℕ} (l : t ≤ E) i : T.deg i ((r / 4) • T.h J + (e + t • T.h J)) ≤ (n : ℝ) • T.deg i (T.h J) := by
    have h0 := (T.absorbs_h i J).nonneg
    have : T.deg i T.H ≤ T.deg i (T.h J) := fun v => by have := T.f_nonneg i v; simp; positivity
    grw [map_add, map_add _ e, deg_smul, map_nsmul, le i, this, ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul, ← add_smul]
    refine smul_le_smul_of_nonneg_right (mod_cast (?_ : r / 4 + (k + t) ≤ n)) h0
    have : (k + t + 1 : ℚ) ≤ n := mod_cast (by omega : k + t + 1 ≤ n)
    linarith
  have nw (t : ℕ) : T.Nef (e + t • T.h J) := (nef.add ((T.nef_h J).smul (q := t))).congr
  choose N g hg onto using fun p : S × Fin (E + 1) × Bool => C.onto q0 (base _ p.1.2).1 (nw p.2.1) (fun i => by
    grw [map_sub, map_sub, deg_smul, sub_le_self _ (e0 i), sub_le_self _ (smul_nonneg r0'.le (T.absorbs_one i).nonneg), la _ p.1.2 i]) (lw p.2.1.is_le) (base _ p.1.2).2 p.2.2
  have := fin.to_subtype
  obtain ⟨n', ⟨σ⟩⟩ := Finite.exists_equiv_fin (Σ p, Fin (N p))
  let c (a : G) (x : Σ p, Fin (N p)) := if x.1.1.1 = a then g x.1 x.2 else 0
  have mem a x : c a x ∈ C.𝒳 ∧ ∀ b, c a x b ∈ T.filt (a - m • (J : ℚ)⁻¹ • T.f - ((r / 4) • T.h J + e)) ∧ ∀ i, c a x b i ∈ 𝔹.B i := by
    by_cases z : x.1.1.1 = a <;> simp only [c, z, ↓reduceIte]
    · refine (hg x.1 x.2).imp_right fun h b => (h b).imp_left fun h i => Pads.𝒜_mono _ (fun v => ?_) (h i)
      have one : (m * (J : ℝ)⁻¹) * T.deg i T.f v ≤ r / 4 * T.deg i T.f v := mul_le_mul_of_nonneg_right (by simpa using (Rat.cast_le (K := ℝ)).2 mr) (T.f_nonneg i v)
      have two := mul_le_mul_of_nonneg_left (T.h_le (J := J) i v) r0'.le
      simp [z] at two ⊢
      linarith [mul_nonneg r0'.le (T.H_nonneg i v), mul_nonneg r0'.le (T.f_nonneg i v), mul_le_mul_of_nonneg_left (𝔹.le i v) r0'.le]
    · simp
  let Λ b : Rees T.filt := .of _ 0 (C.Λ b) fun i => by simpa using (C.mem i b).1
  have span {b t m'} (l : t ≤ E) (l' : m' ≤ m) {𝒳 : Set (Bool → Rees T.filt)}
      (h : ∀ x ∈ 𝒳, ∃ g ∈ C.𝒳, ∃ k, ∃ j ≤ m', ∀ u, Rees.val _ (x u) = C.Λ u ^ (m' - j) * T.ξ J ^ j * (s k * g u)) {b'} (le : ∀ i, T.deg i b ≤ T.deg i b') :
      Spans (twisted T.ρ (t • T.h J)) ((r / 4) • T.h J + e) b 𝒳 (twisted T.ρ (t • T.h J) (𝟙 (Free.cells T.ring Unit b')) + η) := fun ι _ _ f k => by
    rw [twisted_id, twisted_eq]
    exact (C.spans (b := b + t • T.h J) (w := (r / 4) • T.h J + e + t • T.h J) _ (l'.trans lt.le) (by simpa only [add_assoc _ e] using lw l)
      (fun u l => by simpa only [add_sub_add_right_eq_sub] using Rees.val_mem (Free.mat_mem f u l)) fun l => h _ (k l)).trans <| add_le_add
      ((T.tends_vol _).le (T.tends_vol _) (.of_forall fun i => Rk.mono_left (Pads.Γ_mono _ (by simpa using le i)))) (by push_cast; linarith)
  have all' {d a} (i : d ∈ 𝓓) (h : d ∈ T.ring a) : ∃ k, s k = Rees.val _ d := by simpa only [DirectSum.decompose_of_mem_same _ h] using all d i a
  refine ⟨{
    pos := fun a i => T.mem_Pos.2 ⟨r / 2, by positivity, ((((base a i).1.add nef).add (T.nef_H.smul (q := r / 2))).add (T.nef_f.smul (q := r / 2 - m * (J : ℚ)⁻¹) (by linarith))).congr⟩
    Λ := Λ
    Λ_mem := fun _ => Rees.of_mem ..
    commute := fun b d i => DirectSum.sum_support_decompose T.ring d ▸ .sum_right _ _ _ fun a _ => ?_
    separate := C.separate.imp fun U h => ⟨h.1, fun b => ⟨(h.2 b).1, ?_⟩⟩
    e := ⟨_, T.add_mem_Pos (T.smul_h_mem_Pos (J := J) (by omega) q0) nef⟩
    n := n'
    g := fun a l b => .of _ _ _ ((mem a (σ.symm l)).2 b).1
    g_mem := fun _ _ _ _ => Rees.of_mem ..
    onto := fun a i t l b f eq => ?_
    graph := fun b _ t l => span l.2 le_rfl (by exact fun x ⟨a, _, d, i, h, l, j, le, e⟩ => (all' i h).elim fun k z =>
      ⟨_, (mem a (σ.symm l)).1, k, m - j, by omega, by simp [e, z, Λ, Nat.sub_sub_self le]⟩) fun _ => le_rfl
    graph₀ := fun b _ t l => span l.2 m.zero_le (by exact fun x ⟨a, _, d, i, h, l, e⟩ => (all' i h).elim fun k z => ⟨_, (mem a (σ.symm l)).1, k, 0, le_rfl, by simp [e, z]⟩)
      fun i v => by have := T.f_nonneg i v; simp; positivity }, fun b i => ⟨by simpa [Λ] using (C.mem i b).2.1, fun a l => by simpa using ((mem a (σ.symm l)).2 b).2 i⟩⟩
  · obtain ⟨k, z⟩ := all d i a
    have h := (DirectSum.decompose T.ring d a).2
    exact Rees.ext (SetLike.mul_mem_graded (Rees.of_mem ..) h) (add_comm a 0 ▸ SetLike.mul_mem_graded h (Rees.of_mem ..))
      (by simpa [Λ, ← z] using! funext fun i => (C.mem i b).2.2 k)
  · refine Rees.ext (g := 0) (Algebra.adjoin_singleton_le (S := subalgebraOfSubring (SetLike.GradeZero.subring T.ring)) (Rees.of_mem ..) (aeval_mem_adjoin_singleton ℤ (Λ b))) (zero_mem _) ?_
    exact (aeval_algHom_apply (Rees.val T.filt).toIntAlgHom (Λ b) _).symm.trans (by simpa [Λ] using (h.2 b).2)
  let p : S × Fin (E + 1) × Bool := (⟨a, i⟩, ⟨t, Nat.lt_succ_of_le l.2⟩, b)
  have one := near a i (t • T.h J) ((T.nef_h J).smul (q := t)).congr fun i => by
    grw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, T.h_le i]; exact smul_le_smul_of_nonneg_right (mod_cast l.2.trans (by omega)) (T.absorbs_one i).nonneg
  have two := onto p
  have three := T.rank_le (m := fun (_ : Unit) l => g p l b) (m' := fun k j => Rees.val _ (Free.mat f k j)) J m ((r / 4) • T.h J + e + t • T.h J)
    fun l => ⟨σ ⟨p, l⟩, fun _ => by simp [eq, c, p]⟩
  simp only [p, ← add_assoc, sub_add_cancel] at two
  rw [twisted_id, twisted_eq]
  push_cast at two; linarith

variable {T} in
theorem Grows.hasGraphs (h : T.Grows) {c} (hard : RamanujanBound.HardWith (lin T.K) c) : HasGraphs T.ρ T.Pos atTop T.h T.pencil := fun S sub fin 𝓓 f E η pos => by
  classical
  let U := ⋃ d ∈ 𝓓, Set.range fun a => Rees.val _ (DirectSum.decompose T.ring d a).1
  have : Fintype U := Set.Finite.fintype <| f.biUnion fun d _ =>
    (((DirectSum.decompose T.ring d).support.finite_toSet.image fun a => Rees.val _ (DirectSum.decompose T.ring d a).1).insert 0).subset <|
      Set.range_subset_iff.2 fun a => if z : DirectSum.decompose T.ring d a = 0 then .inl (by simp [z]) else .inr ⟨a, by simpa, rfl⟩
  refine ((h.matches hard (s := fun k : U => k.1) fun k => ?_).exists_graphs sub fin ⟨0, (((fin.eventually_all (l := 𝓝[>] 0) (p := fun a (q : ℚ) => T.Nef (a - q • (T.H + T.f)))).2 sub).mono fun r h => ?_).frequently⟩
    (𝓓 := 𝓓) (fun d i a => ⟨⟨_, Set.mem_iUnion₂.2 ⟨d, i, a, rfl⟩⟩, rfl⟩) E pos).imp fun R h m => (h m).mono fun _ h => h.nonempty
  · obtain ⟨d, -, a, e⟩ := Set.mem_iUnion₂.1 k.2
    exact e ▸ T.exists_filt _
  · exact ⟨0, by simp [Nef], by simp, by simp, fun a i => ⟨(h a i).congr, by simp⟩⟩

end FormsAsCovers.Sheaf.Tower
