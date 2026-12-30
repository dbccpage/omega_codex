import Gln.GaussianModel.RationalPoints.Construction.Family.MovingZero

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Fam Peel
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι β J : Type} [Finite ι] [Fintype β] [Finite J] {L : Lin} [Module k L.M] [Linear k L] [Ranked L]
  [Complete L] {τ : Type*} [Fintype τ] {w : β → M k → k} {Y Y' : (Fam (J → M k) L).Sub ι} {α : Type*} [Lattice α] [OrderBot α] [RankLattice α]

theorem Peel.Deg.within_zero (D : Deg α) {A : α} (h : ∀ S, S ≤ A) : D.within A 0 = D := by cases D; simp [Deg.within, h]

namespace FibreDeg
variable (B : FibreDeg k L) (T : Vectors J τ) (t : J → ℤ) (φ : τ → ℤ)

variable (ι J) in
abbrev top : (Fam (J → M k) L).Sub ι := (const _ B.amb).pow ι

variable (ι) in
omit [Fintype τ] in
theorem mem_top : B.Mem T (B.top ι J) := ⟨Class.pow _ (Class.fam_const.2 B.mem_ambient), le_rfl, fun _ => Class.pow _ (fin_const _)⟩

variable (ι) in
@[simps] def along : Along ((Fam (J → M k) L).Sub ι) where
  C Y := Fam.Fin t Y ∧ Y ≤ B.top ι J
  d := Fam.deg t
  h0 := Fam.h0 t
  inf h h' := ⟨Class.inf _ h.1 h'.1, inf_le_left.trans h.2⟩
  small h h' := (Fam.along k ι L t).small h.1 h'.1
  anti h := (Fam.along k ι L t).anti h.1
  large h := (Fam.along k ι L t).large h.1

variable (ι w) in
abbrev twist : Deg ((Fam (Option J → M k) L).Sub (β × ι)) :=
  (B.mix (β × ι) (T.twist φ)).within ((zeroAt J L w).left ι) (∑ i, T.p i * (φ i : ℝ) ^ 2)

variable (w) in
def lies (u : M k) (Y : (Fam (J → M k) L).Sub ι) : (Fam (J → M k) L).Sub (β × ι) := (shift t u Y).scalarComap (evalAt ι w u) ⊓ B.top (β × ι) J

variable {B T} in
theorem _root_.GaussianFoundations.Points.Construction.Peel.Point.shift {D : Deg α} {ψ} (p : Peel.Point D (B.mix ι T) 1 ψ) (u : M k) :
    Peel.Point D (B.mix ι T) 1 fun Y => shift t u (ψ Y) where
  pos := one_pos
  mem h := (p.mem h).shift t u
  map_inf h h' := by rw [p.map_inf h h', Hom.map_inf]
  rk_eq h := by simpa using p.rk_eq h
  d_eq h := by rw [mix_shift (p.mem h), mix_shift (p.mem D.bot), p.d_eq h]
  descent {_ _ _ S} := by
    obtain ⟨S, rfl⟩ : ∃ S', Fam.shift t u S' = S := ⟨Fam.shift t (-u) S, by simp⟩
    intros; rename_i m l
    have m : (B.mix ι T).C S := mem_shift.1 m
    rw [Emb.le_iff] at l
    simp only [mix_shift m, mix_shift (p.mem D.bot), ← Hom.map_inf, Emb.rk_eq]
    apply p.descent <;> assumption

theorem point_lies {a} (h : IsBasis w a) (l : 1 < a) (u : M k) : Peel.Point (B.mix ι T) (B.mix (β × ι) T) 1 (B.lies w t u) := by
  have p : Peel.Point (B.mix ι T) (B.mix ι T) 1 id :=
    .of_surjective one_pos id (by simp) (by simp [rk_bot]) (by simp) fun S m _ => ⟨S, m, rfl⟩
  convert (free_top h l u).point (p.shift t u) (by simp) using 2
  · simpa using (Deg.within_zero _ fun _ _ => by simp).symm
  · ext; simp [lies, valued, -Lax.map_pow]

theorem point_moving {a} (h : IsBasis w a) (l : 2 < a) (u : M k) :
    Peel.Point (B.mix ι T) (B.twist ι w T φ) 1 fun Y => moving w (B.lies w t u Y) := by
  convert (free_zeroAt h l u).point ((B.point_lift (ι := ι) T φ).shift (twisted t 0) u) (by simp) using 2
  · rfl
  rename_i Y
  have : shift (twisted t 0) u (Fam.lift Y) = Fam.lift (shift t u Y) := by simp only [pull_pull]; rfl
  rw [this]; ext; simp [moving, lies, valued]; tauto

theorem Γ_top {a} (h : IsBasis w a) : Γ t w (B.top ι J) = B.top (β × ι) J := by
  rw [top, ← Lax.map_pow, Γ_const t h]; ext; simp

theorem Γ_le_lies {a} (h : IsBasis w a) (l : Y ≤ B.top ι J) (u : M k) : Γ t w Y ≤ B.lies w t u Y :=
  le_inf ((le_Γ_iff t Y h.inSystem).1 le_rfl u) ((Γ_le_Γ l).trans_eq (B.Γ_top t h))

private theorem grids_of {a : ℕ} {Q : Deg α} {H : (Fam (J → M k) L).Sub ι → α} {ψ : M k → _} (pos : 0 < a) (inf : ∀ Y Y', H (Y ⊓ Y') = H Y ⊓ H Y')
    (r : ∀ Y, rk (H Y) = count t Y a) (p : ∀ u, Peel.Point (B.mix ι T) Q 1 (ψ u)) (le : ∀ Y ≤ B.top ι J, ∀ u, H Y ≤ ψ u Y)
    (b : ∀ Y Y' (G : Finset (M k)), Fam.Fin t Y → ∀ S ≤ H Y', (∀ u ∈ G, S ≤ ψ u Y) → rk S ≤ count t Y a + Fam.h0 t Y Y' (a - G.card)) :
    Grids (B.along ι t) (B.mix ι T) a Q H 1 := by
  let e := Infinite.natEmbedding (M k)
  refine ⟨one_pos, fun _ _ => inf .., fun _ => by simp [r, h0_bot pos], fun N s δ m d => ⟨1, fun n => ψ (e n), one_pos, fun n _ => ⟨by simpa using p _, fun Y y => ?_⟩, ?_⟩⟩
  · simpa [excess_eq_zero₂.2 (le Y (m Y y).2 _)] using d.le
  · intro i _ Y y Y' _ _ S l c
    have := b Y Y' ((Finset.range i).map e) (m Y y).1 S l (by simpa using c)
    simp [r] at this ⊢; linarith

theorem grids {a : ℕ} (h : IsBasis w a) (l : 1 < a) : Grids (B.along ι t) (B.mix ι T) a (B.mix (β × ι) T) (Γ t w) 1 :=
  B.grids_of T t (by omega) (Γ_inf t) (fun Y => rk_Γ t Y h (by omega)) (B.point_lies T t h (by omega)) (fun _ => B.Γ_le_lies t h) fun Y Y' G y S s c =>
    rk_Γ t Y h (by omega) ▸ (rk_mono (le_inf s (Finset.le_inf fun u m => (c u m).trans inf_le_left))).trans (rk_cut_le h y G Y')

variable (Y) in
theorem _root_.GaussianFoundations.Points.Construction.Fam.rk_moving {a : ℕ} (h : IsBasis w (a + 1)) (pos : 0 < a) : rk (moving w (Γ t w Y)) = count t Y a := by
  obtain ⟨q, e⟩ := (slices_moving h (by omega) (Γ t w Y)).rk_eq.exists
  obtain ⟨c, s⟩ := exists_similar_zero t Y h pos q
  rw [← e, ← s.rk_eq, Emb.rk_eq]; rfl

variable {t} in
theorem _root_.GaussianFoundations.Points.Construction.Fam.rk_moving_cut_le {a : ℕ} (h : IsBasis w (a + 1)) (pos : 0 < a) (y : Fam.Fin t Y) (G : Finset (M k)) (Y') :
    rk (moving w (Γ t w Y' ⊓ Fam.cut t w G Y)) ≤ count t Y a + Fam.h0 t Y Y' (a - G.card) := by
  obtain ⟨q, e, n⟩ := ((slices_moving h (by omega) (Γ t w Y' ⊓ Fam.cut t w G Y)).rk_eq.and (general_notMem G.countable_toSet)).exists
  obtain ⟨_, w', f, b, m, g, s⟩ := IsBasis.exists_divide (t := t) (L := L) (ι := ι) (S := {q}) h
  have s := (s (Γ t w Y' ⊓ Fam.cut t w G Y)).rk_eq
  rw [Curve.cut, Finset.inf_singleton, e, scalarComap_inf, g] at s
  grw [← s, ← rk_Γ t Y b pos, ← rk_cut_le b y G Y']
  refine rk_mono (inf_le_inf_left _ fun x c => ?_)
  simp only [Curve.cut, mem_finsetInf, mem_scalarComap, m.act_eq] at c ⊢
  exact fun u i => (smul_mem_iff _ (by aesop)).1 (c u i)

theorem grids_twist {a : ℕ} (h : IsBasis w (a + 1)) (l : 1 < a) :
    Grids (B.along ι t) (B.mix ι T) a (B.twist ι w T φ) (fun Y => moving w (Γ t w Y)) 1 := by
  refine B.grids_of T t (by omega) (by simp [Γ_inf, moving_inf]) (fun Y => rk_moving Y t h (by omega)) (B.point_moving T t φ h (by omega))
    (fun _ l u => inf_le_inf_right _ (Lax.mono _ (B.Γ_le_lies t h l u))) fun Y Y' G y S s c => (rk_mono ?_).trans (rk_moving_cut_le h (by omega) y G Y')
  rw [moving_inf]; refine le_inf s (le_inf ?_ (s.trans inf_le_right))
  rw [Fam.cut, Curve.cut, Hom.map_finsetInf]
  exact Finset.le_inf fun u m => (c u m).trans (inf_le_left.trans (Lax.mono _ inf_le_left))

theorem mem_sec_top (a : ℕ) : B.Mem T (sec t (B.top ι J) a) := by rw [sec, B.Γ_top t (isBasis_std a)]; exact B.mem_top _ T

theorem mix_sec_top {a : ℕ} (pos : 0 < a) : (B.mix _ T).d (sec t (B.top ι J) a) = a * (B.mix ι T).d (B.top ι J) := by
  have s := isBasis_std (k := k) a
  rw [sec, top, ← Lax.map_pow, Γ_const t s]
  simp only [mix_d, deg_const, Fam.deg_const, B.d_right _ (B.C.pow B.mem_ambient), Int.ofNat_inj.1 (s.card_eq (by omega))]; simp

variable {B T t} in
theorem mix_sec_succ_le {a : ℕ} (pos : 0 < a) (y : B.Mem T Y) (m : B.Mem T (sec t Y (a + 1))) (s : ℝ) : B.Mem T (sec t Y a) ∧
    (B.mix _ T).d (sec t Y (a + 1)) - (B.mix _ T).d (sec t Y a) + s * (count t Y (a + 1) - count t Y a) ≤ (B.mix ι T).h0 ⊥ Y s := by
  have h := isBasis_std (k := k) (a + 1)
  have d := (B.point_lies T t h (by omega) 0).drops_of_le (Deg.bot _) y bot_le s
  have l := B.Γ_le_lies t h y.2 0
  obtain ⟨c, i⟩ := exists_similar_zero t Y h pos 0
  replace i : Similar k (shift t c (sec t Y a)) (sec t Y (a + 1) ⊓ B.lies (stdBasis k (a + 1)) t 0 ⊥) := by
    rwa [lies, Lax.map_bot, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans m.2)]
  have n := i.symm.mem_mix (d.mem m)
  have := d.le m l
  rw [excess_eq_rank_sub_rank_inf₂, ← i.mix_eq n, ← i.rk_eq, mix_shift (mem_shift.1 n), Emb.rk_eq, one_mul] at this
  exact ⟨mem_shift.1 n, this⟩

end FibreDeg
end GaussianFoundations.Points.Construction
