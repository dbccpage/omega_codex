import Gln.Motives.AbelianVarieties.Shtukas.Positivity.RealDigitState
import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.State.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Fibre Index
variable [NoisesExist] [StateTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} {I : Index} {m : Motive}

section
variable {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]

def IsImage (A : ∀ φ : W.Fibre I, AddSubgroup (φ.E X)) : Prop :=
  ∃ (Z : I → Type) (_ : ∀ i, AddCommGroup (Z i)) (Y : ∀ i, W.Flag (Z i)) (f : ∀ i, Z i →+ X i),
    ∀ φ : W.Fibre I, φ.State Y ∧ A φ = (φ.N Y).map (φ.hom f)

namespace IsImage
variable {A B : ∀ φ : W.Fibre I, AddSubgroup (φ.E X)}

theorem of {Y : ∀ i, W.Flag (X i)} (h : ∀ φ : W.Fibre I, φ.State Y) : IsImage fun φ : W.Fibre I => φ.N Y :=
  ⟨X, _, Y, fun _ => .id _, fun φ => ⟨h φ, by ext; simp⟩⟩

theorem sup : IsImage A → IsImage B → IsImage fun φ => A φ ⊔ B φ
  | ⟨_, _, _, f, h⟩, ⟨_, _, _, g, k⟩ => ⟨_, _, _, fun i => (f i).coprod (g i), fun φ =>
    ⟨(h φ).1.oplus (k φ).1, by rw [(h φ).1.map_coprod (k φ).1, ← (h φ).2, ← (k φ).2]⟩⟩

theorem isDef (h : IsImage A) (φ) : Def (A φ) := by
  obtain ⟨_, _, Y, f, h⟩ := h
  exact (h φ).2 ▸ (h φ).1.def_N.map f

theorem dim_le (h : IsImage A) (φ) : dim (A φ) ≤ dim (A (W.generic I)) := by
  obtain ⟨_, _, Y, f, h⟩ := h
  rw [(h _).2, (h _).2, (h _).1.dim_map_N, (h _).1.dim_map_N]
  exact (W.generic_finer φ).rk_le (h _).1 f

end IsImage

theorem hom_times {φ : W.Fibre I} (f : ∀ i, X i →+ X' i) (c : I → ℤ) (y : φ.E X) :
    φ.hom f (times φ c y) = times φ c (φ.hom f y) := by
  simp only [times, hom_hom]
  exact hom_ext (by simp) _

end

namespace Flags
variable {D : Flags W I m} {p τ : ℕ} {φ : W.Fibre I} {s s' δ Δ : I → ℝ}

theorem mem_real {y} : y ∈ D.real φ τ ↔ ∀ l, φ.hom (D.yr l) y ∈ φ.N (D.β τ) := by simp [real]

theorem Near.of_size (hδ : ∀ i, 0 < δ i) (hs : ∀ i, 0 < s i) {b : ℝ} (h : I.HasSize (fun i => s i / δ i) b) (h0 : 0 ≤ b)
    (le : b ≤ D.a) : D.Near δ s :=
  ⟨hδ, hs, h.inv.sizeLE.cast (by simp) (by linarith), h.sizeLE.mono le⟩

theorem Near.refl (hs : ∀ i, 0 < s i) : D.Near s s :=
  .of_size hs hs (HasSize.one.cast (fun i => (div_self (hs i).ne').symm) rfl) le_rfl (by positivity)

theorem one_le_a : (1 : ℝ) ≤ D.a := by have := D.three_le; exact_mod_cast (by omega : 1 ≤ D.a)

theorem Near.lower (hs : ∀ i, 0 < s i) : D.Near (fun i => s i / Real.exp (1 * I.U i)) s :=
  .of_size (fun i => div_pos (hs i) (Real.exp_pos _)) hs
    ((HasSize.exp 1).cast (fun i => (div_div_cancel₀ (hs i).ne').symm) rfl) zero_le_one one_le_a

namespace Basic
variable (h : D.Basic p)
include h

theorem def_real (τ4 : τ ≤ 4 * D.top) : Def (D.real φ τ ⊓ (φ.hom D.y₂).ker) := by
  have d := ((h.state (s := 1) (fun _ => one_pos) τ4 φ).1.def_N).inf_ker D.y₂
  have (t : Finset (Fin D.k)) : Def (φ.N (D.P 1 τ) ⊓ (φ.hom D.y₂).ker ⊓ ⨅ l ∈ t, (φ.N (D.β τ)).comap (φ.hom (D.yr l))) := by
    induction t using Finset.induction with
    | empty => simpa using d
    | insert l t _ ih =>
      rw [Finset.iInf_insert, inf_comm (AddSubgroup.comap _ _), ← inf_assoc]
      exact ih.inf_comap (h.state_β τ4 φ).def_N _
  convert this .univ using 1
  simp only [Finset.mem_univ, iInf_pos]
  exact le_antisymm (le_inf (le_inf (h.real_le φ (fun _ => one_pos) τ4) inf_le_right) inf_le_left)
    (le_inf inf_le_right (inf_le_left.trans inf_le_right))

theorem graph_iff (hs : ∀ i, 0 < s i) (τ4 : τ ≤ 4 * D.top) {A} (d : Def A) (le : φ.N (D.P s τ) ≤ A) :
    D.Graph φ τ A ↔ dim A ≤ dim (A.map (φ.hom D.y₂)) + D.k * τ := by
  have e := d.dim_map D.y₂
  have r := h.dim_real φ τ4
  refine ⟨fun g => ?_, fun k y a z => ?_⟩
  · linarith [(d.inf_ker D.y₂).dim_mono (h.def_real τ4) fun y a => ⟨g y a.1 a.2, a.2⟩]
  · exact (((h.def_real τ4).eq_of_dim_le (d.inf_ker D.y₂) (le_inf ((h.real_le φ hs τ4).trans le) inf_le_right)
      (by linarith)).ge ⟨a, z⟩).1

theorem graph_iff_rk (hs : ∀ i, 0 < s i) (τ4 : τ ≤ 4 * D.top) :
    D.Graph φ τ (φ.N (D.P s τ)) ↔ τ ≤ φ.rk (D.P s τ) D.y₂ := by
  have st := (h.state hs τ4 φ).1
  rw [h.graph_iff hs τ4 st.def_N le_rfl, (h.dims φ hs τ4).1, st.dim_map_N, add_le_add_iff_right]

theorem onto (hs : ∀ i, 0 < s i) (τ4 : τ ≤ 4 * D.top) (g : D.Graph φ τ (φ.N (D.P s τ))) :
    (φ.N (D.P s τ)).map (φ.hom D.y₂) = φ.N (D.Zx s τ) := by
  obtain ⟨a, b, -⟩ := h.state hs τ4 φ
  refine (a.def_N.map _).eq_of_dim_le b.def_N (h.Map_secondCoordinate_le φ hs τ4) ?_
  rwa [(h.dims φ hs τ4).2.1, a.dim_map_N, ← h.graph_iff_rk hs τ4]

theorem mem_of_graph (hs : ∀ i, 0 < s i) (τ4 : τ ≤ 4 * D.top) {A B y} (g : D.Graph φ τ A) (le : B ≤ A)
    (hP : φ.N (D.P s τ) ≤ B) (hy : y ∈ A) (k : φ.hom D.y₂ y ∈ B.map (φ.hom D.y₂)) : y ∈ B := by
  obtain ⟨z, hz, e⟩ := k
  have e : φ.hom D.y₂ (y - z) = 0 := by rw [map_sub, e, sub_self]
  simpa using B.add_mem (hP (h.real_le φ hs τ4 ⟨g _ (A.sub_mem hy (le hz)) e, e⟩)) hz

theorem graph_mono (hs : ∀ i, 0 < s i) {τ'} (le : τ ≤ τ') (τ3 : τ' ≤ 3 * D.top) (g : D.Graph φ τ' (φ.N (D.P s τ'))) :
    D.Graph φ τ (φ.N (D.P s τ)) := fun y hy e => mem_real.2 fun l => by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le le
  have := D.le_top
  obtain ⟨n, hn⟩ := I.exists_powSize ℤ_[2] (Nat.cast_nonneg (α := ℝ) b)
  have c := hn.intSize_pow
  refine h.cancel_β φ (by omega) (by omega) c _ (mem_real.1 (h.le_real φ hs (by omega) hy) l) ?_
  rw [← hom_times]
  exact mem_real.1 (g _ (h.times_P φ hs (by omega) c.int_sizeLE y hy) (by rw [hom_times, e, map_zero])) l

theorem joint (n : D.Near δ s) (n' : D.Near δ s') (lo : 2 * D.a + 3 ≤ τ) (hi : τ ≤ 3 * D.top) :
    D.At p fun ω => ∀ Δ, let φ := W.fibre I ω Δ; D.Graph φ τ (φ.N (D.P s τ)) →
      D.Graph φ τ (φ.N (D.P s τ) ⊔ φ.N (D.Lo δ τ)) ∧ φ.N (D.P s' τ) ⊔ φ.N (D.Un τ) ≤ φ.N (D.P s τ) ⊔ φ.N (D.Lo δ τ) := by
  filter_upwards [h.fill n lo hi] with ω fill one Δ
  intro φ g
  have τ4 : τ ≤ 4 * D.top := by omega
  have J := ((IsImage.of fun φ => (h.state n.pos' τ4 φ).1).sup (.of fun φ => (h.state n.pos τ4 φ).2.2.2.1)).sup
    ((IsImage.of fun φ => (h.state n'.pos' τ4 φ).1).sup (.of fun φ => (h.state n.pos τ4 φ).2.2.2.2))
  have dZ (φ) := (h.state n.pos τ4 φ).2.2.1.def_N
  have up (φ : W.Fibre I) : (φ.N (D.P s τ) ⊔ φ.N (D.Lo δ τ) ⊔ (φ.N (D.P s' τ) ⊔ φ.N (D.Un τ))).map (φ.hom D.y₂) ≤
      φ.N (D.Z δ τ) := by
    have a := h.le_Z φ n τ4
    have b := h.le_Z φ n' τ4
    simp only [AddSubgroup.map_sup, sup_le_iff] at a b ⊢
    exact ⟨⟨(h.Map_secondCoordinate_le φ n.pos' τ4).trans a.1, a.2.1⟩, (h.Map_secondCoordinate_le φ n'.pos' τ4).trans b.1, a.2.2⟩
  have full : φ.N (D.Z δ τ) ≤ (φ.N (D.P s τ) ⊔ φ.N (D.Lo δ τ)).map (φ.hom D.y₂) := by
    rw [AddSubgroup.map_sup, h.onto n.pos' τ4 g]
    exact fill one Δ
  have G := (h.graph_iff n.pos' τ4 (J.isDef φ) (le_sup_left.trans le_sup_left)).2 <| by
    have a := (h.graph_iff n.pos' τ4 (J.isDef _) (le_sup_left.trans le_sup_left)).1 (h.graph n n' hi)
    have b := ((J.isDef (W.generic I)).map _).dim_mono (dZ _) (up _)
    have c := (dZ φ).dim_mono ((J.isDef φ).map _) (full.trans (AddSubgroup.map_mono le_sup_left))
    have d := J.dim_le φ
    rw [(h.dims _ n.pos τ4).2.2] at b c
    linarith
  exact ⟨fun y a => G y (AddSubgroup.mem_sup_left a), fun y a =>
    h.mem_of_graph n.pos' τ4 G le_sup_left le_sup_left (AddSubgroup.mem_sup_right a)
      (full (up φ ⟨y, AddSubgroup.mem_sup_right a, rfl⟩))⟩

theorem graph_at (hs : ∀ i, 0 < s i) (hΔ : ∀ i, 0 < Δ i) (mod : I.Moderate fun i => s i / Δ i) :
    D.At p fun ω => ∀ τ ≤ 3 * D.top, D.Graph (W.fibre I ω Δ) τ ((W.fibre I ω Δ).N (D.P s τ)) := by
  suffices D.At p fun ω => D.Graph (W.fibre I ω Δ) (3 * D.top) ((W.fibre I ω Δ).N (D.P s (3 * D.top))) by
    filter_upwards [this] with ω g one τ le using h.graph_mono hs le le_rfl (g one)
  obtain ⟨b, hb⟩ := mod
  obtain ⟨k, hk⟩ := exists_nat_ge (b + 1)
  replace hb : I.SizeLE _ (k - 1) := hb.mono (by linarith)
  have τ4 : 3 * D.top ≤ 4 * D.top := by omega
  clear hk
  induction k generalizing s with
  | zero =>
    have := (h.state hs τ4 (W.generic I)).1.finite
    have l : W.Light (D.P s (3 * D.top)) Δ := (h.height hs τ4).light fun ε hε => by
      filter_upwards [((hb.mul I.hasSize_U.sizeLE).tendsto_zero (by norm_num)).eventually_le_const hε] with i a
      rwa [div_mul_eq_mul_div, div_le_iff₀ (hΔ i)] at a
    filter_upwards [(HeightedPlaceSystem.load_above (W := W) (fun _ : I => p) (.of_forall hΔ)).rk (h.state hs τ4 _).1 l D.y₂] with ω e _
    rw [h.graph_iff_rk hs τ4, e, ← h.graph_iff_rk hs τ4]
    exact fun y a => h.graph (.refl hs) (.refl hs) le_rfl y (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left a))
  | succ k ih =>
    have n := Near.lower (D := D) hs
    filter_upwards [ih n.pos ((hb.mul (HasSize.exp 1).inv.sizeLE).cast (fun i => by ring) (by push_cast; linarith)),
      h.joint (.refl n.pos) n (τ := 3 * D.top) (by have := D.le_top; omega) le_rfl] with ω a b one
    obtain ⟨g, le⟩ := b one Δ (a one)
    exact fun y a => g y (le (AddSubgroup.mem_sup_left a))

theorem hasUnit : D.HasUnit p := fun Δ hΔ mod => by
  have := D.le_top
  have one (i : I) : 0 < (1 : I → ℝ) i := one_pos
  filter_upwards [h.graph_at one hΔ (by simpa [Pi.inv_def] using mod),
    h.joint (.refl one) (.refl one) (τ := D.top) (by omega) (by omega)] with ω a b o
  exact le_sup_right.trans (b o Δ (a o _ (by omega))).2

theorem mem_near (n : D.Near δ s) (n' : D.Near δ s') (hΔ : ∀ i, 0 < Δ i) (mod : I.Moderate fun i => s i / Δ i) :
    D.At p fun ω => ∀ τ ≤ 3 * D.top, let φ := W.fibre I ω Δ
      ∀ y ∈ φ.N (D.P s' τ), φ.hom D.y₂ y ∈ φ.N (D.Zx s τ) → y ∈ φ.N (D.P s τ) := by
  have := D.le_top
  filter_upwards [h.graph_at n.pos' hΔ mod, h.joint n n' (τ := 3 * D.top) (by omega) le_rfl] with ω a b o τ le
  intro φ y hy k
  obtain ⟨g, sub⟩ := b o Δ (a o _ le_rfl)
  obtain ⟨z, hz, e⟩ := (h.onto n.pos' (by omega) (a o τ le)).ge k
  have e : φ.hom D.y₂ (y - z) = 0 := by rw [map_sub, e, sub_self]
  suffices y - z ∈ D.real φ τ by simpa using AddSubgroup.add_mem _ (h.real_le φ n.pos' (by omega) ⟨this, e⟩) hz
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨_, hn⟩ := I.exists_powSize ℤ_[2] (Nat.cast_nonneg (α := ℝ) b)
  have c := hn.intSize_pow
  rw [hb] at g sub
  refine mem_real.2 fun l => h.cancel_β φ (τ' := τ + 3) (by omega) (by omega) c _ (mem_real.1
    (sub_mem (h.le_real φ n'.pos' (by omega) hy) (h.le_real φ n.pos' (by omega) hz)) l) ?_
  rw [← hom_times]
  refine mem_real.1 (g _ ?_ (by rw [hom_times, e, map_zero])) l
  rw [map_sub]
  exact sub_mem (sub (AddSubgroup.mem_sup_left (h.times_P φ n'.pos' (by omega) c.int_sizeLE y hy)))
    (AddSubgroup.mem_sup_left (h.times_P φ n.pos' (by omega) c.int_sizeLE z hz))

theorem same_at (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (r : I.HasSize (s' / s) 0) (hΔ : ∀ i, 0 < Δ i)
    (mod : I.Moderate fun i => s i / Δ i) (le : I.Negligible (Δ * D.x / s)) :
    D.At p fun ω => ∀ τ ≤ 3 * D.top, (W.fibre I ω Δ).N (D.P s' τ) = (W.fibre I ω Δ).N (D.P s τ) := by
  filter_upwards [h.mem_near (.refl hs) (.of_size hs hs' r le_rfl (by positivity)) hΔ mod,
    nearly_forall fun τ : {τ // τ ≤ 3 * D.top} => h.same hs hs' r le τ.2] with ω a b o τ le
  have τ4 : τ ≤ 4 * D.top := by omega
  have e := (h.state hs τ4 _).2.1.def_N.eq_of_dim_le (h.state hs' τ4 _).2.1.def_N (b ⟨τ, le⟩ o)
    (by rw [(h.dims _ hs τ4).2.1, (h.dims _ hs' τ4).2.1])
  exact (h.state hs' τ4 _).1.def_N.eq_of_dim_le (h.state hs τ4 _).1.def_N
    (fun y hy => a o τ le y hy (e.ge (h.Map_secondCoordinate_le _ hs' τ4 ⟨y, hy, rfl⟩))) (by rw [(h.dims _ hs τ4).1, (h.dims _ hs' τ4).1])

theorem fixed_at (hs : ∀ i, 0 < s i) (hΔ : ∀ i, 0 < Δ i) {b : ℝ} (h0 : 0 ≤ b)
    (hb : I.HasSize (fun i => s i / (Δ i * D.x i)) b) (τ3 : τ ≤ 3 * D.top) : D.At p fun ω => let φ := W.fibre I ω Δ
      ∀ y, φ.hom (D.conj fun i => W.frob (ω i)) (φ.hom D.y₂ y) = φ.hom D.y₂ y →
        (y ∈ φ.N (D.P s τ) ↔ y ∈ φ.N (D.P (Δ * D.x) τ)) := by
  have pos (i) : 0 < (Δ * D.x) i := mul_pos (hΔ i) (D.x_pos i)
  have step {δ s s' : I → ℝ} {b b' : ℝ} (n : D.Near δ s) (n' : D.Near δ s') (h0 : 0 ≤ b) (h0' : 0 ≤ b')
      (hb : I.HasSize (fun i => s i / (Δ i * D.x i)) b) (hb' : I.HasSize (fun i => s' i / (Δ i * D.x i)) b') :
      D.At p fun ω => let φ := W.fibre I ω Δ
        ∀ y, φ.hom (D.conj fun i => W.frob (ω i)) (φ.hom D.y₂ y) = φ.hom D.y₂ y →
          y ∈ φ.N (D.P s' τ) → y ∈ φ.N (D.P s τ) := by
    filter_upwards [h.mem_near n n' hΔ ((hb.mul D.size_x).cast (fun i => by have := D.x_pos i; field_simp) rfl).moderate,
      h.fixed (Δ := Δ) n'.pos' n.pos' (hb'.inv.sizeLE.cast (by simp) (by linarith))
        (hb.inv.sizeLE.cast (by simp) (by linarith)) τ3] with ω a c o _ y e hy
    exact a o τ τ3 y hy (c o _ (h.Map_secondCoordinate_le _ n'.pos' (by omega) ⟨y, hy, rfl⟩) e)
  obtain ⟨k, hk⟩ := exists_nat_ge (b - 1)
  induction k generalizing s b with
  | zero =>
    have n : D.Near (Δ * D.x) s := .of_size pos hs hb h0 (by push_cast at hk; linarith [D.one_le_a])
    have z : I.HasSize (fun i => (Δ * D.x) i / (Δ i * D.x i)) 0 := HasSize.one.cast (fun i => (div_self (pos i).ne').symm) rfl
    filter_upwards [step n (.refl pos) h0 le_rfl hb z, step (.refl pos) n le_rfl h0 z hb] with ω a c o _ y e
    exact ⟨c o y e, a o y e⟩
  | succ k ih =>
    rcases le_total b 1 with le | le
    · exact ih hs h0 hb (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have n := Near.lower (D := D) hs
    have z : I.HasSize (fun i => s i / Real.exp (1 * I.U i) / (Δ i * D.x i)) (b - 1) :=
      (hb.div (.exp 1)).cast (fun i => by ring) rfl
    have h1 : 0 ≤ b - 1 := by linarith
    filter_upwards [step n (.refl n.pos) h0 h1 hb z, step (.refl n.pos) n h1 h0 z hb,
      ih n.pos h1 z (by push_cast at hk; linarith)] with ω a c d o _ y e
    exact .trans ⟨c o y e, a o y e⟩ (d o y e)

end Basic
end Flags
end ShtukaTheory.Positive
