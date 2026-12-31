import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.EdgeBases

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling ValuedField
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std volume hodge)
open Sections (Mapping)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {μ : Mapping G Y} {U U₁ U' T O O' : Set Site} {J : Type} [Fintype J]
  {H H' D D' Δ F : Filling.Divisor n} {η ζ δ t s σ κ β v : ℝ} {k M : ℕ} {N : Deg} {g : G}
set_option linter.unusedSectionVars false

structure EdgeLatticeBounds (μ : Mapping G Y) (H H' D D' F : Filling.Divisor n) (k : ℕ) (N : Deg) (j β ζ v : ℝ) : Prop where
  pos : 0 < β ∧ 0 < ζ ∧ 0 ≤ F
  flat : Y.gauss.height D = 0 ∧ Y.gauss.height D' = 0
  wide (i : Fin 2) : n ≤ deg D i ∧ n ≤ deg D' i
  thick : deg (D + D' + hodge n (k • (N + (N + N + (1 + 1))))) ≤ deg H
  more : deg (H + F) ≤ deg H'
  cuts : Thick μ D H v
  broad (i : Fin 2) : μ.framed.width (deg D') i ∈ Set.Ioc 1 v
  vol (c : Deg) : c ≤ N + N + N → volume (D + D' + hodge n (k • c)) ≤ volume (hodge n (k • c)) + β
  ore : volume (hodge n (k • (N + N)) + std n 1 + F) < volume F * (1 + ζ / 2)
  slide : (3 * j + 3) * (ζ * volume H) ≤ β

structure Fine (n : ℕ) (H : Filling.Divisor n) (j t δ η : ℝ) : Prop where
  pos : 0 < t ∧ 0 < δ ∧ 0 < η ∧ 1 ≤ j
  le : t ≤ 1 ∧ δ ≤ 1 / 2
  step (D D' : Filling.Divisor n) : deg D ∈ Set.Icc 0 (deg H) → (∀ i, deg D' i ≤ deg D i + 4 * δ) → volume D' ≤ volume D + t * t / (2 * j)
  rank : 2 * (volume H * η) ≤ t * t / (2 * j)

theorem Fine.small {j} (f : Fine n H j t δ η) : t * t / (2 * j) ≤ t * t ∧ t * t ≤ t :=
  ⟨div_le_self (mul_self_nonneg t) (by linarith [f.pos.2.2.2]), mul_le_of_le_one_left f.pos.1.le f.le.1⟩

namespace End
variable {E : End Y H} {E' : End Y H'}

theorem Base.half' {P C m Z b c} {f : J → _} (h : E.Base P U D Δ k N C m Z t s) (eq : rk m * E.unit = κ) (l : U ⊆ U₁ ∧ U₁ ⊆ U') (p : 0 < σ) (fine : Fine n H' (Fintype.card J) t δ η)
    (thick : deg H ≤ deg H') (wide : ∀ i, n ≤ deg D i) (step : ∀ i, deg Δ i = δ) (r : Ready (hodge n (k • b)) Δ η c f) (q : b ≤ N + N) (den : c ∈ E.ring ∧ Off U c)
    (num : ∀ j, f j ∈ E.ring ∧ Off U (f j)) (onto : ∀ i ≤ 1, ∀ j ≤ 1, exc (P.w (0, i) (0, j)) ((E.op c).image (P.w (0, i + 1) (0, j)) ⊔ P.z (0, i) (0, j)) ≤ κ * (4 * t)) :
    (h.scaledWing eq l p).Half b (E.op c) (E.op <| f ·) := by
  subst eq
  have few {D : Filling.Divisor n} (l : deg D ≤ deg H) := mul_le_mul_of_nonneg_right (Divisor.volume_le (l.trans thick)) fine.pos.2.2.1.le
  refine h.half l p r q den num fine.le.1 (by linarith [few le_rfl, fine.rank, fine.small.1, mul_self_nonneg t]) (fun a o i j => ?_) onto
  have w (x) : n ≤ deg (spot D Δ k (a, i + 1)) x + 1 := by
    have : (0 : ℝ) ≤ k * a x := by positivity
    rw [deg_spot, step]; interval_cases i <;> push_cast <;> linarith [wide x, fine.le.2]
  have le := h.deg_le (le_add_right (le_add_right o)) (i + 1)
  refine ⟨w, (le_div_iff₀' (one_pos.trans_le fine.pos.2.2.2)).1 ?_⟩
  have x := fine.step _ (spot D Δ k (a, i + 1) + Δ) ⟨fun x => le_of_add_le_add_right ((w x).trans' (by simpa using NeZero.one_le)), le.trans thick⟩
    fun x => by rw [map_add, Pi.add_apply, step]; linarith [fine.pos.2.1]
  have y := few (D := spot D Δ k (a, i + 1) + (hodge n (k • b) + Δ)) ((h.deg_le' (add_le_add o (le_add_right q)) i).trans_eq' (by rw [spot_add, spot_succ a i]; congr 1; abel))
  have z := fine.rank
  rw [mul_comm 2 (Fintype.card J : ℝ), ← div_div] at x z; linarith only [x, y, z, few le]

namespace Faces
variable (h : E.Faces E') (all : μ.V.frames ⊆ μ.var.frames) {Z u} {turn : Turns μ Z g u} {j : ℝ}
include h all

set_option maxHeartbeats 600000 in
theorem thin_onto {ξ} (p : EdgeLatticeBounds μ H H' D D' F k N j β ζ v) (f : Fine n H' j t δ η) (broad : ∀ i, 1 ≤ μ.framed.width (deg (spot D' (δ • std n 1) k (0, 2))) i)
    (ρ : turn.Row J (E.room E') ξ (δ • std n 1) F η ζ) : ∀ᶠ α in G.thin, ∀ i ≤ 1, ∀ j ≤ 1,
    letI P := E.board μ E' (spot D (turn.div (δ • std n 1)) k) (spot D' (δ • std n 1) k) α g
    exc (P.w (0, i) (0, j)) ((E.op (ρ.c ∘ μ.T.move u)).image (P.w (0, i + 1) (0, j)) ⊔ P.z (0, i) (0, j)) ≤ E'.mass μ α * E.unit * (4 * t) ∧
      exc (P.w (0, i) (0, j)) ((E'.op ρ.c).image (P.w (0, i) (0, j + 1)) ⊔ P.z (0, i) (0, j)) ≤ E'.mass μ α * E.unit * (4 * t) := by
  obtain ⟨t₀, δ₀, η₀, -⟩ := f.pos
  have z : 0 ≤ δ • std n 1 := smul_nonneg δ₀.le (Divisor.std_nonneg zero_le_one)
  have step (i) : deg (δ • std n 1) i = δ := by simp
  generalize δ • std n 1 = Δ at *
  have two : (2 : ℝ) ≤ n := mod_cast Nat.AtLeastTwo.prop
  have thick : deg (D + D') ≤ deg H := p.thick.trans' (Divisor.deg_le (le_add_of_nonneg_right (Divisor.std_nonneg fun _ => Nat.cast_nonneg _)))
  have more : deg H ≤ deg H' := p.more.trans' (Divisor.deg_le (le_add_of_nonneg_right p.pos.2.2))
  have a : deg D ≤ deg H := thick.trans' fun i => by simp; linarith [(p.wide i).2]
  have b : deg D' ≤ deg H' := (thick.trans more).trans' fun i => by simp; linarith [(p.wide i).1]
  have small {i : ℕ} (l : i ≤ 2) : i * δ ≤ 2 * δ := mul_le_mul_of_nonneg_right (mod_cast l) δ₀.le
  have amp {i} (l : i ≤ 2) : (spot D (turn.div Δ) k (0, i)).Ample ∧ (spot D' Δ k (0, i)).Ample := by
    constructor <;> intro x <;> simp only [deg_spot, turn.deg_div, step, Pi.zero_apply, Nat.cast_zero] <;> linarith [p.wide x, small l, f.le.2]
  have le {D Δ : Filling.Divisor n} (p : 0 ≤ Δ) (i) : spot D Δ k (0, i) ≤ D := by simpa using spot_le p (le_refl 0) i
  have le' (i) := (Divisor.deg_le (le z i)).trans b
  have close (i) (x : i ≤ 2) (j) (y : j ≤ 2) := h.thin_close all t₀ p.cuts (turn.div_nonneg z) z a b (amp x).1 (amp y).2
    (fun c => ⟨(broad c).trans (μ.width_mono (fun c => by simp only [deg_spot, step]; push_cast; linarith [small y]) c), (μ.width_mono (Divisor.deg_le (le z j)) c).trans (p.broad c).2⟩)
    ((f.step _ _ ⟨((amp y).2.add_left (amp x).1.nonneg).nonneg, (Divisor.deg_le (add_le_add (le (turn.div_nonneg z) i) (le z j))).trans (thick.trans more)⟩ fun c => by
      simp only [map_add, Pi.add_apply, deg_spot, turn.deg_div, step, Pi.zero_apply, Nat.cast_zero]; linarith [small x, small y]).trans (add_le_add le_rfl (f.small.1.trans f.small.2))) g
  have m : ρ.c ∈ _ := ρ.mem ρ.o 0
  have rank {a} (h : 1 - η ≤ Y.gauss.length 0 1 a) : 1 - 2 * η < Y.gauss.rank a := by linarith [Y.gauss.length_le zero_le_one a]
  filter_upwards [(Set.finite_Iic 2).eventually_all.2 fun i x => (Set.finite_Iic 2).eventually_all.2 (close i x), (Set.finite_Iic 1).eventually_all.2 fun j y =>
    (μ.framed.thin_fits (amp (Nat.le_succ_of_le y)).2).and (h.thin_full μ (D' := spot D' Δ k (0, j)) ⟨m.1, Off.right m.2⟩ ((Off.left m.2).mono E.sites_le)
      (by rw [spot_succ 0 j, add_sub_cancel_left]; exact ρ.right.den.1.1) (amp (i := j + 1) (Nat.succ_le_succ y)).2 (Divisor.deg_le ((le_add_of_nonneg_right z).trans (spot_succ 0 j).ge))
      (le' j) (rank ρ.right.den.2) g)] with α close full i x j y
  have left := h.full_left μ (g := g) (move_mem (μ := μ) ⟨m.1, Off.left m.2⟩ u) (fun _ => (Off.right m.2).mono E'.sites_le _) (full j y).1 (le' j) (rank ρ.left.den.2).le
  have r : 2 * η * (rk (E.R H) * E'.mass μ α) ≤ E'.mass μ α * E.unit * t := by
    have : 0 ≤ E'.mass μ α * E.unit := mul_nonneg (mul_nonneg (rk_nonneg _) (mul_nonneg μ.framed.degree_pos.le α.area_nonneg)) E.unit_pos.le
    grw [E.rk_R le_rfl, ← (f.rank.trans f.small.1).trans f.small.2, ← Divisor.volume_le more]; linarith only
  have top := (close i (Nat.le_succ_of_le x) j (Nat.le_succ_of_le y)).2
  exact ⟨(excess_mono₃ le_rfl (sup_le_sup_left (inf_le_inf_left _ inf_le_right) _)).trans ((left.exc_image_sup_inf_le (inf_le_inf_right _ (E.R_le _)) (Lin.Map.image_le_iff.2 fun _ a => Lin.Map.mem_preimage.2
      ((h.moves_left (μ := μ) (α := α) (g := g) (X' := spot D' Δ k) (move_mem (μ := μ) ⟨m.1, Off.left m.2⟩ u) (fun _ => (Off.right m.2).mono E'.sites_le _) ρ.left.den.1.1 (spot_succ 0 i)).w a))).trans
      (by linarith only [top, r, (close (i + 1) (Nat.succ_le_succ x) j (Nat.le_succ_of_le y)).1])),
    (excess_mono₃ le_rfl (sup_le_sup_left (inf_le_inf_left _ inf_le_right) _)).trans (((full j y).2.exc_image_sup_inf_le (inf_le_inf_right _ (E.R_le _)) (Lin.Map.image_le_iff.2 fun _ a => Lin.Map.mem_preimage.2
      ((h.moves_right (μ := μ) (α := α) (g := g) (X := spot D (turn.div Δ) k) ⟨m.1, Off.right m.2⟩ ((Off.left m.2).mono E.sites_le) ρ.right.den.1.1 z (spot_succ 0 j)).w a))).trans
      (by linarith only [top, r, (close i (Nat.le_succ_of_le x) (j + 1) (Nat.succ_le_succ y)).1]))⟩

set_option maxHeartbeats 1000000 in
theorem thin_good (turn : Turns μ Z g u) (pure : Pure μ) (le : ∀ i, (k • (N + N)) i ≤ M) (p : EdgeLatticeBounds μ H H' D D' F k N (Fintype.card (Fin 2 → Fin n → Fin (M + 1))) β ζ v)
    (count : T.Countable) (off : Disjoint (E.room E') T) (o : O ⊆ T) (o' : O' ⊆ T) (apart : Disjoint O O') (pos : 0 < σ) {φ r : ℝ} (z : φ ∈ Set.Ioc 0 1)
    (big : 2 * ((Finset.Iic N).card * (Finset.Iic N).card * (23 * (σ * (volume H + 12 * β) + 48 * β))) ≤ φ * r) :
    ∃ (Δ Δ' t : _) (U U' : Set Site) (l : U ⊆ Tᶜ) (l' : U' ⊆ Tᶜ), ∀ᶠ α in G.thin, letI P := E.board μ E' (spot D Δ k) (spot D' Δ' k) α g; letI κ := E'.mass μ α * E.unit
    letI F := (φ, κ * r) + (20 : ℝ) • (σ, κ * (48 * β))
    ∃ (C m Z C' m' Z' : _) (e : rk m * E.unit = κ) (e' : rk m' * E'.unit = κ) (b : E.Base P U D Δ k N C m Z t (48 * β)) (b' : E'.Base P.swap U' D' Δ' k N C' m' Z' t (48 * β)) (X : _),
      (b.scaledWing e ⟨l, Set.compl_subset_compl.2 o⟩ pos).Good (F + F) X ∧ (b'.scaledWing e' ⟨l', Set.compl_subset_compl.2 o'⟩ pos).Good (F + F) fun b a => X a b := by
  have one : (1 : ℝ) ≤ Fintype.card (Fin 2 → Fin n → Fin (M + 1)) := Nat.one_le_cast.2 Fintype.card_pos
  have rows {U δ η} (c : Set.Countable U) (d : 0 < δ) (d' : δ ≤ 1) (e : 0 < η) (e' : η ≤ ζ / 2) := Turns.exists_rows (ξ := fun ξ : Set.Iic (N + N) => k • ξ.1) fun ξ =>
    turn.nonempty_row (E := F) (ζ := ζ) pure c (fun i => (Nat.mul_le_mul_left k (ξ.2 i)).trans (le i)) d e (by
      have : volume (hodge n (k • ξ.1) + δ • std n 1 + F) ≤ volume (hodge n (k • (N + N)) + std n 1 + F) := Divisor.volume_le (Divisor.deg_le (add_le_add (add_le_add
        (std_mono fun i => Nat.cast_le.2 (Nat.mul_le_mul_left k (ξ.2 i))) (smul_le_of_le_one_left (Divisor.std_nonneg zero_le_one) d')) le_rfl))
      linarith! [p.ore, mul_le_mul_of_nonneg_left e' F.volume_nonneg])
  obtain ⟨J, _, one, p, rows⟩ : ∃ (J : Type) (_ : Fintype J), (1 : ℝ) ≤ Fintype.card J ∧ EdgeLatticeBounds μ H H' D D' F k N (Fintype.card J) β ζ v ∧ ∀ {U δ η}, Set.Countable U → 0 < δ → δ ≤ 1 → 0 < η →
      η ≤ ζ / 2 → ∃ T : Set Site, T.Countable ∧ Disjoint U T ∧ Nonempty (∀ ξ : Set.Iic (N + N), turn.Row J Tᶜ (k • ξ.1) (δ • std n 1) F η ζ) := ⟨_, _, one, p, rows⟩
  have tiny (c : ℝ) {ε} (p : 0 < ε) := (Continuous.tendsto' (f := (c * ·)) (by fun_prop) 0 0 (mul_zero _)).eventually_le_const p
  obtain ⟨t, t₀, t₁, a₁, a₂⟩ := ((eventually_le_nhds one_pos).and ((tiny (4 * (1 + Fintype.card J * (1 + Fintype.card J * 5))) pos).and
    (tiny (4 * (1 + Fintype.card J * (1 + Fintype.card J * 5))) p.pos.1))).exists_gt
  have ε₀ : 0 < t * t / (2 * Fintype.card J) := by positivity
  obtain ⟨δ, δ₀, δ₁, step, broad⟩ := ((eventually_le_nhds one_half_pos).and (((Continuous.tendsto' (f := ((4 : ℝ) * ·)) (by fun_prop) 0 0 (mul_zero _)).eventually
    (eventually_volume n (deg H') ε₀)).and (eventually_all.2 fun i => (Continuous.tendsto' (f := fun δ : ℝ => μ.framed.width (deg (spot D' (δ • std n 1) k (0, 2))) i)
      (by simp only [spot, map_sub, map_nsmul, map_smul]; fun_prop) 0 _ (by simp [spot])).eventually_const_le (p.broad i).1))).exists_gt
  obtain ⟨η, η₀, η₁, η₂⟩ := ((tiny 6 p.pos.2.1).and (tiny (2 * volume H') ε₀)).exists_gt
  have fine : Fine n H' (Fintype.card J) t δ η := ⟨⟨t₀, δ₀, η₀, one⟩, ⟨t₁, δ₁⟩, step, by rwa [← mul_assoc]⟩
  have room := E.countable.union E'.countable
  obtain ⟨T₁, c₁, d₁, ⟨ρ₁⟩⟩ := rows (room.union count) δ₀ (by linarith only [δ₁]) η₀ (by linarith only [η₀, η₁])
  obtain ⟨T₂, c₂, d₂, ⟨ρ₂⟩⟩ := rows ((room.union count).union c₁) δ₀ (by linarith only [δ₁]) η₀ (by linarith only [η₀, η₁])
  have nn : 0 ≤ δ • std n 1 := smul_nonneg δ₀.le (Divisor.std_nonneg zero_le_one)
  have two : (2 : ℝ) ≤ n := mod_cast Nat.AtLeastTwo.prop
  have amp : D.Ample ∧ D'.Ample := by constructor <;> intro i <;> linarith only [p.wide i, two]
  have more : deg H ≤ deg H' := p.more.trans' (Divisor.deg_le (le_add_of_nonneg_right p.pos.2.2))
  have thick : deg (D' + hodge n (k • (N + (N + N + (1 + 1))))) ≤ deg H := p.thick.trans' (by simpa only [map_add, add_le_add_iff_right, le_add_iff_nonneg_left] using amp.1.nonneg)
  have few : (Fintype.card J + 1) * (4 * t) ≤ β ∧ t ≤ β := by
    have : 0 ≤ Fintype.card J * t ∧ 0 ≤ Fintype.card J * Fintype.card J * t := ⟨by positivity, by positivity⟩
    constructor <;> linarith only [this, a₂, t₀]
  have sub {S} : (T ∪ (T₁ ∪ T₂) ∪ S)ᶜ ⊆ Tᶜ := fun _ a b => a (.inl (.inl b))
  have thin {T₁} (d : Disjoint (E.room E' ∪ T) T₁) (ρ : ∀ ξ : Set.Iic (N + N), turn.Row J T₁ᶜ (k • ξ.1) (δ • std n 1) F η ζ) := eventually_all.2 fun ξ =>
    letI ρ := (ρ ξ).mono (d.mono_left le_sup_left).subset_compl_right
    (h.thin_onto all p fine broad ρ).and ((Set.finite_Iic N).eventually_all.2 fun c l => h.thin_slides (D := D) (D' := D') all room le_sup_left le_sup_right ρ η₀ η₁ nn p.pos.2.2
      (fun i => by simp [deg_spot]; linarith only [(p.wide i).2, two, δ₁]) c (p.more.trans' (by
        rw [map_add, map_add]; exact add_le_add (thick.trans' (Divisor.deg_le ((spot_le nn (add_le_add l (le_add_right ξ.2)) 0).trans_eq (spot_zero _)))) le_rfl)))
  refine ⟨turn.div (δ • std n 1), δ • std n 1, t, _, _, sub (S := E.sites), sub (S := E'.sites), ?_⟩
  filter_upwards [h.thin_bases all (count.union (c₁.union c₂)) (off.union_right ((d₁.union_right (d₂.mono_left le_sup_left)).mono_left le_sup_left)) t₀ few.2 (turn.div_nonneg nn) nn amp.1 amp.2
    ⟨p.flat.1, turn.height_div (Submodule.smul_mem _ _ (Cover.Points.std_toric 1))⟩ ⟨p.flat.2, by simp⟩
    (p.thick.trans' (by simpa only [map_add, add_le_add_iff_right, le_add_iff_nonneg_right] using amp.2.nonneg)) (thick.trans more) p.cuts (Set.Ioc_subset_Icc_self <| p.broad ·) p.vol g,
    thin d₁ ρ₁, thin (d₂.mono_left le_sup_left) ρ₂, Cell.thin_ne_zero] with α ⟨C, m, Z, C', m', Z', e, e', b, b'⟩ thin₁ thin₂ zero
  have κ₀ : 0 < E'.mass μ α * E.unit := mul_pos (mul_pos E'.rk_Q_pos (mul_pos μ.framed.degree_pos (Cell.area_pos.2 zero))) E.unit_pos
  have slide : (3 * Fintype.card J + 3) * (ζ * (rk (E.R H) * E'.mass μ α)) ≤ E'.mass μ α * E.unit * β := by grw [← p.slide, E.rk_R le_rfl]; linarith only
  generalize E'.mass μ α * E.unit = κ at *
  have mem {T₁ a H} {A : End Y H} (l : A.home ∪ A.spare ⊆ E.room E') (d : Disjoint (E.room E' ∪ T) T₁) {S} (s : T₁ ⊆ S) (m : a ∈ Y.ringOff T₁ᶜ) : a ∈ A.ring ∧ Off (T ∪ S ∪ A.sites)ᶜ a :=
    ⟨mem_of m (d.mono_left (le_sup_of_le_left l)), Off.mono m.2 fun _ a b => a (.inl (.inr (s b)))⟩
  have left {S ξ s} (b : E.Base _ _ D (turn.div (δ • std n 1)) k N C m Z t s) (d) (l : S ⊆ T₁ ∪ T₂) (ρ : turn.Row J Sᶜ (k • ξ) (δ • std n 1) F η ζ) (q) :=
    Base.half' (P := E.board μ E' (spot D (turn.div (δ • std n 1)) k) (spot D' (δ • std n 1) k) α g) b e ⟨sub, Set.compl_subset_compl.2 o⟩ pos fine more (p.wide · |>.1)
      (by rw [turn.deg_div]; simp) ρ.left q (mem le_sup_left d l (move_mem (ρ.mem ρ.o 0) u)) fun j => mem le_sup_left d l (mul_mem (ρ.mem j 1) (move_mem (ρ.mem j 2) u))
  have β₀ := mul_pos κ₀ p.pos.1
  replace b' := b' fun c l => by
    obtain ⟨onto, s⟩ := thin₁ ⟨c, l⟩
    have := (s 0 (Set.mem_Iic.2 zero_le) _ slide).1.le_excess_edgeRow_add (left (b _ le_rfl) d₁ le_sup_left (ρ₁ ⟨c, l⟩) l fun i x j y => (onto i x j y).1) l
      (.near_of_excess_le₂ (by simpa using t₀.le) (onto 0 zero_le_one 0 zero_le_one).2)
    rw [span_lat, (b _ le_rfl).const.rk_eq ((b _ le_rfl).deg_le (le_add_right l) 0), e] at this
    linarith only [this, mul_le_mul_of_nonneg_left few.1 κ₀.le]
  replace b := b (48 * β) (by linarith only [p.pos.1])
  refine ⟨C, m, Z, C', m', Z', e, e', b, b', ?_⟩
  have right {S ξ} (d) (l : S ⊆ T₁ ∪ T₂) (ρ : turn.Row J Sᶜ (k • ξ) (δ • std n 1) F η ζ) (q) := b'.half' e' ⟨sub, Set.compl_subset_compl.2 o'⟩ pos fine le_rfl (p.wide · |>.2)
    (by simp) ρ.right q (mem le_sup_right d l (ρ.mem ρ.o 0)) fun j => mem le_sup_right d l (ρ.mem j 2)
  have loose := slide.trans (show _ ≤ κ * (48 * β) by linarith only [β₀])
  have d₃ := d₂.mono_left le_sup_left
  have lies {H} {A : End Y H} {U d u} : u ∈ A.ops U d → u ∈ A.op '' Y.ringOff U := fun ⟨a, m, e⟩ => ⟨a, ⟨m.1.1.1, m.1.2⟩, e⟩
  have app {u v : SideOperator K} (h : Commute u v) (x) : u (v x) = v (u x) := congr($h.eq x)
  refine Board.LeftSideLatticeData.exists_good (ι := J) (r := κ * (volume H + 12 * β)) (F := (φ, κ * r))
    (fun ξ q => let ξ : Set.Iic (N + N) := ⟨ξ, Set.mem_Iic.2 (le_add_right q)⟩; let ρ := ρ₁ ξ
      ⟨_, _, _, _, E.op '' Y.ringOff T₁ᶜ ∪ E'.op '' Y.ringOff T₁ᶜ, ⟨.inl ⟨_, move_mem (a := ρ.c) (ρ.mem ρ.o 0) u, rfl⟩, .inr ⟨ρ.c, ρ.mem ρ.o 0, rfl⟩,
        fun j => ⟨.inl ⟨ρ.v * ρ.f j ∘ μ.T.move u, mul_mem (ρ.mem j 1) (move_mem (ρ.mem j 2) u), rfl⟩, .inr ⟨ρ.f j, ρ.mem j 2, rfl⟩⟩⟩,
      left b d₁ le_sup_left ρ ξ.2 fun i x j y => ((thin₁ ξ).1 i x j y).1, right d₁ le_sup_left ρ ξ.2 fun i x j y => ((thin₁ ξ).1 j y i x).2,
      fun a b => app (h.commute off (d₁.mono_left le_sup_left) (d₁.mono_left le_sup_right) _ (.inl (lies a)) _ b),
      fun l => (((thin₁ ξ).2 _ l _ loose).1.near pos.le).1, fun l => (((thin₁ ξ).2 _ l _ loose).1.near pos.le).2⟩)
    (fun ξ q => let ξ : Set.Iic (N + N) := ⟨ξ, Set.mem_Iic.2 (le_add_right q)⟩; let ρ := ρ₂ ξ
      ⟨_, _, _, _, E.op '' Y.ringOff T₂ᶜ ∪ E'.op '' Y.ringOff T₂ᶜ, ⟨.inr ⟨ρ.c, ρ.mem ρ.o 0, rfl⟩, .inl ⟨_, move_mem (a := ρ.c) (ρ.mem ρ.o 0) u, rfl⟩,
        fun j => ⟨.inr ⟨ρ.f j, ρ.mem j 2, rfl⟩, .inl ⟨ρ.v * ρ.f j ∘ μ.T.move u, mul_mem (ρ.mem j 1) (move_mem (ρ.mem j 2) u), rfl⟩⟩⟩,
      right d₃ le_sup_right ρ ξ.2 fun i x j y => ((thin₂ ξ).1 j y i x).2, left b d₃ le_sup_right ρ ξ.2 fun i x j y => ((thin₂ ξ).1 i x j y).1,
      fun a b => app (h.commute off (d₃.mono_left le_sup_left) (d₃.mono_left le_sup_right) _ (.inr (lies a)) _ b),
      fun l => (((thin₂ ξ).2 _ l _ loose).2.near pos.le).1, fun l => (((thin₂ ξ).2 _ l _ loose).2.near pos.le).2⟩)
    (fun _ _ _ _ _ a _ b => app (h.commute (d₁.mono_left le_sup_left) (d₃.mono_left le_sup_left) (d₂.mono_left le_sup_right) _ a _ b))
    (fun _ a _ b => h.commute (off.mono_right o) (off.mono_right o') apart _ (.inl (lies a)) _ (.inr (lies b))) (mul_pos κ₀ (mul_pos (Nat.ofNat_pos' (n := 48)) p.pos.1)) ?_ z.1 z.2 (fun x a y c => ?_)
    (by linarith only [mul_le_mul_of_nonneg_left big κ₀.le])
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_le_mk, smul_eq_mul]; constructor <;> linarith only [a₁, mul_le_mul_of_nonneg_left a₂ κ₀.le, β₀]
  refine (b.count (le_add_right a) c).trans ?_
  rw [e]; exact (mul_le_mul_of_nonneg_left (add_le_add (Divisor.volume_le (b.deg_le (le_add_right (add_le_add a c)) 0)) (by linarith only)) κ₀.le)

end Faces
end End
end SteinbergForms.Crossing.Diagonal
