import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.FrameGenerators
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.JetBasis

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Finset Filter Topology Filling ValuedField
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std volume hodge)
open Lin.Map (image_le_iff)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {U U₁ U' : Set Site} {J : Type} [Fintype J] {H D Δ d : Filling.Divisor n}
  {a c : Y.Pt → Bop K} {f : J → Y.Pt → Bop K} {η s t θ σ : ℝ} {k : ℕ} {N : Deg} {m Z C : K.Sub Unit} {P : Board K}
set_option linter.unusedSectionVars false

theorem length_step (l : s ≤ t) (p : 0 ≤ s) (a) : Y.gauss.length 0 t a ≤ Y.gauss.length 0 s a + (t - s) := by
  refine (Y.gauss.mean.mono (g := fun y => lenIn 0 s (a y) + (t - s)) fun y => ?_).trans_eq (by rw [Weight.map_add]; simp [Frames.List.length])
  exact (len_triangle _ (ball s) (ball t) (inf_le_right.trans_within ⟨s, by simp⟩) ⟨t - s, by simp⟩).trans_eq
    (congrArg _ (by simpa [size] using size_eq_mul (sub_nonneg.2 l) (ball s : K.Mod Unit)))

theorem integral_mono (h : Y.Integral D a) (l : D ≤ d) (e : Y.gauss.height D = Y.gauss.height d) : Y.Integral d a :=
  Y.integral_iff.1 ((Y.integral_iff.2 h).vanishes.change (Y.forms_mono l h.1) (by rw [e])).integral

theorem std_mono : Monotone (std n) := fun _ _ l => sub_nonneg.1 (map_sub (std n) .. ▸ Divisor.std_nonneg (sub_nonneg.2 l))

def spot (D Δ : Filling.Divisor n) (k : ℕ) (p : Spot) : Filling.Divisor n := D + hodge n (k • p.1) - p.2 • Δ

@[simp] theorem spot_zero (a) : spot D Δ k (a, 0) = D + hodge n (k • a) := by simp [spot]

theorem spot_add (a b t) : spot D Δ k (a + b, t) = spot D Δ k (a, t) + hodge n (k • b) := by simp only [spot, smul_add, Divisor.hodge_plus]; abel

theorem spot_succ (a t) : spot D Δ k (a, t) = spot D Δ k (a, t + 1) + Δ := by simp only [spot]; module

theorem spot_le (p : 0 ≤ Δ) {a b} (l : a ≤ b) (t) : spot D Δ k (a, t) ≤ spot D Δ k (b, 0) :=
  (sub_le_self _ (nsmul_nonneg p t)).trans ((add_le_add le_rfl (std_mono fun i => Nat.cast_le.2 (Nat.mul_le_mul_left k (l i)))).trans (spot_zero b).ge)

namespace End
variable (E : End Y H)

theorem excess_val₃ {P : Type} {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt T ψ} (t : Cover.Algebraic Y pt T) (f : V.Fits T ψ) (d : Disjoint E.sites T.sites) :
    exc (E.R H ⊓ T.space) (E.val pt T ψ) = rk (E.R H) * (T.unit * ψ.area) := by
  have c := Cover.Lengths.Reads.const (Y := Y) (On.compl (Frame.on_space _) ((E.apart d).mono_left le_sup_left))
  have := excess_inf_jets_eq_rank_mul { E with π := 1, fix := by simp } rfl c (E.reads t d ψ) (On.compl (Frame.on_space _) ((E.apart d).mono_left le_sup_right)) (E.off_value t d ψ)
  rw [c.excess_eq_gauss_mean (E.reads t d ψ), ← (perm E.π).excess_hom_eq, Hom.map_inf] at this
  simpa [R, val, pack, V.exc_K f, -Hom.map_image] using this

structure Base (E : End Y H) (P : Board K) (U : Set Site) (D Δ : Filling.Divisor n) (k : ℕ) (N : Deg) (C m Z : K.Sub Unit) (t s : ℝ) : Prop where
  const : E.Const U m
  pos : 0 < t ∧ 0 ≤ Δ
  flat : Y.gauss.height D = 0 ∧ Y.gauss.height Δ = 0
  thick : deg (spot D Δ k (N + (N + N + (1 + 1)), 0)) ≤ deg H
  whole (p : Spot) : P.w p 0 = E.R (spot D Δ k p) ⊓ C
  le : m ≤ C
  moves {a : Y.Pt → Bop K} {p q : Spot} {d : Filling.Divisor n} : a ∈ E.ring ∧ Off U a → a ∈ Y.forms d → 0 ≤ d → spot D Δ k q = spot D Δ k p + d → P.Moves (E.op a) p q
  stable {a : Y.Pt → Bop K} : a ∈ E.ring ∧ Off U a → (E.op a).image Z ≤ Z
  basis : Near (t, rk m * E.unit * t) (E.M C H) (E.M m H ⊔ sub Z)
  corank : exc (E.R H ⊓ C) Z = rk (E.R H) * rk m
  start : exc (P.z 0 0) Z ≤ rk m * E.unit * t
  null {c : Deg} : c ≤ N + N → exc (P.z (c, 0) 0) Z ≤ rk m * E.unit * (s / 4)
  count {a b : Deg} : a ≤ N + N → b ≤ N → exc (P.w (a, 0) (b, 0)) (P.z (a, 0) (b, 0)) ≤ rk m * E.unit * (volume (spot D Δ k (a + b, 0)) + s / 4)
  small : 8 * t ≤ s

def ops (U : Set Site) (d : Filling.Divisor n) : Set (SideOperator K) := E.op '' {a | (a ∈ E.ring ∧ Off U a) ∧ Y.Integral d a}

namespace Base
variable {E} (h : E.Base P U D Δ k N C m Z t s)
include h

theorem deg_le' {c} (l : c ≤ N + (N + N + (1 + 1))) (t) : deg (spot D Δ k (c, t)) ≤ deg H := (Divisor.deg_le (spot_le h.pos.2 l t)).trans h.thick

theorem deg_le {c} (l : c ≤ N + N + (1 + 1)) (t) : deg (spot D Δ k (c, t)) ≤ deg H := h.deg_le' (le_add_left l) t

theorem tiny : rk m * E.unit * (8 * t) ≤ rk m * E.unit * s := mul_le_mul_of_nonneg_left h.small (mul_nonneg (rk_nonneg m) E.unit_pos.le)

theorem height (p) : Y.gauss.height (spot D Δ k p) = 0 := by simp [spot, hodge, h.flat]

theorem nonneg : 0 ≤ rk m * E.unit * t := mul_nonneg (mul_nonneg (rk_nonneg m) E.unit_pos.le) h.pos.1.le

theorem torsion : Near (0, rk m * E.unit * t) (sub (E.R H ⊓ m) ⊓ sub Z) ⊥ := by
  have a := h.basis.excess_span_le_of_near; have b := exc_eq_exc_sup_add_exc (inf_le_inf_left (E.R H) h.le) Z
  rw [Hom.map_sup, span_lat, span_lat, span_sub] at a; rw [h.corank, excess_eq_rank_sub_rank_inf₂ (E.R H ⊓ m), h.const.rk_eq le_rfl, E.rk_R le_rfl] at b
  rw [← Hom.map_inf, ← sub_eq_bot.2 rfl]; exact .near_of_excess_le₂ le_rfl (by rw [excess_bot₂]; linarith)

theorem saturated : Near (0, rk m * E.unit * t) (sub (E.R H ⊓ m) ⊓ (E.M m H ⊔ sub Z)) (E.M m H) :=
  ((h.torsion.right bot_le).absorb le_rfl).left (by rw [sup_comm, inf_sup_assoc_of_le _ (lat_le_sub _)])

theorem free {c} (l : c ≤ N + N) : Near (0, rk m * E.unit * (s / 4 + t)) (sub (E.R H ⊓ m) ⊓ sub (P.z (c, 0) 0)) ⊥ :=
  (((Near.near_of_excess_le₂ (e := (0, _)) le_rfl (h.null l)).inf _).trans h.torsion).weaken

abbrev endLatticeData (l : U ⊆ U₁ ∧ U₁ ⊆ U') (s₀ : 0 < σ) : P.LeftSideLatticeData (4 * t, rk m * E.unit * (4 * t)) (σ, rk m * E.unit * s) N where
  M p := E.M m (spot D Δ k p)
  L d := E.ops U' (hodge n (k • d))
  L' d := E.ops U₁ (hodge n (k • d))
  I := E.M m H ⊔ sub Z
  le p := lat_mono (h.whole p ▸ inf_le_inf_left _ h.le)
  isometry p q t := by rw [twist_lat, twist_lat]; exact inf_le_inf inf_le_left inf_le_right
  le_L := fun ⟨a, m, e⟩ => ⟨a, ⟨⟨m.1.1, m.1.2.mono l.2⟩, m.2⟩, e⟩
  ops := by
    rintro d _ ⟨a, ⟨m, i⟩, rfl⟩; replace m := m.imp_right (Off.mono · l.1)
    exact ⟨op_le m.1 i (height_std _), fun _ _ => ⟨h.moves m i.1 (Divisor.std_nonneg fun _ => Nat.cast_nonneg _) (spot_add ..),
      h.const.act_M m.1 m.2 i (height_std _) (op_R m.1 i.1 (spot_add ..).ge)⟩⟩
  start := by
    have := h.nonneg; have := h.pos.1
    exact ((h.basis.sup (Near.near_of_excess_le₂ (e := (0, _)) le_rfl h.start)).mono (sup_le_sup_right (lat_mono (h.whole 0 ▸ inf_le_inf_right _ (E.R_le _))) _) (by simp)).weaken
  full {c} l := by
    have := h.tiny
    have le := sub_le_sub_iff_le.2 (inf_le_inf_right m (E.R_le (spot D Δ k (c, 0))))
    have a := ((h.free l).left (inf_le_inf_right _ le)).rk_le; have b := h.count l (b := 0) zero_le
    have e := exc_eq_exc_sup_add_exc ((inf_le_inf_left _ h.le).trans (h.whole (c, 0)).ge) (P.z (c, 0) 0)
    rw [← Hom.map_inf, span_sub, span_eq_bot.2 rfl, rk_bot] at a; rw [excess_eq_rank_sub_rank_inf₂ (_ ⊓ m), h.const.rk_eq (h.deg_le (le_add_right l) 0)] at e; rw [add_zero, Prod.mk_zero_zero] at b
    have x := (((Near.near_of_excess_le₂ (e := (0, rk m * E.unit * (s / 2 + t))) (A := P.w (c, 0) 0) (B := E.R (spot D Δ k (c, 0)) ⊓ m ⊔ P.z (c, 0) 0) le_rfl (by linarith)).trans
      ((((Near.near_of_excess_le₂ (e := (0, _)) le_rfl (h.null l)).inf (sub (P.z (c, 0) 0))).add (sub (E.R (spot D Δ k (c, 0)) ⊓ m))).left (by rw [inf_idem, Hom.map_sup, sup_comm]))).inf (E.M m H ⊔ sub Z))
    rw [inf_comm _ (sub (P.w _ _)), sup_comm (_ ⊓ sub Z), ← inf_sup_assoc_of_le _ (show sub (P.z (c, 0) 0) ⊓ sub Z ≤ E.M m H ⊔ sub Z from inf_le_of_right_le le_sup_right)] at x
    exact (x.trans (((h.saturated.inf _).mono (le_inf inf_le_right (le_inf (inf_le_of_right_le le) inf_le_left)) (inf_le_inf_left _ inf_le_right)).sup (.of_le inf_le_left))).weaken
  free l := by
    have := h.nonneg; have := h.tiny
    exact ((h.free l).left (inf_le_inf_right _ ((lat_mono (inf_le_inf_right m (E.R_le _))).trans (lat_le_sub _)))).weaken
  count a b := by
    rw [freeRk_lat, h.const.rk_eq (h.deg_le (le_add_right (add_le_add a b)) 0)]; linarith [h.count (le_add_right a) b, h.nonneg, h.tiny]

theorem half {b} (l : U ⊆ U₁ ∧ U₁ ⊆ U') (s₀ : 0 < σ) (r : Ready (hodge n (k • b)) Δ η c f) (q : b ≤ N + N) (den : c ∈ E.ring ∧ Off U c) (num : ∀ j, f j ∈ E.ring ∧ Off U (f j)) (one : t ≤ 1)
    (jets : volume H * η ≤ t * t) (fine : ∀ a ≤ N, ∀ i ≤ 1, letI D := spot D Δ k (a, i + 1); (∀ k, n ≤ deg D k + 1) ∧
      Fintype.card J * (volume (D + Δ) - volume D * (1 - η) + volume (D + (hodge n (k • b) + Δ)) * η) ≤ t * t)
    (onto : ∀ i ≤ 1, ∀ j ≤ 1, exc (P.w (0, i) (0, j)) ((E.op c).image (P.w (0, i + 1) (0, j)) ⊔ P.z (0, i) (0, j)) ≤ rk m * E.unit * (4 * t)) :
    (h.endLatticeData l s₀).Half b (E.op c) (E.op <| f ·) where
  int := op_le den.1 r.den.1 h.flat.2
  den _ _ := h.moves den r.den.1.1 h.pos.2 (spot_succ ..)
  num j a t := h.moves (num j) (r.num j).1.1 (add_nonneg (Divisor.std_nonneg fun _ => Nat.cast_nonneg _) h.pos.2) (by rw [spot_add, spot_succ a t]; abel)
  keeps j := (act_sup ..).trans_le (sup_le_sup (h.const.act_M (num j).1 (num j).2 (r.num j).1 (by simp [hodge, h.flat]) (Faces.left_jets (num j).1))
    ((act_sub ..).trans_le (sub_le_sub_iff_le.2 (h.stable (num j)))))
  onto i j := .near_of_excess_le₂ (by simpa using h.pos.1.le) (onto _ i _ j)
  div i := by
    have p := h.pos.1; have := h.nonneg
    have x := (h.const.near_jets (η := η / t) den r.den.1 h.flat.2 p (by rw [mul_sub, mul_div_cancel₀ _ p.ne']; linarith [length_step one p.le c, r.den.2])).weaken
      (f := (t, rk m * E.unit * t)) ⟨le_rfl, mul_le_mul_of_nonneg_left (by rwa [← mul_div_assoc, div_le_iff₀ p]) (mul_nonneg (rk_nonneg m) E.unit_pos.le)⟩
    have ker := Near.near_of_excess_le₂ (e := (0, rk m * E.unit * t)) (A := E.R H ⊓ m ⊓ (E.op c).ker) (B := ⊥) le_rfl (by
      have := x.rk_le; rw [span_act, span_lat] at this; rw [excess_bot₂]; linarith [(E.op c).rk_exact (E.R H ⊓ m)])
    have y := (((h.saturated.trans x).approxInclusion_preact (E.op c)).inf (sub (E.R H ⊓ m))).trans (((ker.right (Y' := E.M m H) (by simp)).absorb le_rfl).left (by
      rw [preact_act, sup_comm, ← inf_sup_assoc_of_le _ (lat_le_sub _), Hom.map_inf _ (_ ⊓ m)]))
    refine (((((Near.near_of_excess_le₂ (e := (0, _)) le_rfl h.basis.excess_span_le_of_near).inf ((E.op c).submodulePreimage (E.M m H ⊔ sub Z))).left ?_).trans ((y.add (sub Z)).left ?_))).weaken
    · grw [inf_comm, span_lat, h.whole, E.R_le]
    rw [Hom.map_sup, span_lat, span_sub, Hom.map_sup, ← inf_sup_assoc_of_le _ (act_le_iff.1 (le_sup_of_le_right ((act_sub ..).trans_le (sub_le_sub_iff_le.2 (h.stable den)))))]
    refine sup_le_sup_right (le_inf inf_le_right (act_le_iff.1 (le_inf ?_ (act_le_iff.2 inf_le_left)))) _
    grw [inf_le_right (b := sub _), act_sub, Faces.both (Faces.left_jets den.1) (h.const.keeps den.1 den.2)]
  gen {a i} p o := by
    have eq : spot D Δ k (a + b, i) = spot D Δ k (a, i + 1) + (hodge n (k • b) + Δ) := by rw [spot_add, spot_succ a i]; abel
    have x := (Near.of_out (e := (t, Y.unit * t)) (lat_within_ball ..) h.pos.1 one ((r.gen eq (fine a p i o).1).trans (by
      rw [eq]; linarith [mul_le_mul_of_nonneg_left (fine a p i o).2 Y.unit_pos.le]))).act (Y.gauss.jet _ H)
    simp only [act_finsetSup, fun j => Y.gauss.act_jet (.of_mem (r.num j).1.1 (off (num j).1) (eq_sub_of_add_eq' eq.symm)), act_jet_lat (h.height _) (h.deg_le' (add_le_add p (le_add_right q)) i),
      act_jet_lat (h.height _) (h.deg_le (le_add_right (le_add_right p)) _)] at x
    simpa [unit, mul_assoc] using (h.const.near (a := 1) (t := 0) (e := (4 * t, Y.unit * (4 * t))) ⟨one_mem _, .one⟩ num (by
      have := h.pos.1; have := mul_pos Y.unit_pos this; simpa [Frames.List.onJets] using x.weaken (f := (4 * t, Y.unit * (4 * t)))))

abbrev labels (l : U ⊆ U₁ ∧ U₁ ⊆ U') (s₀ : 0 < σ) {g p q : Bool → Y.Pt → Bop K} {w : ℕ} {Θ μ} (le : w ≤ k) (lt : θ < Θ) (own : ∀ i, (g i ∈ E.ring ∧ Off U' (g i)) ∧ Y.Integral (hodge n (w • 1)) (g i))
    (mem : ∀ i, ∀ a ∈ [p i, q i], (a ∈ E.ring ∧ Off U₁ a) ∧ Y.Integral (hodge n (w • 1)) a)
    (units : ∀ a, a = g true + g false ∨ a = q true + q false ∨ a ∈ Set.range p → σ * (1 - η) ≤ Y.gauss.length 0 σ a) (pos : 0 ≤ η)
    (fine : ∀ c ≤ N + N, letI D := spot D Δ k (c, 0); volume (D + hodge n (w • 1)) - volume D * (1 - η) ≤ s ∧ ∀ i j,
      rk m * E.unit * (volume (D + (hodge n (w • 1) + hodge n (w • 1))) * Y.gauss.length 0 Θ (g i * q j) / (Θ - θ)) ≤ rk m * E.unit * s + μ i j c) : (h.endLatticeData l s₀).Labels θ μ :=
  have up : hodge n (w • 1) ≤ hodge n (k • 1) := std_mono fun _ => by simpa
  have z : 0 ≤ hodge n (w • 1) := Divisor.std_nonneg fun _ => Nat.cast_nonneg _
  have κ := mul_nonneg (rk_nonneg m) E.unit_pos.le
  have one {U a} (h : (a ∈ E.ring ∧ Off U a) ∧ Y.Integral (hodge n (w • 1)) a) : E.op a ∈ E.ops U (hodge n (k • 1)) := ⟨a, ⟨h.1, integral_mono h.2 up (by simp [hodge])⟩, rfl⟩
  have add {U} {a : Bool → _} (h : ∀ i, (a i ∈ E.ring ∧ Off U (a i)) ∧ Y.Integral (hodge n (w • 1)) (a i)) :=
    And.intro (And.intro (add_mem (h true).1.1 (h false).1.1) ((h true).1.2.add (h false).1.2)) ((h true).2.add (h false).2)
  have less {a} (m : a ∈ E.ring ∧ Off U₁ a) := m.imp_right (Off.mono · l.1)
  have mg (i) := (own i).imp_left (And.imp_right (Off.mono · l.2))
  have mp (i) := mem i (p i) (by simp); have mq (i) := mem i (q i) (by simp)
  have mul (i j) := And.intro (And.intro (mul_mem (mg i).1.1 (mq j).1.1) ((mg i).1.2.mul (mq j).1.2)) ((mg i).2.mul (mq j).2)
  have two : hodge n (w • 1) + hodge n (w • 1) ≤ hodge n (k • (1 + 1)) := by rw [smul_add, Divisor.hodge_plus]; gcongr
  have thick {c} (l : c ≤ N + N) := (Divisor.deg_le ((add_le_add le_rfl two).trans (spot_add (D := D) (Δ := Δ) c _ 0).ge)).trans (h.deg_le (add_le_add l le_rfl) 0)
  have thin {c} (l : c ≤ N + N) := (Divisor.deg_le (add_le_add le_rfl (le_add_of_nonneg_right z))).trans (thick l)
  { g i := E.op (g i), p i := E.op (p i), q i := E.op (q i)
    one d := ⟨1, ⟨⟨one_mem _, .one⟩, integral_mono .one (Divisor.std_nonneg fun _ => Nat.cast_nonneg _) (by simp [hodge])⟩, op_one⟩
    mem i := ⟨one (own i), one (mp i), fun j => ⟨_, ⟨(mul i j).1, integral_mono (mul i j).2 two (by simp [hodge])⟩, op_mul (mg i).1.1 (mq j).1.1⟩⟩
    sum := ⟨op_add (own _).1.1 (own _).1.1 ▸ one (add own), op_add (mq _).1.1 (mq _).1.1 ▸ one (add mq)⟩
    onto {c u} l e := by
      have key {a} (x : (a ∈ E.ring ∧ Off U₁ a) ∧ Y.Integral (hodge n (w • 1)) a) (e) := (h.const.near_unit (less x.1) x.2 (height_std _) (h.height (c, 0)) (thin l) z s₀ (units a e)).weaken
        (f := (σ, rk m * E.unit * s)) ⟨le_rfl, mul_le_mul_of_nonneg_left (fine c l).1 κ⟩
      obtain rfl | rfl | ⟨i, rfl⟩ := e
      exacts [op_add (own _).1.1 (own _).1.1 ▸ key (add mg) (.inl rfl), op_add (mq _).1.1 (mq _).1.1 ▸ key (add mq) (.inr (.inl rfl)), key (mp i) (.inr (.inr ⟨i, rfl⟩))]
    narrow {c} i l := (h.const.near_narrow (less (mp i).1) (mp i).2 (height_std _) (thin l) z).weaken
      ⟨s₀.le, mul_le_mul_of_nonneg_left (by linarith [(fine c l).1, mul_nonneg (spot D Δ k (c, 0)).volume_nonneg pos]) κ⟩
    low {c} i j l := op_mul (mg i).1.1 (mq j).1.1 ▸ (h.const.near_low (less (mul i j).1) (mul i j).2 (by simp [hodge]) (h.height _) (thick l) (add_nonneg z z) lt
      ((add_le_add le_rfl two).trans (spot_add c (1 + 1) 0).ge)).weaken (f := (σ, rk m * E.unit * s) + (0, μ i j c))
      ⟨add_nonneg s₀.le le_rfl, (fine c l).2 i j⟩ }

end Base
end End
end SteinbergForms.Crossing.Diagonal
