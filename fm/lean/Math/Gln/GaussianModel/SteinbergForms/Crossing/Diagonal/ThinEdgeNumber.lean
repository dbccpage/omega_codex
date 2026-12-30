import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.EdgeLattice
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.LabelForms
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.NearlyFreeLatticeNumber

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass Topology Filling RankTwoForms.ValuedField
open RankTwoForms hiding window
open Filter hiding curry
open Function (curry)
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std volume hodge)
open Sections (Mapping Acting)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {μ : Mapping G Y} {U U₀ T : Set Site}
  {H D D' Δ F : Filling.Divisor n} {η ζ t s σ κ β θ Θ : ℝ} {k w : ℕ} {N : Deg} {g : G} {S : Bool → Set Site} {q : Bool → ℕ} [∀ c, NeZero (q c)] {Z : Bool → Y.Pt → Bool}
  {A : ∀ c, Acting (S c) (q c) Y (Z c)} {a : Y.Pt → Bop K}
set_option linter.unusedSectionVars false

theorem excess_agree_mul_le {z w Z A B : K.Sub Unit} {p p' q q' v : SideOperator K} (a : v.image w ≤ A) (b : w ≤ B) (l : z ≤ Z) (h : ∀ x ∈ w, ∀ y ∈ w, (q * v) x - q' y ∈ Z → (q * v) x - q' y ∈ z) :
    exc (agree z w w (p * v) p') (agree z w w (q * v) q') ≤ exc (agree Z A B p p') (agree Z A B q q') := by
  refine le_trans (excess_mono₃ (Lin.Sub.rel_le_iff.2 fun x y r => ?_) (Lin.Sub.rel_le_iff.2 fun x y r => ?_)) ((excess_inf_right_le _ _ (w.prod w)).trans ((v.prod (1 : SideOperator K)).excess_preimage_le₄ ..))
  · obtain ⟨⟨m, k⟩, e⟩ := rel_agree.1 r
    refine Lin.Sub.mem_inf.2 ⟨Lin.Map.mem_preimage.2 (Lin.Sub.mem_iff_rel.2 (rel_agree.2 ?_)), r.1⟩
    simpa using ⟨⟨a (Lin.Map.mem_image.2 ⟨x, m, rfl⟩), b k⟩, l e⟩
  have m := Lin.Sub.rel_prod.1 r.2
  exact rel_agree.2 ⟨m, h x m.1 y m.2 (by simpa using (rel_agree.1 (Lin.Sub.mem_iff_rel.1 (Lin.Map.mem_preimage.1 r.1))).2)⟩

theorem End.exists_quot (E : End Y H) (m : a ∈ E.ring ∧ Off U a) (i : a ∈ Y.forms D) (z : Y.gauss.height D = 0) (h : ∀ᶠ y in Y.gauss.mean.ae, (a y).lattice ≤ ball θ) :
    ∃ u ∈ E.ops U D, ∀ M, (E.op a).act M = twist θ (u.act M) := by
  have c {U} : (fun _ => (Bop.power K (-θ)).1) ∈ Y.ringOff U := ⟨⟨_, Y.const_mem _⟩, fun _ => Bop.on_power ..⟩
  refine ⟨_, ⟨_, ⟨⟨mul_mem c m.1, Off.mul c.2 m.2⟩, Y.integral_iff.1 ((Y.gauss.vanishes_iff_ae (Y.mul_mem' (Y.const_mem _) i)).2 (h.mono fun y h => ?_)).integral⟩, rfl⟩, fun M => ?_⟩
  · grw [Pi.mul_apply, FilledFibreForms.lattice_power_mul, h]; simp [z]
  rw [End.op_mul c m.1, act_mul, E.op_const (Bop.on_power ..)]; simp

namespace Marks
variable {u} (m : Marks μ Z u U₀ w Θ η) (B : ScaledJetEmbedding A) (room : B.sites ⊆ U₀) (c : Bool)

omit m in
theorem _root_.SteinbergForms.Crossing.Diagonal.ScaledJetEmbedding.room_le : (B.E c).home ∪ (B.E c).spare ∪ (S c)ᶜ ⊆ B.sites := Set.subset_iUnion_of_subset c le_rfl

include room

theorem ring (i) : m.g c i ∈ (B.E c).ring ∧ Off ((S c)ᶜ ∪ m.O c)ᶜ (m.g c i) :=
  ⟨⟨⟨_, (m.own c i).1.1⟩, fun y => On.compl ((m.own c i).2 y) ((m.apart.2 c).2.mono_left ((le_sup_left.trans (B.room_le c)).trans room))⟩,
    fun y => On.compl (On.inr ((m.own c i).2 y)) disjoint_compl_left⟩

theorem exists_labels {P C b X ν} (h : (B.E c).Base P U D Δ B.k N C b X t s) (e : rk b * (B.E c).unit = κ) (l : U ⊆ T ∧ T ⊆ ((S c)ᶜ ∪ m.O c)ᶜ) (p : 0 < σ) (le : w ≤ B.k) (lt : θ < Θ)
    (small : σ ≤ Θ ∧ η ≤ σ * σ) (off : ∀ i, ∀ a ∈ [m.p c i, m.q c i], Off T a)
    (fine : ∀ a ≤ N + N, letI D := spot D Δ B.k (a, 0); volume (D + hodge n (w • 1)) - volume D * (1 - σ) ≤ s ∧ ∀ i j,
      κ * (volume (D + (hodge n (w • 1) + hodge n (w • 1))) * Y.gauss.length 0 Θ (m.g c i * m.q c j) / (Θ - θ)) ≤ κ * s + ν i j a) :
    ∃ L : (h.scaledWing e l p).Labels θ ν, L.g = ((B.E c).op <| m.g c ·) ∧ L.p = ((B.E c).op <| m.p c ·) ∧ L.q = ((B.E c).op <| m.q c ·) := by
  subst e
  exact ⟨h.labels l p le lt (fun i => ⟨m.ring B room c i, (m.own c i).1⟩) (fun i a x => have k := m.mem c i a x
    ⟨⟨⟨⟨_, k.1.1⟩, k.2.mono ((le_sup_left.trans (B.room_le c)).trans room)⟩, off i a x⟩, k.1⟩)
    (fun a x => by linarith [m.units c a x, length_step small.1 p.le a]) p.le fine, rfl, rfl, rfl⟩

set_option maxHeartbeats 500000 in
theorem serves {P C b X} (h : (B.E c).Base P U D Δ B.k N C b X t s) (e : rk b * (B.E c).unit = κ) (l : U ⊆ T ∧ T ⊆ ((S c)ᶜ ∪ m.O c)ᶜ) (p : 0 < σ) (le : w ≤ B.k)
    (small : 0 ≤ θ ∧ θ ≤ Θ ∧ θ ≤ (A c).gauge.δ) (z : 0 ≤ deg D) (faces : (B.E true).Faces (B.E false)) (off : ∀ c, Disjoint ((B.E true).room (B.E false)) ((S c)ᶜ ∪ m.O c)) :
    B.Serves c (h.scaledWing e l p) ((B.E c).op <| m.g c ·) θ := by
  have sub : ((S c)ᶜ ∪ m.O c)ᶜ ⊆ S c := Set.compl_subset_comm.1 le_sup_left
  refine ⟨fun x => ?_, fun i d s => ?_, fun {i d s} x => ?_, fun a i x => ?_⟩
  · obtain ⟨f, r, o, i, e⟩ := (B.E c).exists_form (A c).gauge (B.sub c) (((A c).scheme.sec_scale B.k _).le x)
    exact ⟨f, ⟨⟨r, o.mono sub⟩, i⟩, e.symm⟩
  · obtain ⟨f, r, o, -, e⟩ := (B.E d).exists_op (A d).gauge (B.sub d) s
    have mem (c) {T a} (h : a ∈ Y.ringOff T) : (B.E c).op a ∈ (B.E true).op '' Y.ringOff T ∪ (B.E false).op '' Y.ringOff T := by cases c; exacts [.inr ⟨a, h, rfl⟩, .inl ⟨a, h, rfl⟩]
    exact e.symm.subst (motive := Commute _) (faces.commute ((off c).mono_right le_sup_right) ((off d).mono_right le_sup_left)
      ((m.apart.2 c).2.mono_left ((le_sup_right.trans (B.room_le d)).trans room)).symm _ (mem c ⟨⟨_, (m.own c i).1.1⟩, fun y => On.compl ((m.own c i).2 y) disjoint_compl_left⟩) _
      (mem d ⟨r.1, o.mono (compl_compl _).le⟩))
  · replace x : s ∈ (A c).cut.parts.ideal i (B.k • d) := by simpa only [Lifting.Scheme.Cut.parts, map_nsmul] using! x
    obtain ⟨f, int, o, e⟩ := (A c).gauge.mem (((A c).cut.parts.isIdeal i).le _ x)
    have r : f ∈ (B.E c).ring := ⟨⟨_, int.1⟩, o.mono (B.sub c)⟩
    have low := (A c).gauge.low x
    rw [← e, Fibre.low_coe] at low
    rw [show B.action c s = _ from (B.E c).action_eq (A c).gauge (B.sub c) r e, ← End.op_mul r (m.ring B room c i).1]
    refine (B.E c).exists_quot ⟨mul_mem r (m.ring B room c i).1, (o.mono sub).mul (m.ring B room c i).2⟩ (Y.forms_mono (by
      rw [smul_add, Divisor.hodge_plus]; exact add_le_add le_rfl (std_mono fun _ => by simpa)) (int.mul (m.own c i).1 rfl).1) (height_std _) ?_
    filter_upwards [low, m.deep c i, (Y.integral_iff.2 (m.own c i).1).vanishes.ae] with y low deep int
    have k {s} (h : (m.g c i y).lattice ≤ ball s) : ((f * m.g c i) y).lattice ≤ twist s (f y).lattice := by
      grw [Pi.mul_apply, lattice_mul, h, Bop.lattice, ← act_twist, twist_ball, add_zero]
    replace low := FilledFibreForms.norm_le_iff_ball.1 (low.trans_eq (congrArg _ (zero_sub _).symm))
    split at low
    · grw [k int, low]; simpa [hodge] using twist_le_twist small.2.2 (le_refl (ball 0 : K.Mod Unit))
    grw [k (deep ‹_›), low]; simpa using twist_le_twist small.2.1 (le_refl (ball 0 : K.Mod Unit))
  have e (j) : spot D Δ B.k (a + Pi.single i j, 0) = D + hodge n (B.k • a + B.k • Pi.single i j) := by rw [spot_zero, smul_add]
  have := (B.E c).koszul_le (A c).gauge (B.sub c) h.const ((l.1.trans l.2).trans sub) small.1 z h.flat.1 B.k (B.k • a) i fun j y =>
    e j ▸ h.deg_le (le_add_right (x.trans' (by simpa))) 0
  refine this.trans_eq' (congrArg₂ (koszul θ) (funext fun j => ?_) (funext fun I => ?_))
  exacts [congrArg (B.action c) (Lifting.Scheme.x_scale B.k _ i j).symm, congrArg ((B.E c).M b) (e _).symm]

end Marks

structure Small (v ε Θ θ φ σ η : ℝ) (N : ℕ) : Prop where
  pos : 0 < v ∧ 0 < θ ∧ 0 < σ ∧ 0 < η ∧ 0 < ε
  le : ε ≤ 1 ∧ θ ≤ 1 ∧ 2 * θ ≤ Θ ∧ 8 * θ ≤ Θ * ε ∧ 4000 * φ ≤ θ * ε ∧ σ ≤ φ ∧ η ≤ σ * σ
  big : 2806 * (N * N) * σ ≤ φ * φ

theorem Small.low {v ε φ V X l p} {N} (h : Small v ε Θ θ φ σ η N) (a : V ∈ Set.Icc 0 v) (x : X ∈ Set.Icc 0 (V + σ * v)) :
    (l ≤ η → X * l / (Θ - θ) ≤ 48 * (σ * v)) ∧ (p ∈ Set.Icc 0 1 → l ≤ Θ * p + η → X * l / (Θ - θ) ≤ 48 * (σ * v) + (p * V + v * ε)) := by
  obtain ⟨⟨v₀, θ₀, σ₀, -, ε₀⟩, ⟨ε₁, θ₁, a₁, a₂, a₃, a₄, a₅⟩, -⟩ := h
  have lt : 0 < Θ - θ := by linarith
  have s : σ ≤ θ := by nlinarith only [a₃, a₄, ε₁, θ₀]
  have k {c} (p : 0 ≤ c) (h : l ≤ c * (Θ - θ)) : X * l / (Θ - θ) ≤ (V + σ * v) * c :=
    (mul_div_assoc ..).trans_le ((mul_le_mul_of_nonneg_left ((div_le_iff₀ lt).2 h) x.1).trans (mul_le_mul_of_nonneg_right x.2 p))
  have z := mul_pos σ₀ v₀
  exact ⟨fun h => (k σ₀.le (by nlinarith only [h, a₅, s, a₁, σ₀])).trans (by nlinarith only [a.2, s, θ₁, z, σ₀]),
    fun ⟨b, c⟩ h => (k (c := p + ε / 2) (by positivity) (by
      linarith only [h, a₅, s, a₂, θ₀, mul_le_of_le_one_left σ₀.le (s.trans θ₁), mul_le_of_le_one_left θ₀.le c, mul_le_of_le_one_left θ₀.le ε₁])).trans
      (by linarith only [mul_le_mul_of_nonneg_left a.2 ε₀.le, mul_pos v₀ ε₀, z, mul_le_of_le_one_left z.le c, mul_le_of_le_one_left z.le ε₁])⟩

set_option maxHeartbeats 1000000 in
variable (A) in
theorem eventually_edge (pure : Pure μ) (all : μ.V.frames ⊆ μ.var.frames) : ∀ᶠ V in atTop, ∃ c > (0 : ℝ), ∀ (B : ScaledJetEmbedding A) {g u D D' F M U w v v' ε Θ θ φ σ η ζ}, letI N : Deg := fun _ => V + n + 2
    (B.E true).Faces (B.E false) → (∀ c, (B.E true).room (B.E false) ⊆ S c) → Turns μ (Z false) g u → (∀ i, (B.k • (N + N)) i ≤ M) →
    EdgeLatticeBounds μ (B.H true) (B.H false) D D' F B.k N (Fintype.card (Fin 2 → Fin n → Fin (M + 1))) (σ * v) ζ v' → Marks μ Z (μ.T.move u) U w Θ η → B.sites ⊆ U → w ≤ B.k →
    Small v ε Θ θ φ σ η (Finset.Iic N).card → (∀ c, θ ≤ (A c).gauge.δ) → volume (B.H true) ≤ v →
    (∀ c ≤ N + N, volume (D + D' + hodge n (B.k • c) + (hodge n (w • 1) + hodge n (w • 1))) ≤ volume (hodge n (B.k • c)) + σ * v) → ∀ᶠ α in G.thin,
    letI κ := (B.E false).mass μ α * (B.E true).unit; letI P d := (B.E true).pair μ (B.div true D d) α g (B.E false) (B.div false D' d)
    B.Holds V (P · |>.1) (P · |>.2) (Y.gauss.mean.prob {y | Z true y ∧ Z false (μ.T.move u y)} *
      Lifting.beta n (q true) fun a => Lifting.beta n (q false) fun b => κ * volume (hodge n (B.k • (a + b)))) (c * (κ * (v * ε))) ∧
    ∀ d ∈ Lifting.Nets.window _ (V + n), κ * (volume (hodge n (B.k • (curry d true + curry d false))) - v * ε) ≤ exc (P d).1 (P d).2 := by
  filter_upwards [eventually_count A] with V ⟨c, pos, count⟩
  refine ⟨c, pos, fun B g u D D' F M U w v v' ε Θ θ φ σ η ζ faces inside turn rows plan m room le small depth top vol => ?_⟩
  obtain ⟨⟨v₀, θ₀, σ₀, η₀, ε₀⟩, ⟨ε₁, θ₁, a₁, a₂, a₃, a₄, a₅⟩, big⟩ := id small
  have b₁ := mul_le_of_le_one_right θ₀.le ε₁; have b₂ := mul_le_of_le_one_left ε₀.le θ₁
  have σ₁ : σ ≤ 1 := by linarith only [a₃, a₄, b₁, θ₁]
  have finite (c i) : Finite {a // a ∈ [m.p c i, m.q c i]} := (List.finite_toSet _).to_subtype
  obtain ⟨T, countable, on⟩ := Y.exists_sites (a := fun p : Σ c i, {a // a ∈ [m.p c i, m.q c i]} => p.2.2.1) fun p => ⟨_, (m.mem _ _ _ p.2.2.2).1.1⟩
  have home (c) := (le_sup_left.trans (B.room_le c)).trans room
  have off (c) := (disjoint_compl_right.mono_left (inside c)).union_right ((m.apart.2 c).2.mono_left (Set.union_subset (home true) (home false)))
  let O (c) := (S c)ᶜ ∪ m.O c
  have o (c) : O c ⊆ (⋃ c, O c) ∪ T \ U := le_sup_of_le_left (Set.subset_iUnion O c)
  have apart : Disjoint (O true) (O false) := have k (c d) := (m.apart.2 c).2.mono_left ((le_sup_right.trans (B.room_le d)).trans room)
    ((B.apart.mono le_sup_right le_sup_right).union_right (k _ _)).union_left ((k _ _).symm.union_right m.apart.1)
  obtain ⟨Δ, Δ', t, U₁, U₂, l₁, l₂, good⟩ := faces.thin_good (φ := φ) (r := φ * v) all turn pure rows plan
    ((Set.countable_iUnion fun c => (A c).countable.union (m.apart.2 c).1).union (countable.mono Set.sdiff_subset))
    ((Set.disjoint_iUnion_right.2 off).union_right (Set.disjoint_sdiff_right.mono_left (Set.union_subset (home true) (home false)))) (o true) (o false) apart σ₀
    ⟨σ₀.trans_le a₄, by linarith only [a₃, b₁, θ₁]⟩ (by
      grw [top, show σ * (v + 12 * (σ * v)) ≤ σ * (v + 12 * (1 * v)) by gcongr, ← mul_assoc φ, ← big]; linarith only)
  have nn (a) : 0 ≤ hodge n a := Divisor.std_nonneg fun _ => Nat.cast_nonneg _
  have amp : D.Ample ∧ D'.Ample := forall_and.1 fun i => (plan.wide i).imp (Nat.cast_pos.2 (NeZero.pos n)).trans_le (Nat.cast_pos.2 (NeZero.pos n)).trans_le
  have form {a i} (b) (x : a ∈ [m.p false i, m.q false i]) : a ∈ Y.forms (spot D' Δ' B.k (b + 1, 0) - spot D' Δ' B.k (b, 0)) ∧ Off B.sites a :=
    ⟨Y.forms_mono (by rw [spot_add, add_sub_cancel_left]; exact std_mono fun _ => by simpa) (m.mem _ _ _ x).1.1, (m.mem _ _ _ x).2.mono room⟩
  filter_upwards [good, Cell.thin_ne_zero, (Set.finite_Iic (fun _ => V + n + 2 : Deg)).eventually_all.2 fun b l => eventually_all.2 fun i =>
    faces.thin_agree all turn (m.ratio i).1 η₀ B.countable (le_sup_left.trans (B.room_le _)) (le_sup_left.trans (B.room_le _)) (form (i := i) b (by simp)) (form (i := i) b (by simp))
      (fun x => (amp.2 x).trans_le (Divisor.deg_le (by simpa using nn _) x)) (Divisor.deg_le ((le_add_of_nonneg_right (nn _)).trans (spot_add b 1 0).ge))
      (le_trans (by
        simp only [spot_zero, map_add]
        exact add_le_add (le_add_of_nonneg_left amp.1.nonneg) (Divisor.deg_le (std_mono fun x => Nat.cast_le.2 (Nat.mul_le_mul_left _ (by have := l x; simp at this ⊢; omega)))))
        (plan.thick.trans (plan.more.trans' (Divisor.deg_le (le_add_of_nonneg_right plan.pos.2.2)))))] with α ⟨C, x, X, C', x', X', e, e', b, b', L, h, k⟩ zero slide
  have κ₀ := mul_pos (show 0 < (B.E false).mass μ α from mul_pos (B.E false).rk_Q_pos (mul_pos μ.framed.degree_pos (Cell.area_pos.2 zero))) (B.E true).unit_pos
  have price : 6 * η * (rk ((B.E true).R (B.H true)) * (B.E false).mass μ α) ≤ (B.E false).mass μ α * (B.E true).unit * (48 * (σ * v)) := by
    have : η * volume (B.H true) ≤ σ * v := mul_le_mul (a₅.trans (mul_le_of_le_one_right σ₀.le σ₁)) top (Divisor.volume_nonneg _) σ₀.le
    rw [End.rk_R _ le_rfl]; linarith only [mul_le_mul_of_nonneg_left this κ₀.le, mul_pos κ₀ (mul_pos σ₀ v₀)]
  revert e e'; generalize (B.E false).mass μ α * (B.E true).unit = κ at κ₀ price; intro e e' h k
  have scale {a b} (h : a ≤ b) := mul_le_mul_of_nonneg_left h κ₀.le
  let N : Deg := (fun _ => V + n + 2 : Deg) + fun _ => V + n + 2
  have sizes {E Δ c X} (h : E = D ∨ E = D') (l : c ≤ N) (x : X ∈ Set.Icc 0 (hodge n (w • 1) + hodge n (w • 1))) :
      volume (spot E Δ B.k (c, 0) + X) ∈ Set.Icc (volume (hodge n (B.k • c))) (volume (hodge n (B.k • c)) + σ * v) := by
    have : deg E ∈ Set.Icc 0 (deg (D + D')) := by obtain rfl | rfl := h <;> simp [amp.1.nonneg, amp.2.nonneg]
    exact ⟨Divisor.volume_le ((Divisor.deg_le (le_add_of_nonneg_right x.1)).trans' (by simpa using this.1)), (vol c l).trans' (Divisor.volume_le
      ((Divisor.deg_le (add_le_add le_rfl x.2)).trans (by simpa only [spot_zero, map_add, add_le_add_iff_right] using this.2)))⟩
  have base {E Δ : Filling.Divisor n} {c : Deg} (h : E = D ∨ E = D') (l : c ≤ N) : volume (spot E Δ B.k (c, 0)) ∈ Set.Icc (volume (hodge n (B.k • c))) (volume (hodge n (B.k • c)) + σ * v) := by
    simpa only [add_zero] using sizes (Δ := Δ) h l ⟨le_rfl, add_nonneg (nn _) (nn _)⟩
  have most {c} (l : c ≤ N) : volume (hodge n (B.k • c)) ∈ Set.Icc 0 v := ⟨Divisor.volume_nonneg _, ((base (.inl rfl) l).1.trans (Divisor.volume_le (b.deg_le (le_add_right l) 0))).trans top⟩
  have narrow {E Δ c} (h : E = D ∨ E = D') (l : c ≤ N) : volume (spot E Δ B.k (c, 0) + hodge n (w • 1)) - volume (spot E Δ B.k (c, 0)) * (1 - σ) ≤ 48 * (σ * v) := by
    nlinarith only [(sizes (Δ := Δ) (c := c) h l ⟨nn _, le_add_of_nonneg_right (nn _)⟩).2, (base (Δ := Δ) h l).1, (most l).2, σ₀, σ₁, mul_pos σ₀ v₀]
  have low {E Δ c y p} (h : E = D ∨ E = D') (l : c ≤ N) := small.low (l := y) (p := p) (most l) ⟨Divisor.volume_nonneg _, (sizes (E := E) (Δ := Δ) (c := c) h l ⟨add_nonneg (nn _) (nn _), le_rfl⟩).2⟩
  have away (c i a) (x : a ∈ [m.p c i, m.q c i]) : Off ((⋃ c, O c) ∪ T \ U)ᶜ a := fun y => On.compl (On.inr (On.inter (on ⟨c, i, a, x⟩ y) ((m.mem c i a x).2 y))) disjoint_compl_left
  have lt : θ < Θ := by linarith only [a₁, θ₀]
  have tiny : σ ≤ Θ ∧ η ≤ σ * σ := ⟨by linarith only [lt, a₃, a₄, b₁, σ₀], a₅⟩
  obtain ⟨W, g₁, p₁, q₁⟩ := m.exists_labels (ν := fun i j c => Y.gauss.mean.prob {y | Z true y = i ∧ Z false (μ.T.move u y) = j} * (κ * volume (hodge n (B.k • c))) + κ * (v * ε))
    B room true b e ⟨l₁, Set.compl_subset_compl.2 (o _)⟩ σ₀ le lt tiny (away _) fun a l => ⟨narrow (.inl rfl) l, fun i j =>
      (scale ((low (.inl rfl) l).2 (Y.gauss.mean.mem_Icc fun _ => by unfold Set.indicator; split <;> simp) (m.left i j))).trans_eq (by rw [Weight.prob]; ring)⟩
  obtain ⟨W', g₂, p₂, q₂⟩ := m.exists_labels (ν := fun i j c => if j = !i then 0 else
      κ * (volume (spot D' Δ' B.k (c, 0) + (hodge n (w • 1) + hodge n (w • 1))) * Y.gauss.length 0 Θ (m.g false i * m.q false j) / (Θ - θ)))
    B room false b' e' ⟨l₂, Set.compl_subset_compl.2 (o _)⟩ σ₀ le lt tiny (away _) fun a l => ⟨narrow (.inr rfl) l, fun i j => by
      split; swap; exact le_add_of_nonneg_left (by positivity)
      subst j; exact (scale ((low (p := 0) (.inr rfl) l).1 (m.right i))).trans (add_zero _).ge⟩
  have rank {c} (l : c ≤ N) : freeRk ((B.E true).M x (spot D Δ B.k (c, 0))) = κ * volume (spot D Δ B.k (c, 0)) :=
    (freeRk_lat ..).trans (e ▸ b.const.rk_eq (b.deg_le (le_add_right l) 0))
  have rank' {c} (l : c ≤ N) : freeRk ((B.E false).M x' (spot D' Δ' B.k (c, 0))) = κ * volume (spot D' Δ' B.k (c, 0)) :=
    (freeRk_lat ..).trans (e' ▸ b'.const.rk_eq (b'.deg_le (le_add_right l) 0))
  have more {a b} (h : a ≤ b) := scale (mul_le_mul_of_nonneg_right h v₀.le)
  have all := And.intro (more a₃) (And.intro (more a₄) (And.intro (more b₂) (And.intro (more ε₁) (more σ₀.le))))
  refine ⟨(count B (r := 2 * (κ * v)) (v := fun c => κ * volume (hodge n (B.k • c))) W W' h k (g₁ ▸ m.serves B room true b e _ σ₀ le ⟨θ₀.le, lt.le, depth _⟩ amp.1.nonneg faces off)
    (g₂ ▸ m.serves B room false b' e' _ σ₀ le ⟨θ₀.le, lt.le, depth _⟩ amp.2.nonneg faces off) (fun i j => ?_) (fun _ _ => ite_eq_left rfl) ?_ (fun a _ d l i => ?_) (fun c l => ?_) ⟨θ₀, θ₁⟩ ?_ ?_ ?_).mono
    (by rw [sub_self, abs_zero, add_zero]) fun d _ => ?_, fun d l => ?_⟩
  · rw [g₁, g₂]; exact faces.commute (off true) (off false) apart _ (.inl ⟨_, ⟨(m.ring B room _ i).1.1, (m.ring B room _ i).2⟩, rfl⟩) _ (.inr ⟨_, ⟨(m.ring B room _ j).1.1, (m.ring B room _ j).2⟩, rfl⟩)
  · simp only [Weight.prob, Fintype.sum_bool]; rw [← Weight.map_add, ← Weight.map_add, ← Weight.map_add]
    refine (congrArg Y.gauss.mean (a₂ := fun _ => 1) (funext fun y => ?_)).trans (by simp)
    cases a : Z true y <;> cases b : Z false (μ.T.move u y) <;> simp [a, b]
  · obtain ⟨-, s, mem, x, y⟩ := m.ratio i
    have ring {a} (x : a ∈ [m.p false i, m.q false i]) : a ∘ μ.T.move u ∈ (B.E true).ring := move_mem ⟨⟨_, (m.mem _ _ _ x).1.1⟩, (m.mem _ _ _ x).2.mono (home _)⟩ u
    have r : s ∈ (B.E true).ring := ⟨mem.1, Off.mono mem.2 (home _)⟩
    have q (c) := m.mem c i (m.q c i) (by simp)
    have up (c) := Y.forms_mono (show _ ≤ hodge n (B.k • 1) from std_mono fun _ => by simpa) (q c).1.1
    refine .near_of_excess_le₂ σ₀.le (le_trans ?_ ((slide d l i).trans price))
    simp only [p₁, p₂, q₁, q₂]; rw [x, y, End.op_mul (ring (by simp)) r, End.op_mul (ring (by simp)) r]
    refine excess_agree_mul_le (End.Faces.both ((Lin.Map.image_mono _ (End.R_le ..)).trans (End.Faces.left_jets r))
      ((End.Const.keeps ⟨End.on_R .., faces.2⟩ r (Off.mono mem.2 ((End.sites_le _).trans (home _)))).trans (End.R_mono _ ((le_add_of_nonneg_right (nn _)).trans (spot_add d 1 0).ge))))
      (inf_le_inf_right _ (End.R_le ..)) (inf_le_inf_right _ (inf_le_of_left_le (End.R_le ..))) fun _ x₁ _ x₂ z => ⟨?_, z.2⟩
    rw [← End.op_mul (ring (by simp)) r, ← y]
    exact sub_mem (S := K.Sub Unit) ((faces.moves_left (μ := μ) (α := α) (g := g) (X' := spot D' Δ' B.k) ⟨⟨_, (q _).1.1⟩, (q _).2.mono (home _)⟩ ((q _).2.mono ((End.sites_le _).trans (home _))) (up true)
        (spot_add a 1 0)).w (r := (d + 1, 0)) ⟨x₁.1, End.R_mono _ ((le_add_of_nonneg_right (nn _)).trans (spot_add d 1 0).ge) x₁.2⟩)
      ((faces.moves_right (μ := μ) (α := α) (g := g) (X := spot D Δ B.k) ⟨⟨_, (q _).1.1⟩, (q _).2.mono (home _)⟩ ((q _).2.mono ((End.sites_le _).trans (home _))) (up false) (nn _)
        (spot_add d 1 0)).w (r := (a + 1, 0)) ⟨End.R_mono _ ((le_add_of_nonneg_right (nn _)).trans (spot_add a 1 0).ge) x₂.1, x₂.2⟩)
  · obtain ⟨x, y⟩ := base (Δ := Δ) (.inl rfl) l; have z := (base (Δ := Δ') (.inr rfl) l).2
    simp only [rank l, rank' l, abs_le, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    and_intros <;> linarith only [scale x, scale y, scale z, scale (most l).2, all]
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_le_mk, smul_eq_mul]; constructor <;> linarith only [a₄, σ₀, all]
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; linarith only [all]
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; linarith only [all]
  · simp only [spot_zero, faces.null_eq, and_self]
  have le (c) : curry d c ≤ fun _ => V + n + 2 := fun i => le_add_right (Lifting.Nets.mem_window.1 l (c, i))
  have x := (abs_le.1 (h.rank (le true) (le false))).1
  obtain ⟨_, _, icc⟩ := h.bounds
  rw [rank (add_le_add (le true) (le false)), freeRk, Board.core_eq (icc _ _)] at x
  grw [(icc _ _).2.within.span_le, Board.span_plain, ← excess_of_ge₂ inf_le_left] at x
  have y := scale (base (Δ := Δ) (.inl rfl) (add_le_add (le true) (le false))).1
  simp only [spot_zero, faces.null_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at x y ⊢; linarith only [x, y, all]

end SteinbergForms.Crossing.Diagonal
