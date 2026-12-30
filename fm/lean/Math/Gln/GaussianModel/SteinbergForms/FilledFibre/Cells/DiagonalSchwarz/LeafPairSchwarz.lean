import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.SchwarzStep
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.WeightBounds

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {T T' : Set Site} {Φ : Pair L L' T T'} {S : Shape}
  {B B₁ Y Y' U U' : Set (Pt (m + 1))} {F : Set Γ} {A : Leaf.Annulus} {y : Pt (m + 1) → Roots ℂ_[ℓ]} {Ψ : Pt (m + 1) → ℝ≥0} {r r₁ μ s s' δ d₀ τ a t : ℝ}
  {Z Z₁ Z' : Set G} {γ : Γ} {z z' : Pt (m + 1)}

variable (Φ S B B₁ F A y Ψ r μ s δ d₀) in
structure Scene where
  (w w' : Φ.κ → Pt (m + 1) → ℝ≥0)
  (C θ : ℝ)
  A' : Leaf.Annulus
  centre : IsCentre S A A' y
  left : Weighted T (above A B) C θ Φ.fst w
  right : Weighted T' (above A' B) C θ Φ.snd w'
  coef (k) : Deep 0 (Φ.coef k)
  nonneg : 0 ≤ θ + C
  bounded : Leaf.Bounded B
  fixed : Fixed B
  pos : ∀ z ∈ above A B, 0 < Ψ z
  deep : ∀ z ∈ above A B, s + 2 - lg (Ψ z) ≤ θ - C
  radius : r ∈ Ioc 0 S.wide
  finite : F.Finite
  one : 1 ∈ F
  tubes : Tubes S B (L.toSL '' F) s δ d₀
  room : Within d₀ (L.toSL '' F • B₁) B
  near : ∀ γ ∈ F, ∀ z ∈ B, ∀ t, ∀ w ∈ shell S.level z t, apart (L.toSL γ • z) (L.toSL γ • w) ≤ d₀
  le (k) (γ : SL(m + 1, ℚ_[ℓ])) : ∀ z ∈ above A B, ∀ z' ∈ above A' B, apart (γ • z) z' ≤ d₀ → ‖z'.base - y z‖ ≤ r →
    w k z * w' k z' ≤ Ψ z ∧ (z.base ∉ A.set μ → w k z * w' k z' ≤ pw s * Ψ z)

theorem IsCentre.smul {A'} (h : IsCentre S A A' y) (γ : SL(m + 1, ℚ_[ℓ])) (z) : y (γ • z) = y z := by obtain rfl | ⟨c, rfl⟩ := h.cases <;> simp

theorem apart_le_of {w : Pt (m + 1)} (h : apart z z' ≤ r) (k : apart z' w ≤ r) : apart z w ≤ r := by simpa [apart] using Local.add_le k h
theorem apart_rev (h : apart z z' ≤ r) : apart z' z ≤ r := (norm_sub_rev ..).trans_le h

namespace Scene
variable (h : Scene Φ S B B₁ F A y Ψ r μ s δ d₀)

def Holds (_ : Scene Φ S B B₁ F A y Ψ r μ s δ d₀) (γ : Γ) (Z Z' : Set G) (Y : Set (Pt (m + 1))) (τ a : ℝ) : Prop :=
  ∀ᶠ p in Φ.shadow Z Z', Under S y r Ψ Y τ a p.1 fun z w => p.2 z (L.toSL γ • w)

include h

theorem mem (g : γ ∈ F) (i : z ∈ B₁) (l : apart (L.toSL γ • z) z' ≤ d₀) : z' ∈ B := h.room.mem (smul_mem_smul ⟨γ, g, rfl⟩ i) l
theorem refl : apart z z ≤ S.wide := by simpa using h.tubes.wide.1.le
theorem smul_mem (g : γ ∈ F) (i : z ∈ B₁) : L.toSL γ • z ∈ B := h.mem g i (h.refl.trans h.tubes.wide.2)
theorem subset : B₁ ⊆ B := fun _ i => by simpa using h.smul_mem h.one i

theorem exists_affinoid (g : γ ∈ F) (i : z ∈ B₁) (l : apart (L.toSL γ • z) z' ≤ S.wide) (A) :
    ∃ V ⊆ above A B, Affinoid V ∧ ∀ w, apart z' w ≤ d₀ → w.base ∈ A.set 0 → w ∈ V :=
  let ⟨_, s, a, k⟩ := h.room _ (smul_mem_smul ⟨γ, g, rfl⟩ i)
  ⟨_, above_mono s, affinoid_above a A, fun w x b => ⟨k w (apart_le_of (l.trans h.tubes.wide.2) x), b⟩⟩

theorem fixed_above (A) : Fixed (above A B) := by
  obtain ⟨V, a, l⟩ := h.bounded.exists_affinoid
  convert h.fixed.inter (affinoid_above a A).fixes using 1
  exact Set.ext fun _ => ⟨fun m => ⟨m.1, l m.1, m.2⟩, fun m => ⟨m.1, m.2.2⟩⟩

theorem start (g : γ ∈ F) (p : 0 < t) (q : 0 ≤ s) :
    h.Holds γ Z Z' (above A B₁) 0 (-t) ∧ h.Holds γ Z Z' {z ∈ above A B₁ | z.base ∉ A.set μ} 0 (s - t) := eventually_and.1 <| by
  filter_upwards [Pair.eventually_weights (Z := Z) (Z' := Z') h.left h.right h.coef h.nonneg (h.bounded.subset (sep_subset ..)) (h.bounded.subset (sep_subset ..))
    (h.fixed_above _) (h.fixed_above _) p] with f H
  have this (z) (i : z ∈ above A B₁) (w) (j : w ∈ S.tubeAt (y z) z 0 r) {b} (o : b = 0 ∨ b = s ∧ z.base ∉ A.set μ) :
      ‖f.2 z (L.toSL γ • w)‖ ≤ (ℓ : ℝ) ^ ((lg (Ψ z) - (b - t)) * f.1) := by
    have k := above_mono h.subset i
    have x := h.near γ g z k.1 _ w j.1
    have c : ‖(L.toSL γ • w).base - y z‖ ≤ r := by simpa using j.2
    have n : _ ∈ above h.A' B := ⟨h.mem g i.1 x, h.centre.mem i.2 (c.trans h.radius.2)⟩
    refine (H z k _ n (b + -lg (Ψ z)) (by obtain rfl | ⟨rfl, -⟩ := o <;> linarith [h.deep z k]) fun u => ?_).trans_eq (by ring_nf)
    have := h.le u _ z k _ n x c
    rw [pw_add, pw_neg_lg_of_pos (h.pos z k)]; obtain rfl | ⟨rfl, e⟩ := o; exacts [by simpa using this.1, this.2 e]
  exact ⟨fun z i w j => by simpa using this z i w j (.inl rfl), fun z i w j => this z i.1 w j (.inr ⟨rfl, i.2⟩)⟩

variable {h}

theorem Holds.val (k : h.Holds γ Z Z' Y τ a) (l : ∀ z ∈ U, z ∈ Y ∧ U' ⊆ L.toSL γ • S.tubeAt (y z) z τ r ∧ t ≤ a - lg (Ψ z)) :
    ∀ᶠ p in Φ.shadow Z Z', ∀ z ∈ U, Val U' (t * p.1) (p.2 z) := by
  filter_upwards [k, Φ.eventually_pos] with p k pos z i w j
  obtain ⟨w, x, rfl⟩ := (l z i).2.1 j
  exact (k z (l z i).1 w x).trans (p_rpow_le.2 (by nlinarith [(l z i).2.2]))

theorem Holds.hasValuationOnProduct_tube (k : h.Holds γ Z Z' Y τ a) (g : γ ∈ F) (n : MeasurableSet Z) (n' : MeasurableSet Z') (i : z ∈ above A B₁) (iU : z ∈ U) (u : Fixed U)
    (p : 0 ≤ τ) (o : τ + 2 * δ ≤ s) (la : a ≤ s) (l : ∀ w ∈ U, w ∈ Y ∧ w.base ∈ A.set 0 ∧ apart z w ≤ S.wide ∧ ‖y z - y w‖ ≤ r ∧ t ≤ a - lg (Ψ w)) :
    ∃ U', S.tubeAt (y z) (L.toSL γ • z) (τ + 3 * δ) r ⊆ U' ∧ U' ⊆ S.tubeAt (y z) (L.toSL γ • z) τ r ∧ U' ⊆ above h.A' B ∧ Fixed U' ∧ Φ.HasValuationOnProduct Z U Z' U' t := by
  obtain ⟨_, -, wd⟩ := And.intro h.tubes.pos h.tubes.wide
  have j := h.smul_mem g i.1
  obtain ⟨U', a, b, st⟩ := h.tubes.stable _ j (y z) (by simpa using h.centre.near i.2) r h.radius (τ + 2 * δ) ⟨by linarith, o⟩
  obtain ⟨V, v, aff, c⟩ := h.exists_affinoid (z' := z) h.one i.1 (by simpa using h.tubes.wide.1.le) A
  obtain ⟨V', v', aff', c'⟩ := h.exists_affinoid g i.1 h.refl h.A'
  replace st := st.mono fun w m => c' w (h.tubes.small _ j _ w m.1) (h.centre.mem i.2 m.2)
  refine ⟨U', (h.tubes.anti).trans a, b.trans h.tubes.anti, st.subset.trans v', st.fixed, Pair.transfer (k.val fun w m => ?_)
    (Pair.nearOn h.left h.right h.coef h.nonneg aff aff' v v' (by linarith [h.deep z (above_mono h.subset i), (l z iU).2.2.2.2])) n n' u
    (fun w m => c w ((l w m).2.2.1.trans wd) (l w m).2.1) st⟩
  obtain ⟨m, -, x, e, l⟩ := l w m
  refine ⟨m, b.trans ((h.tubes.down ⟨γ, g, rfl⟩ (h.subset i.1) h.refl (τ + δ)).trans (smul_set_mono ?_)), l⟩
  simpa [S.tubeAt_congr e] using h.tubes.up (t := τ + δ) (y := y z) (r := r) (z' := w) ⟨1, h.one, rfl⟩ (h.subset i.1) (by simpa) τ

theorem Holds.vanishes_on_tube_neighbourhood (k : h.Holds γ Z Z' Y τ a) (g : γ ∈ F) (n : MeasurableSet Z) (n' : MeasurableSet Z') (i : z ∈ B₁) (x : apart (L.toSL γ • z) z' ≤ S.wide)
    (p : 0 ≤ τ) (o : τ + 4 * δ ≤ s) (la : a ≤ s) (q : r₁ ∈ Ioc 0 S.wide) (big : ∀ b, ‖b - z.base‖ ≤ S.wide → b ∈ A.set 0)
    (l : ∀ w, apart z w ≤ d₀ → ‖w.base - z.base‖ ≤ r₁ → w ∈ Y ∧ ‖z'.base - y w‖ ≤ r ∧ t ≤ a - lg (Ψ w)) (u : Fixed (S.ball z' r)) :
    ∃ U, S.tube z s r₁ ⊆ U ∧ Fixed U ∧ U ⊆ above A B ∧ Φ.HasValuationOnProduct Z U Z' (S.ball z' r) t := by
  obtain ⟨_, w₀, wd⟩ := And.intro h.tubes.pos h.tubes.wide
  have j := h.subset i
  have a₀ := big z.base (by simpa using w₀.le)
  obtain ⟨-, e, le⟩ := l z (h.refl.trans wd) (by simpa using q.1.le)
  obtain ⟨U, a, b, st⟩ := h.tubes.stable _ j z.base (by simpa using w₀.le) r₁ q (τ + 3 * δ) ⟨by linarith, by linarith⟩
  obtain ⟨V, v, aff, c⟩ := h.exists_affinoid (z' := z) h.one i (by simpa using w₀.le) A
  obtain ⟨V', v', aff', c'⟩ := h.exists_affinoid g i x h.A'
  replace st := st.mono fun w m => c w (h.tubes.small _ j _ w m.1) (big _ m.2)
  refine ⟨U, .trans h.tubes.anti a, st.fixed, st.subset.trans v, (Pair.transfer (Φ := Φ.swap)
    ((Pair.tendsto_swap.eventually (k.val (U := U) (U' := S.ball z' r) (t := t) fun w m => ?_)).mono fun _ h z a w b => h w b z a)
    (Pair.nearOn h.left h.right h.coef h.nonneg aff aff' v v' (by linarith [h.deep z ⟨j, a₀⟩])).swap n' n u
    (fun w m => c' w (m.1.trans wd) (h.centre.mem a₀ (by simpa using (Local.add_le m.2 e).trans h.radius.2))) st).swap⟩
  obtain ⟨y₁, e, l⟩ := l w (h.tubes.small _ j _ w (b m).1) (b m).2
  have W := v (st.subset m)
  refine ⟨y₁, fun u k => h.tubes.down (t := τ + δ) ⟨γ, g, rfl⟩ W.1 h.refl τ p (by linarith) le_rfl ⟨?_, by simpa using Local.add_le k.2 e⟩, l⟩
  exact h.tubes.symm z' (h.mem g i (x.trans wd)) _ ⟨by linarith, by linarith⟩ _
    ⟨((h.tubes.up (t := τ + 3 * δ) ⟨γ, g, rfl⟩ j x (τ + δ + δ)) (smul_mem_smul_set (b m))).1, by simpa using Local.sub_le (h.centre.near W.2) (e.trans h.radius.2)⟩ u k.1

variable {v : Leaf.Vertex m} {V : Finset Rim} {X : L.Listing v V} {d : Side → ℝ} {e : Bop K} {π : X.J → Bop K} (R : X.Jets d T e π)

omit h in
theorem _root_.SteinbergForms.Filling.Cells.fixed_core (p : ∀ k, 0 < d k) (j t) : Fixed (X.core d j t) := by
  convert (X.hasMass j).fixed (X.affinoid j).fixes (r := fun i => (pw t ^ (d ((X.node j).side i) / X.count)⁻¹ / pw (X.depth ((X.node j).2.1.1 i)) : ℝ≥0))
    fun i => div_pos (NNReal.rpow_pos (negPower_pos _)) (negPower_pos _) using 1
  exact Set.ext fun z => and_congr_right' (forall_congr' fun i => by
    rw [NNReal.coe_le_coe, div_le_div_iff_of_pos_right (negPower_pos _), NNReal.le_rpow_inv_iff (div_pos (p _) (Nat.cast_pos.2 X.count_pos))])

variable (h) in
theorem dies_on_core {η j} (k : Φ.HasValuationOnProduct Z (L.toSL η • X.piece j) Z' U' a) (n : MeasurableSet Z) (w : Z ⊆ L.window) (lv : L.toG η • X.leaves j ⊆ Z)
    (x : X.piece j ⊆ above A B) (x' : L.toSL η • X.piece j ⊆ above A B) (u : U' ⊆ above h.A' B) (i : t ∈ Icc 0 1) (l : a + t ≤ h.θ - h.C)
    (E : ∀ k, L.left e (Φ.fst k) = Φ.fst k) (low : Low (Φ.swap.slice (R j).read) Z' U' (a + t)) :
    Φ.HasValuationOnProduct (L.toG η • X.leaves j) (L.toSL η • X.core d j (X.loss d + t)) Z' U' (a + t) := Φ.vanishes_of_low_slice fun q p => by
  have s : (Φ.slice q).IsSection _ _ := h.left.sum fun k => (p.deep (h.right.low u k)).mul (h.coef k)
  have c (t) : X.core d j t ⊆ X.piece j := sep_subset ..
  refine Low.move ((R j).taylor i (by simp only [Pair.slice, map_sum, map_smul, E]) ((s.near _ x (X.affinoid j)).mono .rfl fun _ _ => negPower_anti l)
    ((k.low ((X.affinoid j).smul _).fixes n p).move (γ := η⁻¹) s (by linarith [i.1]) w x' ((c _).trans x) (by simpa [subset_smul_set_iff]) (by rw [map_inv, inv_smul_smul]; exact c _))
    (deep_iff_power.1 ((p.deep low).of_eq ?_))) s l (X.leaves_subset j) ((c _).trans x) ((smul_set_mono (c _)).trans x') .rfl .rfl
  exact Φ.slice_swap (fun k => (R j).on_read .rfl (Φ.on_fst k)) (p.on <| Φ.on_snd ·)

variable (Φ S B F A y Ψ r X d e) in
structure IsFine : Prop where
  pos (k) : 0 < d k
  left (k) : L.left e (Φ.fst k) = Φ.fst k
  subset (j) : X.piece j ⊆ above A B
  near (j) : ∀ z ∈ X.piece j, ‖y (X.point j).2 - y z‖ ≤ r ∧ ∀ η ∈ F, Ψ (L.toSL η • z) = Ψ (X.point j).2 ∧ apart (L.toSL η • (X.point j).2) (L.toSL η • z) ≤ S.wide

theorem Holds.tubes (k : h.Holds γ Z Z' (above A Y') τ a) (f : IsFine Φ S B F A y Ψ r X d e) (g : γ ∈ F) (n : MeasurableSet Z) (n' : MeasurableSet Z')
    (w : Z ⊆ L.window) (ne : Z₁.Nonempty) (wi : Within S.wide Y Y') (sub : Y' ⊆ B₁) (p : 0 ≤ τ) (o : τ + 4 * δ ≤ s) (la : a + t ≤ s) (lt : t ≤ 1)
    (loss : X.loss d ∈ Icc 0 t) (H : ∀ η j, (Z₁ ∩ L.toG η • X.leaves j).Nonempty → (B₁ ∩ L.toSL η • X.piece j).Nonempty → η ∈ F ∧ L.toG η • X.leaves j ⊆ Z ∧
      Low (Φ.swap.slice (R j).read) Z' (S.tubeAt (y (X.point j).2) (L.toSL γ • L.toSL η • (X.point j).2) τ r) (a + t - lg (Ψ (X.point j).2))) :
    h.Holds γ Z₁ Z' (above A Y ∩ X.tubes d t) (τ + 5 * δ) (a - X.loss d + t) := by
  obtain ⟨_, _, _, _, _⟩ := And.intro h.finite.to_subtype (And.intro X.fintype.finite (And.intro h.tubes.pos loss))
  let I := {p : F × X.J // (Z₁ ∩ L.toG p.1 • X.leaves p.2).Nonempty ∧ (Y ∩ L.toSL p.1 • X.piece p.2).Nonempty}
  have mem (i : I) (w) (m : w ∈ X.piece i.1.2) : L.toSL i.1.1 • w ∈ above A Y' := by
    obtain ⟨_, a, z, b, rfl⟩ := i.2.2
    exact ⟨wi.mem a (apart_le_of (apart_rev ((f.near _ z b).2 _ i.1.1.2).2) ((f.near _ w m).2 _ i.1.1.2).2), by simpa using (f.subset _ m).2⟩
  choose U' big fx D using fun i : I => show ∃ U', S.tubeAt (y (X.point i.1.2).2) (L.toSL γ • L.toSL i.1.1 • (X.point i.1.2).2) (τ + 3 * δ) r ⊆ U' ∧ Fixed U' ∧
      Φ.HasValuationOnProduct (L.toG i.1.1 • X.leaves i.1.2) (L.toSL i.1.1 • X.core d i.1.2 t) Z' U' (a - lg (Ψ (X.point i.1.2).2) + (t - X.loss d)) by
    obtain ⟨⟨⟨η, c⟩, j⟩, x, x'⟩ := i
    replace mem := mem ⟨(⟨η, c⟩, j), x, x'⟩
    dsimp only at mem ⊢
    have z := (X.point_mem j).2
    obtain ⟨-, lv, low⟩ := H η j x ⟨_, sub (mem _ z).1, smul_mem_smul_set z⟩
    obtain ⟨U', a₁, a₂, a₃, fx, D⟩ := k.hasValuationOnProduct_tube (t := a - lg (Ψ (X.point j).2)) g n n' (above_mono sub (mem _ z)) (smul_mem_smul_set z) ((X.affinoid j).smul _).fixes p
      (by linarith) (by linarith) (forall_mem_image.2 fun w m => ⟨mem w m, (mem w m).2, ((f.near j w m).2 η c).2,
        by simpa only [h.centre.smul] using (f.near j w m).1, by rw [((f.near j w m).2 η c).1]⟩)
    rw [h.centre.smul] at a₁ a₂
    exact ⟨U', a₁, fx, by
      simpa only [add_sub_cancel] using h.dies_on_core (t := t - X.loss d) R D n w lv (f.subset j) (smul_set_subset_iff.2 fun w m => above_mono (sub.trans h.subset) (mem w m)) a₃
        ⟨by linarith, by linarith⟩ (by linarith [h.deep _ (f.subset j z)]) f.left (low.of_le .rfl a₂)⟩
  refine (Pair.eventually_of_cover (W := Z₁) fun i : I => ⟨(fixed_core f.pos _ _).smul _, fx i, L.measurable_smul (X.measurable _) _, D i⟩).mono
    fun q k z i w j => (k z _ (a - lg (Ψ z) + (t - X.loss d)) (fun u m => ?_) ne).trans_eq (by ring_nf)
  obtain ⟨η, c, (a : L.toG η • u ∈ _), b⟩ := X.exists_mem_core f.pos loss.2 u i.2
  rw [← mem_inv_smul_set_iff, ← map_inv] at a b
  have b' := smul_set_mono (sep_subset ..) b
  let x : I := ⟨(⟨η⁻¹, (H _ c ⟨u, m, a⟩ ⟨z, sub (wi.mem i.1.1 h.refl), b'⟩).1⟩, c), ⟨u, m, a⟩, z, i.1.1, b'⟩
  obtain ⟨z₁, k, E : _ • _ = _⟩ := id b'
  obtain ⟨ce, l⟩ := f.near c z₁ k
  obtain ⟨eq, l⟩ := E ▸ l η⁻¹ x.1.1.2
  rw [← h.centre.smul (L.toSL η⁻¹) z₁, E] at ce
  refine ⟨x, a, b, big x ((h.tubes.up (t := τ + 4 * δ) ⟨γ, g, rfl⟩ (h.subset (sub (mem x _ (X.point_mem c).2).1)) h.refl (τ + 3 * δ)) (smul_mem_smul_set ?_)), by rw [eq]⟩
  simpa only [map_one, one_smul, ← S.tubeAt_congr ce] using (h.tubes.up (t := τ + 5 * δ) ⟨1, h.one, rfl⟩ (h.subset (sub (wi.mem i.1.1 h.refl)))
    (by simpa only [map_one, one_smul] using apart_rev l) (τ + 4 * δ)) (smul_mem_smul_set j)

theorem iterate {Y : ℕ → Set (Pt (m + 1))} {Z : ℕ → Set G} {N : ℕ} {c : ℝ} (f : IsFine Φ S B F A y Ψ r X d e) (g : γ ∈ F) (n : ∀ i, MeasurableSet (Z i))
    (n' : MeasurableSet Z') (mono : Monotone Z) (w : Z N ⊆ L.window) (ne : (Z 0).Nonempty) (sub : ∀ i ≤ N, Y i ⊆ B₁) (ps : 0 ≤ s) (p : s / 2 ≤ τ)
    (o : τ + N * (5 * δ) ≤ s) (la : s' ≤ s) (pt : t ∈ Ioc 0 1) (loss : X.loss d ∈ Icc 0 (c / 2)) (lc : c ≤ t) (many : s ≤ N * (c / 2))
    (gain : ∀ i < N, Gains S A Ψ {z | z ∈ X.tubes d t ∨ z.base ∉ A.set μ} s t c (Y i) (Y (i + 1)))
    (H : ∀ i < N, ∀ η j, (Z i ∩ L.toG η • X.leaves j).Nonempty → (B₁ ∩ L.toSL η • X.piece j).Nonempty → η ∈ F ∧ L.toG η • X.leaves j ⊆ Z (i + 1) ∧
      Low (Φ.swap.slice (R j).read) Z' (S.tubeAt (y (X.point j).2) (L.toSL γ • L.toSL η • (X.point j).2) τ r) (s' - lg (Ψ (X.point j).2))) :
    h.Holds γ (Z 0) Z' (above A (Y 0)) (τ + N * (5 * δ)) (s' - 2 * t) := by
  obtain ⟨η, _, ⟨_, _⟩, _, _⟩ := And.intro h.tubes.thick_pos (And.intro h.tubes.pos (And.intro pt loss))
  suffices ∀ j i : ℕ, i + j = N → ∀ a ≤ s' - 2 * t, a ≤ j * (c / 2) - t → h.Holds γ (Z i) Z' (above A (Y i)) (τ + j * (5 * δ)) a from
    this N 0 (zero_add _) _ le_rfl (by linarith)
  intro j; induction j with
  | zero => exact fun i e a _ l => ((h.start g pt.1 ps).1.and Φ.eventually_pos).mono fun _ k =>
    k.1.mono k.2 η (above_mono (sub i e.le)) (by push_cast; linarith) (by simpa using l)
  | succ j I
  intro i E a l₁ l₂
  have lt : i < N := by omega
  have b : (j + 1) * (5 * δ) ≤ N * (5 * δ) := by gcongr; exact_mod_cast (by omega : j + 1 ≤ N)
  have z : 0 ≤ j * (5 * δ) := by positivity
  push_cast at l₂ ⊢
  replace I := I (i + 1) (by omega) (a - c / 2) (by linarith) (by linarith)
  obtain ⟨Y₁, 𝒞, fin, aff, wi, G⟩ := gain i lt
  have s₁ : Y₁ ⊆ Y (i + 1) := fun _ m => wi.mem m h.refl
  have s₂ := (sub _ lt).trans h.subset
  filter_upwards [I.filter_mono (Pair.shadow_mono (mono i.le_succ)), (h.start g pt.1 ps).1, (h.start g pt.1 ps).2, Φ.eventually_pos,
    I.tubes (t := t) R f g (n _) n' ((mono lt).trans w) (ne.mono (mono i.zero_le)) wi (sub _ lt) (by linarith) (by linarith) (by linarith) pt.2 ⟨loss.1, by linarith⟩
      fun η j a b => (H i lt η j a b).imp_right (.imp_right fun k => k.of_le .rfl h.tubes.anti),
    fin.eventually_all.2 fun V m => (Pair.nearOn h.left h.right h.coef h.nonneg (affinoid_above (aff V m).1 _)
      ((affinoid_above (aff V m).1 h.A').smul (L.toSL γ)) (above_mono ((aff V m).2.trans s₂))
      (smul_set_subset_iff.2 fun z k => ⟨h.smul_mem g (sub _ lt ((aff V m).2 k.1)), by simpa using k.2⟩) (sub_one_lt _)).eventually] with q I u₀ edge pos tube near
  refine (G _ y h.centre r h.radius (τ + (j + 1) * (5 * δ)) ⟨by linarith, by linarith⟩ (a - c) (by linarith) _ pos _ (h.θ - h.C - 1)
    (fun z m => by linarith [h.deep z (above_mono s₂ m)]) ?_ (u₀.mono pos η (above_mono (s₁.trans (sub _ lt)))) (I.mono pos η (above_mono s₁)) fun z m => ?_).mono pos η .rfl
  · intro V m
    obtain ⟨H, ⟨ν, _, f, g, an, e⟩, k⟩ := near V m
    refine ⟨fun z w => H z (L.toSL γ • w), ⟨ν, _, f, fun k w => g k (L.toSL γ • w), fun k => (an k).imp_right fun ⟨s, a⟩ => ?_, fun _ _ => e ..⟩,
      fun z a w b => k z a _ (smul_mem_smul_set b)⟩
    exact (s.exists_comp (L.toSL γ).1 1).imp fun _ k => by simpa [Shtuka.sl_smul] using (k _ _ a).subset fun w m => ⟨w, m, by simp; rfl⟩
  obtain k | k := m.2
  exacts [(tube.mono (τ' := τ + (j + 1) * (5 * δ)) (a' := a - c + t) pos η .rfl) z ⟨m.1, k⟩,
    (edge.mono (τ' := τ + (j + 1) * (5 * δ)) (a' := a - c + t) pos η .rfl) z ⟨above_mono (s₁.trans (sub _ lt)) m.1, k⟩]

end Scene
end SteinbergForms.Filling.Cells
