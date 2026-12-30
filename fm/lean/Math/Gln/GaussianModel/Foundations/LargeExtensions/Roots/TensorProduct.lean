import Gln.GaussianModel.Foundations.LargeExtensions.Roots.UniformIntegrability
import Gln.GaussianModel.Foundations.Sites.Main
import Gln.GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Topology Limit
open Filter hiding map comap
variable {L : Lin} [Tensor L] [Degrees L] {ι κ I J : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Y Y' : L.Sub κ} {P : Class L}
  {S T : Set Site} {a ε : ℝ}

theorem subquotient_tens_sup_tens (p : IsSubbundlePair X' X) (q : IsSubbundlePair Y' Y) : IsSubbundlePair (X'.tens Y ⊔ X.tens Y') (X.tens Y) := by
  simpa using (p.tens (.refl q.2)).sup (.tens (.refl p.2) q)

structure Rules (D : ι → L.Div) (E : κ → L.Div) (X' X : L.Sub ι) (Y' Y : L.Sub κ) : Prop where
  tens : deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y
  span : letI F (p : ι × κ) := D p.1 + E p.2
    deg F (X'.tens Y ⊔ X.tens Y') = deg F (X'.tens Y) + deg F (X.tens Y') - deg F (X'.tens Y')
  slopes (a b) : SlopesLe D X' X a → SlopesLe E Y' Y b → SlopesLe (fun p => D p.1 + E p.2) (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b)

structure Base (P : Class L) : Prop where
  step {ι : Type} [Finite ι] {X Y : L.Sub ι} (D t) : P X → P Y → IsSubbundlePair X Y → P ((hn D).step X Y t)
  rules {ι κ : Type} [Finite ι] [Finite κ] (D E) {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} :
    HarderNarasimhanLattice.Pair (fun X => P X ∧ On S X ∧ Bdl X) X' X → HarderNarasimhanLattice.Pair (fun Y => P Y ∧ On Sᶜ Y ∧ Bdl Y) Y' Y → Rules D E X' X Y' Y
  stable {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} {a : ℝ} :
    HarderNarasimhanLattice.Pair (fun X => P X ∧ On S X ∧ Bdl X) X' X → HarderNarasimhanLattice.Pair (fun Y => P Y ∧ On Sᶜ Y ∧ Bdl Y) Y' Y → 0 ≤ a →
      Stable a 0 X' → Stable a 0 X → Stable a 0 Y' → Stable a 0 Y → Stable (2 * a) 0 (X'.tens Y ⊔ X.tens Y')

structure Side (P : Class L) (S : Set Site) (c : I → Cut L) (Q : L.Sub ι → Prop) : Prop extends Evenly c Q where
  mem {X : L.Sub ι} : Q X → P X
  on {X : L.Sub ι} : Q X → On S X
  on_cut (i) : On S (c i).E
  on_cut' (i) : On S (c i).E'

namespace Side
variable {c : I → Cut L} {d : J → Cut L} {Q : L.Sub ι → Prop} {R : L.Sub κ → Prop} (h : Side P S c Q) (k : Side P Sᶜ d R)

def cut (i : I × J) : Cut L where
  E := (c i.1).E ⊓ (d i.2).E
  E' := (c i.1).E' ⊔ (d i.2).E'
  neutral := Neutral.inf (c _).neutral (d _).neutral
  neutral' := Neutral.sup (c _).neutral' (d _).neutral'
  isCompl := by
    have p := On.indep_compl (h.on_cut i.1) (k.on_cut i.2)
    have e := p.inf_sup (On.indep_compl (h.on_cut i.1) (k.on_cut' i.2))
    rw [(d _).isCompl.sup_eq_top, inf_top_eq] at e
    have t : (c i.1).E ⊓ (d i.2).E ⊔ ((c i.1).E' ⊔ (d i.2).E') = ⊤ :=
      top_le_iff.1 ((c i.1).isCompl.sup_eq_top.ge.trans (sup_le (e.le.trans (by clear e; order)) (by clear e; order)))
    have r := rk_sup_add_inf ((c i.1).E ⊓ (d i.2).E) ((c i.1).E' ⊔ (d i.2).E')
    have s (c : Cut L) : rk c.E' = _ := c.rk_symm
    rw [t, p.rk_inf, (On.indep_compl (h.on_cut' _) (k.on_cut' _)).rk_sup, s, s] at r
    exact .of_eq (by simpa using r) t

theorem rk_cut (i) : rk (h.cut k i).E = rk (c i.1).E * rk (d i.2).E := (On.indep_compl (h.on_cut _) (k.on_cut _)).rk_inf

theorem part_tens (i) : (h.cut k i).part (X.tens Y) = ((c i.1).part X).tens ((d i.2).part Y) := by
  simp only [Cut.part, cut, tens, left_inf, right_inf, pow_left, pow_right, Lin.Sub.pow_inf]; exact inf_inf_inf_comm ..

include h in
theorem on_part (x : On S X) (i) : On S ((c i).part X) := (On S).inf x ((On S).pow (h.on_cut i))

include h in
theorem pair (x : HarderNarasimhanLattice.Pair Q X' X) : HarderNarasimhanLattice.Pair (fun X => P X ∧ On S X ∧ Bdl X) X' X := ⟨⟨h.mem x.1, h.on x.1, h.bdl x.1⟩, ⟨h.mem x.2, h.on x.2, h.bdl x.2⟩, x.le⟩

theorem even_tens (x : Q X) (y : R Y) (i) : (h.cut k i).Even (X.tens Y) := by
  have o := h.on_part (h.on x) i.1; have p := On.indep_compl o (k.on_part (k.on y) i.2)
  refine ⟨?_, ?_⟩
  · have e := sup_tens (X' := (c i.1).symm.part X) (On.indep_compl o (k.on y))
      (On.indep_compl ((On S).inf (h.on x) ((On S).pow (h.on_cut' _))) (k.on y))
    have e' := tens_sup (Y' := (d i.2).symm.part Y) p (On.indep_compl o ((On _).inf (k.on y) ((On _).pow (k.on_cut' _))))
    rw [(k.even y _).splits.eq] at e'; rw [(h.even x _).splits.eq, e', sup_assoc] at e
    rw [Cut.Splits, part_tens]
    refine e.le.trans (sup_le_sup_left (le_inf (le_sup_right.trans e.ge) (sup_le ?_ ?_)) _)
    · exact inf_le_of_right_le ((right_mono (inf_le_of_right_le (pow_mono le_sup_right))).trans (pow_right _).le)
    · exact inf_le_of_left_le ((left_mono (inf_le_of_right_le (pow_mono le_sup_left))).trans (pow_left _).le)
  · rw [part_tens, rk_tens p, rk_tens (On.indep_compl (h.on x) (k.on y)), rk_cut, (h.even x _).rk_eq, (k.even y _).rk_eq]; ring

section
variable (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y)
include x' x y' y

theorem dist_tens (i) (p : dist ((c i.1).part X') ((c i.1).part X) ≤ rk (c i.1).E * a)
    (q : dist ((d i.2).part Y') ((d i.2).part Y) ≤ rk (d i.2).E * ε) :
    dist ((h.cut k i).part (X'.tens Y')) ((h.cut k i).part (X.tens Y)) ≤ rk (h.cut k i).E * (Nat.card κ * a + Nat.card ι * ε) := by
  rw [part_tens, part_tens, rk_cut]
  refine (dist_tens_tens_le (On.indep_compl (h.on_part x' _) (k.on_part y' _)) (On.indep_compl (h.on_part x _) (k.on_part y' _))
    (On.indep_compl (h.on_part x _) (k.on_part y _))).trans ?_
  have := rk_nonneg (c i.1).E; have := rk_nonneg (d i.2).E
  grw [(d i.2).rk_le (X := Y'), (c i.1).rk_le (X := X), p, q]; linarith

theorem near_tens {l l'} (n : Near c l X' X) (n' : Near d l' Y' Y) : Near (h.cut k) (l ×ˢ l') (X'.tens Y') (X.tens Y) := fun ε p => by
  obtain ⟨δ, q, s⟩ := exists_pos_mul_lt p (Nat.card κ + Nat.card ι)
  exact ((n δ q).prod_mk (n' δ q)).mono fun i m => (h.dist_tens k x' x y' y i m.1 m.2).trans (mul_le_mul_of_nonneg_left (by linarith) (rk_nonneg _))

end

variable (b : Base P)

section
variable {e : Cut L} (ev : ∀ {X Y}, Q X → R Y → e.Even (X.tens Y))
include h k ev

theorem even_span (x' : Q X') (x : Q X) (y' : R Y') (y : R Y) : e.Even (X'.tens Y ⊔ X.tens Y') := by
  have p := ev x' y; have q := ev x y'; have r := (ev (h.inf x' x) (k.inf y y')).rk_eq
  rw [tens_inf, Cut.part_inf] at r
  refine ⟨p.splits.sup q.splits, ?_⟩
  rw [p.splits.part_sup q.splits]
  linear_combination p.rk_eq + q.rk_eq - r + rk_sup_add_inf (e.part (X'.tens Y)) (e.part (X.tens Y')) - rk e.E * rk_sup_add_inf (X'.tens Y) (X.tens Y')

include b

theorem deg_span (x : HarderNarasimhanLattice.Pair Q X' X) (y : HarderNarasimhanLattice.Pair R Y' Y) (D : ι → L.Div) (E : κ → L.Div) : letI F (p : ι × κ) := D p.1 + E p.2
    deg F (e.part (X'.tens Y ⊔ X.tens Y')) = deg F (e.part (X'.tens Y)) + deg F (e.part (X.tens Y')) - deg F (e.part (X'.tens Y')) := by
  have q : X'.tens Y' = X'.tens Y ⊓ X.tens Y' := by simp [← tens_inf, x.le, y.le]
  rw [q]
  exact (ev x.1 y.2).splits.deg_sup (ev x.2 y.1).splits (Bdl.tens (h.bdl x.1) (k.bdl y.2)) (Bdl.tens (h.bdl x.2) (k.bdl y.1))
    (q ▸ (b.rules D E (h.pair x) (k.pair y)).span)

theorem deg_tens_le [Complete L] (x : Q X) (y : R Y) (D : ι → L.Div) (E : κ → L.Div) : letI F (p : ι × κ) := D p.1 + E p.2
    deg F (e.part (X.tens Y)) ≤ rk e.E * deg F (X.tens Y) := by
  let f (X : L.Sub ι) (Y : L.Sub κ) := deg (fun p => D p.1 + E p.2) (e.part (X.tens Y))
  have := le_of_layers (D := D) (fun X => f X Y - rk e.E * rk X * deg E Y) (mul_nonneg (rk_nonneg e.E) (rk_nonneg Y)) (h.bdl x) x
    (fun t => h.step D t h.bot x bot_le) fun X' X s x' x p H => by
      have := le_of_layers (D := E) (fun Y => f X Y - f X' Y - rk e.E * (rk X - rk X') * s * rk Y)
        (mul_nonneg (rk_nonneg e.E) (sub_nonneg.2 (rk_mono p.le))) (k.bdl y) y (fun t => k.step E t k.bot y bot_le) fun Y' Y t y' y q K => by
          have := (e.slopesLe ((b.rules D E (h.pair ⟨x', x, p.le⟩) (k.pair ⟨y', y, q.le⟩)).slopes s t H K) (subquotient_tens_sup_tens p q)).deg_le (e.isSubbundlePair_part (subquotient_tens_sup_tens p q))
          have i {X Y} (x : Q X) (y : R Y) := On.indep_compl (h.on x) (k.on y)
          rw [h.deg_span k b ev ⟨x', x, p.le⟩ ⟨y', y, q.le⟩, (ev x y).rk_eq, (h.even_span k ev x' x y' y).rk_eq, rk_tens (i x y),
            rk_tens_sup_tens (i x y') (i x' y) (i x' y') p.le q.le] at this
          simp only [f]; linarith
      simp only [f, tens_bot, Cut.part_bot, deg_bot, rk_bot] at this ⊢; linarith
  rw [(b.rules D E (h.pair (.refl x)) (k.pair (.refl y))).tens]
  simp only [f, bot_tens, Cut.part_bot, deg_bot, rk_bot] at this; linarith

end

variable [Complete L] (x : HarderNarasimhanLattice.Pair Q X' X) (y : HarderNarasimhanLattice.Pair R Y' Y) (D : ι → L.Div) (E : κ → L.Div)
include b x y

theorem fair_cut_tens_sup_tens (i) : (h.cut k i).HasProportionalRankAndDegree (fun p => D p.1 + E p.2) (X'.tens Y ⊔ X.tens Y') := by
  have ev {X Y} (x : Q X) (y : R Y) := h.even_tens k x y i
  have f {X Y} (x : Q X) (y : R Y) := (h.deg_tens_le k b ev x y D E).antisymm <| by
    have := h.deg_tens_le k b (fun x y => (ev x y).symm) x y D E
    rw [Cut.rk_symm] at this
    linarith [(ev x y).splits.deg_eq (fun p => D p.1 + E p.2) (Bdl.tens (h.bdl x) (k.bdl y))]
  refine ⟨h.even_span k ev x.1 x.2 y.1 y.2, ?_⟩
  rw [h.deg_span k b ev x y, f x.1 y.2, f x.2 y.1, f x.1 y.1, (b.rules D E (h.pair x) (k.pair y)).span]; ring

theorem uniform_span : Uniform (h.cut k) (fun p => D p.1 + E p.2) (X'.tens Y ⊔ X.tens Y') := by
  have p a := h.pair_trim x a; have q a := k.pair_trim y a
  have x1 := h.bdl x.1; have x2 := h.bdl x.2; have y1 := k.bdl y.1; have y2 := k.bdl y.2
  have t {X : L.Sub ι} {Y : L.Sub κ} (x : Bdl X) (y : Bdl Y) : Tendsto (fun a => (trim a X).tens (trim a Y)) atTop (𝓝 (X.tens Y)) :=
    ((Continuous.tendsto (f := left κ) (by fun_prop) X).comp (tendsto_trim x)).inf_nhds
      ((Continuous.tendsto (f := right ι) (by fun_prop) Y).comp (tendsto_trim y))
  have t' {X : L.Sub ι} {Y : L.Sub κ} (x : Bdl X) (y : Bdl Y) :=
    ((tendsto_mul_dist_trim x).const_mul (Nat.card κ : ℝ)).add ((tendsto_mul_dist_trim y).const_mul (Nat.card ι : ℝ))
  have m {X Y} (x : Q X) (y : R Y) a i := h.dist_tens k (h.on (h.trim x a)) (h.on x) (k.on (k.trim y a)) (k.on y) i
    (h.dist_eq (h.trim x a) x _).le (k.dist_eq (k.trim y a) y _).le
  have e {X' X Y' Y} (x : HarderNarasimhanLattice.Pair Q X' X) (y : HarderNarasimhanLattice.Pair R Y' Y) i := (h.even_tens k x.1 y.2 i).splits.part_sup (h.even_tens k x.2 y.1 i).splits
  have f {X' X Y' Y} (x : HarderNarasimhanLattice.Pair Q X' X) (y : HarderNarasimhanLattice.Pair R Y' Y) i : (h.cut k i).HasProportionalRankAndDegree 0 (X'.tens Y ⊔ X.tens Y') := by
    simpa only [Pi.zero_def, add_zero] using h.fair_cut_tens_sup_tens k b x y 0 0 i
  refine .of_approx (subquotient_tens_sup_tens (h.isSubbundlePair_of_evenly x) (k.isSubbundlePair_of_evenly y)).1 (h.fair_cut_tens_sup_tens k b x y D E) (f x y)
    (fun a => (subquotient_tens_sup_tens (h.isSubbundlePair_of_evenly (p a)) (k.isSubbundlePair_of_evenly (q a))).1) (fun a => f (p a) (q a))
    ((t x1 y2).sup_nhds (t x2 y1)) (fun a n => b.stable (h.pair (p a)) (k.pair (q a)) n (stable_trim x1 n) (stable_trim x2 n)
      (stable_trim y1 n) (stable_trim y2 n)) (fun a i => (congrArg₂ dist (e (p a) (q a) i) (e x y i)).trans_le <|
        (dist_sup_sup ..).trans ((add_le_add (m x.1 y.2 a i) (m x.2 y.1 a i)).trans (mul_add ..).ge)) ?_
  convert (t' x1 y2).add (t' x2 y1) using 2 <;> ring

end Side
end GaussianFoundations.Roots
