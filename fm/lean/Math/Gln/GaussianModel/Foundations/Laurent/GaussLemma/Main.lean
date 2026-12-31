import Gln.GaussianModel.Foundations.Laurent.GaussLemma.ValuationBound
import Gln.GaussianModel.Foundations.Laurent.GaussLemma.ProductsOfCopies
import Gln.GaussianModel.Foundations.Laurent.Statements

noncomputable section
namespace GaussianFoundations.Laurent.Gauss
open Set Function Ser
variable {F F' G : Type} [OpField F] [OpField F'] [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  {Y : Cover (Ser F) G} {Γ : Subgroup G} {B : Set G} {a b : Frame} {D N ε r : ℝ} {L X : Ser F} {L' X' : Ser F'} (P : Y.Poles D) (φ : F →ₒ F')
include P

theorem small_of_insert (g : Y.HasGroup Γ) (m : Meets Γ B) {A : ℕ → Ser F} {A' : ℕ → Ser F'} (s : (a, A) ⫫ (b, A'))
    (h : ∀ i, ∃ Z ∈ Val ε, map φ (Y a b B) * (map φ (A i) * A' i) = Z * map φ (Y a b B)) : Small ε fun i => map φ (A i) * A' i := by
  have t : (a, fun l : List ℕ => (l.map A).prod) ⫫ (b, fun l : List ℕ => (l.map A').prod) := by
    refine .of (.symm (.of s.symm ?_)) ?_ <;> simp +contextual [funext_iff, List.smul_prod', comp_def]
  obtain ⟨c, k⟩ := exists_bound P φ g m t
  have e (l : List ℕ) : (l.map fun i => map φ (A i) * A' i).prod = map φ (l.map A).prod * (l.map A').prod := by
    induction l with
    | nil => simp
    | cons i l q =>
      have : map φ (l.map A).prod ⫫ A' i := by simpa using (((apart_prod.1 (prod_apart.1 t).2).2.apply l).symm.apply [i]).symm
      simp only [List.map_cons, List.prod_cons, q, map_mul, this.commute.mul_mul_mul_comm]
  refine ⟨D + c, fun l n => e l ▸ Val.mono (k l (l.length * ε - D) ?_) (by linarith)⟩
  rw [map_mul, mul_assoc, ← e]
  induction n with
  | nil => simpa using P.val a b B
  | @cons i l _ _ q =>
    obtain ⟨Z, v, e⟩ := h i
    rw [List.map_cons, List.prod_cons, ← mul_assoc, e, mul_assoc]
    exact Val.mul_le v q (by simp only [List.length_cons]; push_cast; linarith)

theorem mem_val (G' : Y.HasGroup Γ) (m : Meets Γ B) (s : (a, L, X) ⫫ (b, L', X')) (o : L = 1 ∨ X = 1) (o' : L' = 1 ∨ X' = 1)
    (v : map φ L * L' * map φ (Y a b B) * (map φ X * X') ∈ Val N) : map φ (L * X) * (L' * X') ∈ Val (N - 2 * D) := by
  obtain ⟨f, B', m', c⟩ := m.exists_cells
  let x := (a, map φ L, map φ X); let y := (b, L', X')
  obtain ⟨g, s, d⟩ := exists_copies (show x ⫫ y from s.of (by simp [x, OpHom.smul_eq_iff]))
  obtain ⟨p, hp⟩ := Frame.exists_fresh ((g · • x), (g · • y))
  obtain ⟨q, hq⟩ := Frame.exists_fresh (p, (g · • x), (g · • y))
  simp only [apart_prod] at hp hq
  have fresh (i) := And.intro (hp.imp (Frame.apart_pi.1 · i) (Frame.apart_pi.1 · i)) (hq.imp_right (And.imp (Frame.apart_pi.1 · i) (Frame.apart_pi.1 · i)))
  let A (γ i) := piece Y p (f ⁻¹' {γ}) (g i • (a, L, X))
  let A' (γ i) := piece (Y.image (map φ)) q (f ⁻¹' {γ}) (g i • y)
  have e (γ i) : map φ (A γ i) = piece (Y.image (map φ)) p (f ⁻¹' {γ}) (g i • x) := by simp [A, piece, x]
  have small (γ : G × G) : Small (N - 2 * D) fun i => map φ (A γ.1 i) * A' γ.2 i := by
    refine small_of_insert P φ G' (m' γ.1 γ.2) (a := p) (b := q) ?_ fun i => ?_
    · have : (q, (g · • y)) ⫫ (p, (g · • x)) := by casesm* _ ∧ _; apart
      refine .of (.symm (.of this ?_)) ?_
      · simp +contextual [funext_iff, A']
      · simp +contextual [funext_iff, ← (map φ).smul_eq_iff, e]
    obtain ⟨⟨_, _⟩, _, _, _⟩ := fresh i
    rw [e]
    exact insert_piece (P.map φ) m.measurable (m' ..).measurable (f.measurableSet_fiber _) (f.measurableSet_fiber _) (by grind)
      ((s.symm.apply i).symm.apply i) (by clear_value x y; apart) (by clear_value x y; apart) (by rcases o with rfl | rfl <;> simp [x])
      (by rcases o' with rfl | rfl <;> simp [y]) (by simpa [x, y, ← map_smul, ← Label.smul_apply] using Val.copy (g := g i) v)
  refine Small.mem_val (g := g) ?_ fun i j n => ?_
  · convert Small.sum small (fun γ δ i j n => ?_) (f.range ×ˢ f.range) with i
    · simp only [Finset.sum_product, ← Finset.sum_mul_sum, e, A', sum_piece]; simp [x, y]
    obtain ⟨⟨xx, yx⟩, xy, yy⟩ := (apart_prod.1 (show (g i • x, g i • y) ⫫ (g j • x, g j • y) from d n)).imp prod_apart.1 prod_apart.1
    obtain ⟨⟨⟨_, _⟩, qp, _, _⟩, ⟨_, _⟩, -, _, _⟩ := And.intro (fresh i) (fresh j)
    rw [e, e]
    exact .mul_left (.mul_right (commute_piece xx ‹_› ‹_›) (piece_apart xy qp.symm ‹_› ‹_›).commute)
      (.mul_right (piece_apart yx qp ‹_› ‹_›).commute (commute_piece yy ‹_› ‹_›))
  · refine .of (.symm (.of (d n).symm ?_)) ?_ <;> simp +contextual [x, y]

theorem coset {H : Subgroup G} [IsClosed (H : Set G)] {s : Frame →[Sym] Label (Ser F') (G ⧸ H)} {T : Set (G ⧸ H)} (c : Y.Connected)
    (h : (Y.image (map φ)).IsSection s) (o : IsOpen T) (n : T.Nonempty) (v : s a T * map φ X ∈ Val (r + 3 * D)) : X ∈ Val r := by
  obtain ⟨b, ba⟩ := Frame.exists_fresh (a, X)
  obtain ⟨w, k⟩ := (s b).law.nonempty_support (NeZero.ne _)
  obtain ⟨g, e⟩ := MulAction.exists_smul_eq G w n.some
  obtain ⟨B, T', oB, oT, gB, wT, l⟩ := isOpen_prod_iff.1 (o.preimage (continuous_smul (M := G))) g w (by simp [e, n.some_mem])
  have z : s b T' ≠ 0 := mt ((s b).eq_zero_iff oT.measurableSet).1 (((s b).law.mem_support_iff_forall w).1 k _ (oT.mem_nhds wT)).ne'
  obtain ⟨Z, sZ, e, -, i, -⟩ := exists_quasi_inverse_apart (X := s b T') (z := (a, X)) (by apart)
  have sX := (apart_prod.1 (show s b T' * Z ⫫ (a, X) by apart)).2
  replace sX := ((map φ).apart sX.symm).symm
  replace z : s b T' * Z ∉ Val 1 := fun v => z (by rw [← e, Val.idem_eq_zero v (by rw [← mul_assoc, e]) one_pos, zero_mul])
  have insert : map φ (Y a b B) * s b T' * s a T = map φ (Y a b B) * s b T' := by
    obtain ⟨c, e⟩ := h (apart_prod.1 ba).1.symm
    rw [← e, Label.act, Label.map_apply _ o.measurableSet, ← show _ = map φ (Y a b B) * _ from c.pair_apply oB.measurableSet oT.measurableSet,
      Label.mul _ (oB.prod oT).measurableSet (o.preimage continuous_smul).measurableSet, inter_eq_left.2 l]
  have sa : s b T' * Z ⫫ s a T := by obtain ⟨_, _⟩ := apart_prod.1 ba; obtain ⟨_, _⟩ := apart_prod.1 sZ; apart
  have k : map φ (Y a b B) * (map φ X * (s b T' * Z)) = map φ (Y a b B) * (s b T' * Z) * (s a T * map φ X) := by
    have : Z ⫫ s a T := by obtain ⟨_, _⟩ := apart_prod.1 sZ; apart
    simp only [← sX.commute.eq, ← mul_assoc, this.commute.right_comm, insert]
  have := mem_val P φ c (B := B) ⟨oB, fun x y => ⟨x⁻¹ * g * y⁻¹, trivial, by simpa [mul_assoc]⟩⟩ (a := a) (b := b) (L := 1) (X := X) (L' := 1)
    (X' := s b T' * Z) (N := r + 2 * D) (.of (x := (a, X)) (.symm (by apart)) (by simp)) (.inl rfl) (.inl rfl)
    (by simpa [k] using Val.mul_le (c := r + 2 * D) (Val.mul_right (Val.map (φ := φ) (P.val a b B)) i) v)
  by_contra x
  exact mul_notMem_val_of_le (n := 0) (b := r) sX (by simpa) (by simpa) (by simpa [sX.commute.eq] using this)

end Gauss

open Ser in
instance : Gauss where
  out {F _ G _ _ _ _ Y D} P := by
    refine ⟨fun {F'} _ φ Γ B a b X X' r r' g o m s x x' => ?_, fun φ _ _ _ _ _ _ _ => Gauss.coset P φ⟩
    simp only [apart_prod, prod_apart] at s; casesm* _ ∧ _
    have s : map φ X ⫫ X' := by apart
    have k {L X L' X'} := Gauss.mem_val P φ g ⟨o, m⟩ (a := a) (b := b) (L := L) (X := X) (L' := L') (X' := X') (N := r + r' + 2 * D)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine fun v => mul_notMem_val s (a := r) (by simpa) x' ?_
    · simpa using @k 1 X 1 X' (by apart) (by simp) (by simp) (by simpa [mul_assoc] using v)
    · simpa using @k X 1 1 X' (by apart) (by simp) (by simp) (by simpa [mul_assoc] using v)
    · simpa using @k 1 X X' 1 (by apart) (by simp) (by simp) (by simpa [mul_assoc] using v)
    · simpa using @k X 1 X' 1 (by apart) (by simp) (by simp) (by simpa [mul_assoc, s.commute.eq] using v)

end GaussianFoundations.Laurent
