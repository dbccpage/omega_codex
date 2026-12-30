import Gln.Reciprocity.FontaineMazur.Local.Lattice.DigitReadings

noncomputable section

open Real FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale

namespace FontaineMazurTheory.Local.Lattice

variable {I J ι : Type} [Fintype ι] {S : Scale I} {R Ω : I → Type} [∀ i, CommRing (R i)] {M : I → ℕ} [∀ i, NeZero (M i)]
  {D D' : ∀ i, Set (Digit (R i) (M i))} {a b c c' : ∀ i, Mat ι (R i)} {e e' : ∀ i, R i × ℂ}

theorem IsDigitSet.pull {S' : Scale J} {N} (h : IsDigitSet S D N) {p : J → I} (hp : ∀ {f}, S.Small f → S'.Small fun j => f (p j)) :
    IsDigitSet S' (fun j => D (p j)) fun k j => N k (p j) :=
  ⟨h.approx.pull hp, fun k => let ⟨low, a, b, c, d⟩ := h.complement k; ⟨fun j => low (p j), fun _ => a _, fun _ => b _, c.pull hp, d.pull hp⟩⟩

theorem isApprox_figure (h : S.IsApprox D) (ha : MildMat S a) : ∀ kind, S.IsApprox fun i => figure kind (a i) (D i)
  | true => h.image (isAlmostHom_line ha)
  | false => h.preimage (isAlmostHom_form ha)

theorem maps_scale_one : S.Maps (fun i => scale (1 : R i × ℂ)) D D := maps_of_mem (by simp)

theorem mild_one : Mild S fun i => ‖(1 : R i × ℂ).2‖ := mild_const ‖(1 : ℂ)‖

theorem maps_lines (ha : MildMat S a) (hb : MildMat S b) (hc : MildMat S c) (hc' : MildMat S c') (he : Mild S fun i => ‖(e i).2‖)
    (m : S.Maps (fun i => scale (e i)) D D') (eq : ∀ i, a i * c i * b i = e i • c' i) :
    S.Maps (fun i => act (a i) (b i)) (fun i => figure true (c i) (D i)) fun i => figure true (c' i) (D' i) := by
  refine maps_of_within fun _ f w => ?_
  obtain ⟨z, w, close⟩ := (isAlmostHom_line hc).within_image.1 w
  refine (isAlmostHom_line hc').within_image.2 ⟨_, m.within (isAlmostHom_scale he) w, ((isAlmostHom_act ha hb).close close).trans ?_⟩
  exact (((reads_lift z).line hc).act ha hb).close (((reads_lift z).scale he).line hc') fun i x => by
    rw [Matrix.mul_smul, Matrix.smul_mul, eq, smul_smul, mul_comm]

theorem maps_hyperplanes (h : S.IsApprox D) (h' : S.IsApprox D') (ha : MildMat S a) (hb : MildMat S b) (hc : MildMat S c)
    (hc' : MildMat S c') (he : Mild S fun i => ‖(e i).2‖) (m : S.Maps (fun i => scale (e i)) D D') (eq : ∀ i, b i * c' i * a i = e i • c i) :
    S.Maps (fun i => act (a i) (b i)) (fun i => figure false (c i) (D i)) fun i => figure false (c' i) (D' i) := by
  refine maps_of_within fun _ f w => ((isAlmostHom_form hc').within_preimage h').2 ?_
  refine Close.within ?_ (m.within (isAlmostHom_scale he) (((isAlmostHom_form hc).within_preimage h).1 w))
  exact (((reads_lifts f).act ha hb).form hc').close (((reads_lifts f).form hc).scale he) fun i x => by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem maps_line_hyperplane (h' : S.IsApprox D') (hc : MildMat S c) (hc' : MildMat S c')
    (m : S.Maps (fun i => scale (c i * c' i).trace) D D') :
    S.Maps (fun _ x => x) (fun i => figure true (c i) (D i)) fun i => figure false (c' i) (D' i) := by
  refine maps_of_within fun _ f w => ((isAlmostHom_form hc').within_preimage h').2 ?_
  obtain ⟨z, w, close⟩ := (isAlmostHom_line hc).within_image.1 w
  refine (((isAlmostHom_form hc').close close).trans ?_).within (m.within (isAlmostHom_scale (hc.mul hc').trace) w)
  exact (((reads_lift z).line hc).form hc').close ((reads_lift z).scale (hc.mul hc').trace) fun i x => by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, mul_comm]

theorem act_mem_tails {R : Type} [CommRing R] {M : ℕ} [NeZero M] {kind N} (a b : Mat ι R) {m : Reg ι R M} (h : m ∈ tails ι M kind N) :
    act a b m ∈ tails ι M kind N := fun j l => by
  constructor
  · change (act a b m).1 j l ∈ N
    simp only [act_fst, Matrix.mul_apply]
    exact N.sum_mem fun _ _ => N.mul_mem_right _ (N.sum_mem fun _ _ => N.mul_mem_left _ (h _ _).1)
  · cases kind
    · have : m.2 = 0 := Matrix.ext fun j l => (h j l).2
      change (act a b m).2 j l = 0
      simp [act_snd, this]
    · trivial

variable (S M) in
def Tiny (e : ∀ i, R i × ℂ) : Prop := (∀ i, (e i).1 = 0) ∧ Mild S fun i => M i * ‖(e i).2‖

theorem Tiny.mul (h : Tiny S M e) (k : Mild S fun i => ‖(e' i).2‖) : Tiny S M fun i => e' i * e i :=
  ⟨by simp [h.1], (k.mul h.2).mono fun i => by simp [mul_left_comm]⟩

theorem tiny_sum {e : ι → ∀ i, R i × ℂ} (h : ∀ j, Tiny S M (e j)) : Tiny S M fun i => ∑ j, e j i :=
  ⟨by simp [Prod.fst_sum, (h _).1], (mild_sum .univ fun j => (h j).2).mono fun i => by grw [Prod.snd_sum, norm_sum_le, Finset.mul_sum]⟩

theorem Reads.add_tiny {w : ∀ i, Ω i → Digit (R i) (M i)} {z} (h : Reads S w z) {e : ι → ∀ i, R i × ℂ} (k : ∀ j, Tiny S M (e j))
    (u : ι → ∀ i, Ω i → Digit (R i) (M i)) : Reads S w fun i x => z i x + ∑ j, e j i * lift (u j i x) := by
  refine ⟨by simp [h.adic, Prod.fst_sum, (k _).1], (h.real.sub (null_sum .univ fun j => ((k j).2.mul (mild_const 2)).null
    (f := fun i x => (e j i).2 * realLift (u j i x).2) fun i x => ?_)).of_eq (by simp [Prod.snd_sum, lift, sub_sub])⟩
  grw [norm_mul, norm_realLift_le, mul_assoc]

theorem Tiny.close (h : Tiny S M fun i => e' i - e i) (he : Mild S fun i => ‖(e i).2‖) (he' : Mild S fun i => ‖(e' i).2‖) :
    S.Close (fun i => scale (M := M i) (e i)) fun i => scale (e' i) :=
  (((reads_lift fun _ z => z).scale he).add_tiny (ι := Unit) (fun _ => h) fun _ _ z => z).close ((reads_lift fun _ z => z).scale he')
    (by simp [sub_mul])

theorem maps_figure_of_tiny (h : S.IsApprox D) (hc : MildMat S c) (hc' : MildMat S c') (tiny : ∀ j l, Tiny S M fun i => c' i j l - c i j l) :
    ∀ kind, S.Maps (fun _ x => x) (fun i => figure kind (c i) (D i)) fun i => figure kind (c' i) (D i)
  | true => maps_of_within fun _ f w => by
    obtain ⟨z, w, close⟩ := (isAlmostHom_line hc).within_image.1 w
    refine (isAlmostHom_line hc').within_image.2 ⟨z, w, close.trans (ReadsMat.close (fun j l => ?_) ((reads_lift z).line hc') fun _ _ => rfl)⟩
    convert ((reads_lift z).line hc j l).add_tiny (ι := Unit) (fun _ => tiny j l) fun _ => z using 3
    simp; ring
  | false => maps_of_within fun _ f w => ((isAlmostHom_form hc').within_preimage h).2 <| Close.within
    (((reads_lifts f).form hc').close (((reads_lifts f).form hc).add_tiny (ι := ι × ι) (fun j => tiny j.1 j.2) fun j i x => entry (f i x) j.2 j.1)
      (by simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, sub_mul, lifts])) (((isAlmostHom_form hc).within_preimage h).1 w)

end FontaineMazurTheory.Local.Lattice
