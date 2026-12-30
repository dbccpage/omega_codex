import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Matrices
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Expressions
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Sections

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open SteinbergRankThree.Bop (toMap)
open FilledFibreForms

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {S : Set Site}

namespace Frames
variable {Y : Frames n K} {D E : Divisor n} {t θ ε δ : ℝ}

theorem rk_frame_eq (p : Ample E) (D) : rk (Y.frame D) = rk (Y.frame E) * (Divisor.volume D / Divisor.volume E) := by
  rw [Y.rk_frame, Y.rk_frame, mul_assoc, mul_div_cancel₀ _ p.volume_pos.ne']

namespace Vertex
variable (v : Y.Vertex) [v.Good]

theorem exists_kernel_mod {a} (cS : S.Countable) (h : v.Integral D a) (o : Off S a) (p : Ample E) (t : 0 ≤ θ) : ∃ b, v.Integral E b ∧ Off S b ∧
    v.Vanishes (D + E) θ (a * b) ∧ θ - Divisor.volume (D + E) / Divisor.volume E * v.depth D θ a ≤ v.depth E θ b := by
  obtain ⟨g, off⟩ := Y.exists_off Y.countable h.1
  have k : Y.Acts E (D + E) (g • a) := .of_mem (h.perm g).1 off
  obtain ⟨b, i, -, -, l, z⟩ := v.exists_form (inf_le_left (a := v.lattice E) (b := (Y.act E (D + E) (g • a)).submodulePreimage (twist θ (v.lattice (D + E)))))
  obtain ⟨π, e, q⟩ := Y.exists_perm_off cS (fun _ : Unit => ⟨D, h.1⟩) (fun _ => o) fun _ : Unit => ⟨E, (i.perm g⁻¹).1⟩
  refine ⟨_, (i.perm _).perm π, q (), by simpa only [smul_mul', inv_smul_smul, e ()] using ((z k (act_le_iff.2 inf_le_right)).perm g⁻¹).perm π, ?_⟩
  have x := v.len_act_le (D := E) (E := D + E) (by simpa using h.perm g) off θ
  have y := len_eq_of_le_right (v.lattice E) (Z := twist θ (v.lattice E)) (Y := (Y.act E (D + E) (g • a)).submodulePreimage (twist θ (v.lattice (D + E))))
    (act_le_iff.1 (by simpa using v.act_le_lattice (by simpa using h.perm g) off))
  rw [len_twist_self _ t (v.bounded _), v.span_lattice, ← len_act_eq _ _ _ (by simpa using v.act_within k)] at y
  rw [add_sub_cancel_right, v.depth_perm, rk_frame_eq p] at x
  rw [v.depth_perm, v.depth_perm]
  exact le_of_mul_le_mul_left (by linarith [l θ]) (Y.rk_frame_pos p)

theorem exists_common_kernel {c : μ → Y.Pt → Bop K} (cS : S.Countable) (h : ∀ m, c m ∈ Y.forms D ∧ Off S (c m)) (p : Ample E) :
    ∃ b ∈ Y.forms E, Off S b ∧ (∀ m, c m * b =ᶠ[Y.large] 0) ∧
      1 - v.rank b ≤ Divisor.volume (D + E) / Divisor.volume E * (1 - v.mean fun y => rk (inter fun m => (Bop.val (c m y)).ker)) := by
  obtain ⟨g, o⟩ := Y.exists_off_family Y.countable fun m => ⟨D, (h m).1⟩
  have k (m) : Y.Acts E (D + E) (g • c m) := .of_mem (Y.perm_mem g (h m).1) (o m)
  let N := inter fun m => (v.onJets (D + E) (g • c m)).ker
  have r : rk (v.jets (D + E) ⊓ N) = rk (Y.frame (D + E)) * v.mean fun y => rk (inter fun m => (Bop.val (c m y)).ker) := by
    convert (List.Reads.finsetInf (v := v) (E := D + E) (fun m => List.Reads.bot.preact (k m).1 (o m)) .univ).rk_eq using 4
    · simp [N, inter]; congr!
    · rw [← (perm g).rk_eq]; simp [inter, -Emb.rk_eq]; congr!
  obtain ⟨b, i, -, l, -, z⟩ := v.exists_form (inf_le_left (a := v.lattice E) (b := sub ((v.jet E (D + E)).preimage N)))
  obtain ⟨π, e, q⟩ := Y.exists_perm_off cS (fun m => ⟨D, (h m).1⟩) (fun m => (h m).2) fun _ : Unit => ⟨E, (i.perm g⁻¹).1⟩
  refine ⟨_, ((i.perm _).perm π).1, q (), fun m => List.Vanishes.eq_zero (v := v.toList) (D := D + E) fun t => ?_, ?_⟩
  · suffices v.Vanishes (D + E) t (g • c m * b) by simpa only [smul_mul', inv_smul_smul, e m] using (this.perm g⁻¹).perm π
    refine z (k m) ?_
    grw [v.le_twist_iff ((k m).act_le_sub _), v.act_jet (k m), inf_le_right, act_sub, act_sub, (v.jet E _).gc.l_u_le, Lin.Map.image_le_iff.2 (inter_le _ m)]
    simp
  · have x := (excess_preimage₄ (v.jet E (D + E)) (Y.frame E) N).trans_le (excess_mono₃ ((v.image_jet ..).trans_le (v.range_le ..)) le_rfl)
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, r, v.rk_jets, rk_frame_eq p (D + E)] at x
    rw [Hom.map_inf, v.span_lattice, span_sub] at l
    rw [v.rank_perm, v.rank_perm]
    exact le_of_mul_le_mul_left (by linarith) (Y.rk_frame_pos p)

theorem exists_kernel {a : Matrix μ ι (Y.Pt → Bop K)} (cS : S.Countable) (h : ∀ m i, a m i ∈ Y.forms D ∧ Off S (a m i)) (d : 0 ≤ Divisor.deg D) (p : Ample E) :
    ∃ b : Matrix ι ι (Y.Pt → Bop K), (∀ i j, b i j ∈ Y.forms E ∧ Off S (b i j)) ∧ (∀ᶠ y in Y.large, (toMap (b.map (· y))).range ≤ (toMap (a.map (· y))).ker) ∧
      (v.mean fun y => exc (toMap (a.map (· y))).ker (toMap (b.map (· y))).range) ≤ Nat.card μ * (Divisor.volume (D + E) / Divisor.volume E - 1) := by
  have big : 0 ≤ Divisor.volume (D + E) / Divisor.volume E - 1 := sub_nonneg.2 ((one_le_div p.volume_pos).2 (Divisor.volume_le (by simpa)))
  cases isEmpty_or_nonempty ι
  · have (X Z : K.Sub ι) : X ≤ Z := fun x _ => Subsingleton.elim 0 x ▸ zero_mem Z
    exact ⟨0, isEmptyElim, .of_forall fun _ => this _ _, (v.mean.le_const fun _ => (excess_eq_zero₂.2 (this _ _)).le).trans (by positivity)⟩
  obtain ⟨T, cT, o⟩ := Y.exists_sites fun x : μ × ι => ⟨D, (h x.1 x.2).1⟩
  obtain ⟨P⟩ := nonempty_packing (K := K) (ι := ι) (cS.union cT)
  have ow (i) : Off S fun _ : Y.Pt => P.w i := fun _ => (P.on_w i).mono (by simp)
  obtain ⟨b, m, off, z, l⟩ := v.exists_common_kernel (D := D) (c := fun m => ∑ i, a m i * fun _ => P.w i) cS
    (fun m => ⟨sum_mem fun i _ => Y.mul_mem' (h m i).1 (Y.const_mem _), .sum fun i _ => (h m i).2.mul (ow i)⟩) p
  have e (y) : (inter fun m => (Bop.val ((∑ i, a m i * fun _ => P.w i : Y.Pt → Bop K) y)).ker) = P.map.preimage (toMap (a.map (· y))).ker := by
    ext; simp [funext_iff, Bop.toMap_apply, Unique.forall_iff]
  have on (y) : On (S ∪ T) (toMap (a.map (· y))).ker := On.inr ((on_toMap fun i j => o (i, j) y).preimage (Class.bot _))
  have le : ∀ᶠ y in Y.large, (toMap (P.spread (b y))).range ≤ (toMap (a.map (· y))).ker := (eventually_all.2 z).mono fun y z =>
    P.spread_le (on y) (e y ▸ le_inter_iff.2 fun m => by rw [← Lin.Map.image_le_iff, ← Bop.range_mul, ← Pi.mul_apply, z m]; simp)
  refine ⟨fun i j y => P.spread (b y) i j, fun i j => ⟨Y.mul_mem' (Y.const_mem _) (Y.mul_mem (Y.const_mem _) m),
    .mul (fun _ => (P.on_u j).mono (by simp)) ((ow i).mul off)⟩, le, ?_⟩
  simp only [e] at l
  have x : Nat.card ι - Nat.card μ ≤ v.mean fun y => Nat.card ι * rk (P.map.preimage (toMap (a.map (· y))).ker) := v.mean.const_le fun y => by
    linarith [P.rk_preimage (on y), (toMap (a.map (· y))).rk_ker_add_range, rk_le_card (toMap (a.map (· y))).range]
  refine (v.mean.mono_ae (g := fun y => Nat.card ι * (rk (P.map.preimage (toMap (a.map (· y))).ker) - (b y).rank)) ((le.filter_mono v.ae_le).mono fun y l => ?_)).trans ?_
  · exact (excess_of_ge₂ l).trans_le (by linarith [P.rk_preimage (on y), P.le_rk_spread (b y)])
  · rw [Weight.const_mul] at x ⊢
    rw [Weight.map_sub, ← List.rank]; nlinarith [(Nat.card ι).cast_nonneg (α := ℝ)]
end Vertex

namespace List

def Spanned (v : Y.List) (D : Divisor n) (ε : ℝ) (A : Y.Pt → K.Sub ι) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (a : Matrix ι κ (Y.Pt → Bop K)), (∀ i k, a i k ∈ Y.forms D) ∧ (v.mean fun y => dist (toMap (a.map (· y))).range (A y)) ≤ ε

namespace Spanned
variable {v : Y.List} {A B : Y.Pt → K.Sub ι} {f : Y.Pt → K.Map κ ι}

theorem exists_isMatrix : v.Spanned D ε A → ∃ (κ : Type) (_ : Fintype κ) (f : Y.Pt → K.Map κ ι), Y.IsMatrix D f ∧ (v.mean fun y => dist (f y).range (A y)) ≤ ε :=
  fun ⟨κ, i, a, h, l⟩ => ⟨κ, i, _, ⟨a, h, fun _ => rfl⟩, l⟩
theorem of_le {g} (h : Y.IsMatrix D f) (l : ∀ y, dist (f y).range (A y) ≤ g y) (m : v.mean g ≤ ε) (b : Bdd g := by fun_prop) : v.Spanned D ε A :=
  let ⟨a, h, e⟩ := h; ⟨κ, _, a, h, (v.mean.mono fun y => (e y).symm ▸ l y).trans m⟩
theorem range (h : Y.IsMatrix D f) : v.Spanned D 0 fun y => (f y).range := of_le (g := fun _ => 0) h (by simp) (by simp)

theorem mono (a : v.Spanned D ε A) (l : D ≤ E) (e : ε ≤ δ) : v.Spanned E δ A :=
  let ⟨_, _, _, h, m⟩ := a.exists_isMatrix; of_le (h.mono l) (fun _ => le_rfl) (m.trans e)
theorem near (a : v.Spanned D ε A) (l : (v.mean fun y => dist (A y) (B y)) ≤ δ) : v.Spanned D (ε + δ) B :=
  let ⟨_, _, _, h, m⟩ := a.exists_isMatrix; of_le h (fun y => dist_triangle _ (A y) _) (by simpa using add_le_add m l)

theorem const (X : K.Sub ι) : v.Spanned 0 0 fun _ => X := by
  obtain ⟨f, e⟩ := exists_act_ball (lat_within_ball X 0)
  convert range (v := v) (.const (e ▸ lat_within_ball X 0)); simpa using congr(span $e).symm

theorem image {f : Y.Pt → K.Map ι κ} (a : v.Spanned D ε A) (h : Y.IsMatrix E f) : v.Spanned (E + D) ε fun y => (f y).image (A y) :=
  let ⟨_, _, _, k, m⟩ := a.exists_isMatrix; of_le (h.comp k) (by simp [Lin.Map.dist_image_le]) m
protected theorem map (a : v.Spanned D ε A) (f : Mat ι κ) : v.Spanned D ε fun y => (A y).map f := by simpa using a.image (.ofMat f)

theorem sup (a : v.Spanned D ε A) (b : v.Spanned D δ B) : v.Spanned D (ε + δ) fun y => A y ⊔ B y := by
  obtain ⟨⟨_, _, f, h, a⟩, _, _, g, k, b⟩ := And.intro a.exists_isMatrix b.exists_isMatrix
  refine of_le (h.copair k) (fun y => le_of_eq_of_le ?_ (dist_sup_sup (f y).range (g y).range (A y) (B y))) (by simpa using add_le_add a b)
  congr 1; ext z
  simp only [Lin.Map.mem_image, Lin.Sub.mem_sup, Lin.Map.copair_apply]
  exact ⟨fun ⟨x, _, e⟩ => ⟨_, ⟨_, trivial, rfl⟩, _, ⟨_, trivial, rfl⟩, e⟩, fun ⟨_, ⟨x, _, a⟩, _, ⟨z, _, b⟩, e⟩ => ⟨Sum.elim x z, trivial, by simpa [a, b]⟩⟩

protected theorem prod {B : Y.Pt → K.Sub κ} (a : v.Spanned D ε A) (b : v.Spanned D δ B) : v.Spanned D (ε + δ) fun y => (A y).prod (B y) := by
  simpa only [prod_eq_sup] using (a.map .inl).sup (b.map .inr)

theorem graph (h : Y.IsMatrix D f) (p : 0 ≤ D) : v.Spanned D 0 fun y => (f y).graph := by
  convert range (v := v) (((Forms.IsMatrix.ofMat (1 : Mat κ κ)).mono p).pair h); ext x
  rw [Lin.Map.mem_graph, Lin.Map.mem_image]
  exact ⟨fun e => ⟨fun i => x (.inl i), trivial, by ext (_ | _) <;> simp [e]⟩, by rintro ⟨_, -, rfl⟩; simp⟩

variable {v : Y.Vertex} [v.Good]

theorem preimage (a : v.Spanned D ε A) (h : Y.IsMatrix D f) (p : Ample D) (q : 0 < t) :
    v.Spanned (t • D) (ε + Nat.card ι * ((1 + t⁻¹) ^ (2 * (n - 1)) - 1)) fun y => (f y).preimage (A y) := by
  obtain ⟨μ, _, g, k, l⟩ := a.exists_isMatrix
  obtain ⟨a, m, e⟩ := h.copair k
  obtain ⟨b, mem, z, r⟩ := v.exists_kernel Set.countable_empty (fun i j => ⟨m i j, fun _ => by simp [Bop.On]⟩) p.nonneg (p.smul q)
  rw [show D + t • D = (1 + t⁻¹) • t • D by simp [add_smul, q.ne', add_comm], Divisor.volume_smul (by positivity), mul_div_cancel_right₀ _ (p.smul q).volume_pos.ne'] at r
  have s : v.Spanned (t • D) _ fun y => (toMap (a.map (· y))).ker := ⟨_, _, b, fun i j => (mem i j).1,
    (v.mean.mono_ae ((z.filter_mono v.ae_le).mono fun y l => by rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 l, zero_add])).trans r⟩
  refine add_comm ε _ ▸ (s.map .fst).near ((v.mean.mono fun y => le_of_eq_of_le ?_ ((f y).dist_preimage_le (g y).range (A y))).trans l)
  congr 1; ext x
  rw [e, mem_map_fst, (Equiv.neg _).surjective.exists]; simp [Lin.Sub.Rel, ← Pi.neg_def, add_neg_eq_zero]; simp only [eq_comm]

theorem inf (a : v.Spanned D ε A) (b : v.Spanned D δ B) (p : Ample D) (q : 0 < t) :
    v.Spanned ((1 + t) • D) (ε + δ + Nat.card ι * ((1 + t⁻¹) ^ (2 * (n - 1)) - 1)) fun y => A y ⊓ B y := by
  obtain ⟨_, _, f, h, l⟩ := a.exists_isMatrix
  exact (((b.preimage h p q).image h).near ((v.mean.mono fun y => by simpa [Lin.Map.image_preimage] using dist_inf_inf (f y).range (B y) (A y) (B y)).trans l)).mono
    (by simp [add_smul]) (by linarith)

theorem relImage {R : Y.Pt → K.Sub (ι ⊕ κ)} (r : v.Spanned D δ R) (a : v.Spanned D ε A) (p : Ample D) (q : 0 < t) :
    v.Spanned ((1 + t) • D) (ε + δ + Nat.card ι * ((1 + t⁻¹) ^ (2 * (n - 1)) - 1)) fun y => (R y).relImage (A y) := by
  obtain ⟨_, _, f, h, l⟩ := r.exists_isMatrix
  refine (((a.preimage ((Forms.IsMatrix.ofMat .fst).comp h) p q).image ((Forms.IsMatrix.ofMat .snd).comp h rfl)).near
    ((v.mean.mono fun y => ?_).trans l)).mono (by simp [add_smul]) (by linarith)
  convert (dist_relImage (f y).range (R y) (A y) (A y)).trans_eq (by rw [dist_self, add_zero])
  ext z; simp only [Lin.Map.mem_image, Lin.Map.mem_preimage, mem_relImage, Lin.Sub.Rel]
  exact ⟨fun ⟨x, m, e⟩ => ⟨_, m, x, trivial, by ext (_ | _) <;> simp [← e]⟩, fun ⟨_, m, x, _, e⟩ => ⟨x, by simpa [e], by simp [e]⟩⟩

omit [SteinbergRankThree.Datum] in
theorem cost_eventually_mul_one_add_inv_pow_sub_one_le (n : ℕ) (c : ℝ) (p : 0 < ε) : ∀ᶠ t : ℝ in atTop, c * ((1 + t⁻¹) ^ (2 * (n - 1)) - 1) ≤ ε :=
  ((((tendsto_inv_atTop_zero.const_add 1).pow _).sub_const 1).const_mul c).eventually_le_const (by simpa)
end Spanned
end List
end Frames

end SteinbergForms.Filling
